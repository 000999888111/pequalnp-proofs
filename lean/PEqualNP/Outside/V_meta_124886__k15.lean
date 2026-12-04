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
namespace PEqualNP.Outside.V_meta_124886__k15_aux
open Bool renaming rec → AA, or_eq_false_iff → BP, toNat_true → BQ, and_self → CB
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BF, any_eq_false → BH, getElem?_eq_none → BJ, mem_append_right → BK, mem_flatMap → BL, filter_cons → BM, reverse_nil → BN, perm_middle → BO, reverse → BU, toFinset_cons → BW, mem_singleton → BX, getElem?_map → BZ
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, sub → BE, testBit_shiftRight → BG, le_succ_of_le → BY, xor_assoc → CA, mul → CC, pow → CD
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AQ, union_subset_union_right → AR, mem_image_of_mem → AU, disjoint_empty_right → AW, filter_insert → AX, singleton_injective → AY, mem_union → AZ, insert_erase → BR, notMem_empty → BS, empty_subset → BT, insert_comm → BV
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ac:=Finset
lemma ad:(false=true)=False:=Bool.false_eq_true
lemma ae(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma af{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ag(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ah:(!true)=false:=rfl
lemma ai:(!false)=true:=rfl
lemma aj(b:Bool):(true&&b)=b:=Bool.true_and b
lemma ak(b:Bool):(false&&b)=false:=Bool.false_and b
lemma al(b:Bool):(true||b)=true:=Bool.true_or b
lemma an(b:Bool):(false||b)=b:=Bool.false_or b
lemma ao(b:Bool):(b&&true)=b:=Bool.and_true b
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
lemma bm(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bn{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bo{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bp{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bq{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma br{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bs{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bt{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bu{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bv{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bw{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma bx{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bz{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bL{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bR{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma ca{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cb{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma cc{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma cd{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma ce(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cf{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cg(x:ℕ):x&&&x=x:=Nat.and_self x
lemma ch(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma ci(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cj(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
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
lemma cz{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ac α) (uop:α->ac α) (goal:α)
def k7:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def n0:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n0 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n0 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n0 u (un - 1) (insert z d) av)
def Lh (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t0 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Lh bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i3:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t0 bop uop false s z s'/\i3 nu zs s') \/
   (0 < nu/\t0 bop uop true s z s'/\i3 (nu - 1) zs s')
variable {bop uop goal}
lemma D4 {k e d:ℕ} {o:ac α} (h:k7 bop uop goal k e o) (g:e<=d):k7 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma S8 {k n c nu2:ℕ} {f:ac α} (h:k7 bop uop goal k c f) (e:k<=n) (d:c<=nu2):k7 bop uop goal n nu2 f:=by
 have i:k7 bop uop goal k nu2 f:=D4 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma G7 {k nu:ℕ} {f e:ac α} (h:k7 bop uop goal k nu f) (c:f ⊆ e):k7 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Ai {u un:ℕ} {d j i:ac α} (h:n0 bop uop u un d j) (f:i ⊆ j):n0 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Jx {u un m f:ℕ} {d r:ac α} (p:n0 bop uop u un d r) (s:k7 bop uop goal m f r):k7 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using D4 (G7 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Jk {u un:ℕ} {c d:ac α} (h:n0 bop uop u un c d):n0 bop uop (u+1) un c d:=inl h
lemma Jm {u un:ℕ} {d g:ac α} (h:n0 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n0 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Jn {u un:ℕ} {d m:ac α} (h:n0 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n0 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Jh {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n0 bop uop u un h s) (p:t0 bop uop e s z m):n0 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Ai (Jm o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Ai (Jn o l i) (bR z d)
lemma Ji {d c:ℕ} {g:W α} {s:ac α} (h:i3 bop uop goal d g s) (i:d<=c):i3 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Jv {k nu:ℕ} {l:ac α} (h:k7 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,i3 bop uop goal nu m s:=by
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
    . exact ⟨m,BY d,t,sub,Ji g (by omega)⟩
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
lemma Ja {nu:ℕ} {j:W α} {s:ac α} (h:i3 bop uop goal nu j s):k7 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,G7 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,G7 m e⟩)
lemma p6 {nu:ℕ} {g:W α} {s:ac α} (h:i3 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma dV (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:i3 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma dW (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:i3 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Ap (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:i3 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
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
def L5 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Lh bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def m8:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L5 bop uop false ls s z s'/\m8 nu z zs s') \/
   (0 < nu/\L5 bop uop true ls s z s'/\m8 (nu - 1) z zs s')
variable {bop uop goal}
lemma o2 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:m8 bop uop goal nu p j s):i3 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma eC {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:m8 bop uop goal nu m i s) (l:s.card=i.length+1):m8 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o2 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o2 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma fJ {o m:aa} {s0 s1 g6:ac ℕ} {c j:ℕ} (h1:t0 bop uop o s0 c s1) (h2:t0 bop uop m s1 j g6) (b2:¬ L5 bop uop m c s1 j g6):(∃ d2 ⊆ s0,t0 bop uop o d2 c g6)\/(j < c/\∃ sm,t0 bop uop m s0 j sm/\t0 bop uop o sm c g6):=by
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
def H8:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\H8 xs ys)
 | _,_=>False
lemma eB (c:W ℕ) {e d:W ℕ} (h:H8 e d):H8 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma gA:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ H8 m h:=by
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
def t7 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t0 bop uop false s0 z sm/\t7 bop uop un zs sm s) \/
   (0 < un/\t0 bop uop true s0 z sm/\t7 bop uop (un - 1) zs sm s)
lemma eO {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:t7 bop uop d p f l) (s:t7 bop uop e q l j):t7 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma fK {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:t7 bop uop un p f e) (g:t0 bop uop c e z d):t7 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply eO h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma dK {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:t7 bop uop d p f j) (r:i3 bop uop goal e q j):i3 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma dY {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:t7 bop uop un p r s):n0 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n0 bop uop u d f o->t7 bop uop c p o l ->
   n0 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Jh q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Jh q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma dR:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),t7 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\t7 bop uop c L e d/\t0 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨false,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨true,0,e,by simp only[BQ];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma eM {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ i3 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,i3 bop uop goal o ys l3)->¬ H8 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->t7 bop uop h m s0 s->i3 bop uop goal f l s->m8 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t0 bop uop p s z2 c ->
    i3 bop uop goal i l c ->
    L5 bop uop p (m.getLastD 0) s z2 c /\
    m8 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:L5 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g6,hz,hs,s1⟩;exact ⟨A,m0,g6,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BU h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      dR d.reverse h z1 s0 s (hp ▸ b0)
     rcases fJ o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n0 bop uop d.reverse.length e1 d3 l3 :=
        Ai (dY p0 a0) e4
       have a2:i3 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BQ];omega,q,by simpa using e⟩⟩
       have l1:k7 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Ja a2
       have h0:k7 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        D4 (Jx k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Jv h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:i3 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:i3 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BQ];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BQ];omega,d1,by simpa using h1⟩⟩
       have e3:i3 bop uop goal o ys s0 :=
        Ji (dK a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:H8 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact eB d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':t7 bop uop (h+p.toNat) (m++[z2]) s0 c:=fK b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y false f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y true (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma fM {k nu:ℕ} {g:ac ℕ} (h:k7 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,m8 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Jv h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i3 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i3 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ i3 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  gA t (fun xs=>∃ s ⊆ g,i3 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=eM y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma iU {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma jI {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma K7 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true :=
 iU L f c e d
lemma o8 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=true) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true :=
 jI L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma iW {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma Q7 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma jG {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aF] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BF e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BF i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma h7 (a b:ℕ):lor a b=a|||b:=rfl
lemma w7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i0 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by cases c<;>rfl
def c9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma T2 (x l:ℕ):c9 x l=(x/64^l) % 64:=by
 unfold c9;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma p9 (x:ℕ):c9 x 0=x % 64:=by rw[T2];simp
lemma p8 (x l:ℕ):c9 x (l+1)=c9 (x/64) l:=by rw[T2,T2,Nat.div_div_eq_div_mul,ch,ci]
lemma w9 (x y l:ℕ):c9 (x&&&y) l=c9 x l&&&c9 y l:=by unfold c9;apply au;intro r;simp only[aq,BG];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma v6 (x y l:ℕ):c9 (x|||y) l=c9 x l|||c9 y l:=by unfold c9;apply au;intro r;simp only[aq,ar,BG];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Am:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c9 x l+c9 y l < 64)->x+y < 64^L/\∀ l < L,c9 (x+y) l=c9 x l+c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[p9] using c 0 (AG L)
  have d:∀ l < L,c9 (x/64) l+c9 (y/64) l < 64:=fun l h=>by
   simpa[p8] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[p9,p9,p9,f]
    | succ l=>rw[p8,p8,p8,g];exact e l (cw h)
lemma m9:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c9 y l<=c9 x l)->x - y < 64^L/\∀ l < L,c9 (x - y) l=c9 x l - c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[p9] using g 0 (AG L)
  have c:∀ l < L,c9 (y/64) l<=c9 (x/64) l:=fun l e=>by
   simpa[p8] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c9 b l<=c9 a l)->b<=a:=by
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
def g3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g3 L
def l6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l6 K rest
lemma v4:∀ (L x:ℕ),x < 64^L->(x&&&g3 L=g3 L<->∀ l < L,32<=c9 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g3]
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
  rw[d];unfold g3;have t:(32+64*g3 L) % 64=32:=by omega
  have y:(32+64*g3 L)/64=g3 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[p9];exact z
    | succ l=>rw[p8];exact m l (cw p)
  . intro h;exact ⟨by simpa[p9] using h 0 (AG L),
     fun l p=>by simpa[p8] using h (l+1) (BA p)⟩
lemma R0 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):l6 K c < 64^c.length/\∀ l < c.length,c9 (l6 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[l6],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold l6;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[p9];simp only[BB];omega
    | succ l =>
     rw[p8];have f:((32+K - p.2)+64*l6 K d)/64=l6 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma v3 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Bx {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma T8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma gI {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eX {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma fL {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma gJ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma gR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u5 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def o4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o4 n
lemma fR (L:ℕ):o4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o4;rw[ch,ci];omega
lemma Ak (L l:ℕ) (e:l < L):c9 (o4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o4;cases l with
  | zero=>rw[p9];omega
  | succ l =>
   rw[p8];have c:(1+64*o4 L)/64=o4 L:=by omega
   rw[c];exact d l (cw e)
lemma dQ (L:ℕ):g3 L=32*o4 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g3 o4;rw[c];omega
lemma fD (L:ℕ):shiftRight (g3 L) 5=o4 L:=by
 change (g3 L)>>>5=o4 L;rw[Nat.shiftRight_eq_div_pow,dQ];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Bl (x y l:ℕ):c9 (x^^^y) l=c9 x l^^^c9 y l:=by unfold c9;apply au;intro r;simp only[aq,ax,BG];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma eY:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c9 x l=c9 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[p9] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[p8] using c (l+1) (BA h))
  omega
lemma gS {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma hM {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma S4 (a b:ℕ):a<=a|||b:=by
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
lemma G1 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact S4 (a&&&b) a
lemma Aq (a b:ℕ):a&&&b<=b:=by rw[bj];exact G1 b a
lemma Bp {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact S4 a b
end BitPacked
section MaskOps
def f6 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g5 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def i9 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma iY (M a b:ℕ):f6 M a b=f6 M b a:=by simp[f6,bj,bh,Finset.pair_comm]
lemma B6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma E0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L7 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma L6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Jo {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:i9 c o (a&&&c)) (p:i9 c o (b&&&c)) (q:z ∈ f6 M a b):i9 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f6 c t s):=by
 simp only[f6,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[B6] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,B6];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[E0] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,L6 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,L6 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Jp {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:i9 c h (a&&&c)) (i:z ∈ g5 M a):i9 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g5 c o):=by
 simp only[g5,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[L7 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def g8 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma z9 (c w:ℕ):g8 c w=true<->(w&&&c=0\/w&&&c=c):=by unfold g8;simp
lemma Bi {d x y:ℕ} {c:ac ℕ} (h:i9 d c y):i9 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma Q9 {c a b z:ℕ} {h:ac ℕ} (d:g8 c a=true) (e:i9 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):i9 c h (z&&&c):=by
 rcases (z9 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[B6,g];exact inl (by simp)
 . rw[E0,g,Nat.zero_or];exact e
 . rw[B6,f,bj,bi,cg];exact e
 . rw[E0,f,bh,L6 (by rw[bi,cg])];exact inr (inl rfl)
lemma Iv {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),i3 (f6 M) (g5 M) f nu zs s->(∀ w ∈ s,i9 d t (w&&&d))->∃ m,m+(s.filter (fun w=>g8 d w=true)).card<=zs.length/\k7 (f6 d) (g5 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:g8 d f=false:=by cases h:g8 d f;rfl;exact ((z9 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>g8 d w=true)=∅:=by ext x;simp only[be,bf,BS,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,i9 d t (w&&&d))->∀ w ∈ insert z c,i9 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Bi (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,i9 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>g8 d w=true)).card <= (c.filter (fun w=>g8 d w=true)).card+(if g8 d a=true then 1 else 0)+(if g8 d b=true then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>g8 d w=true)) (c.filter (fun w=>g8 d w=true))
     have k2:(({a,b}:ac ℕ).filter (fun w=>g8 d w=true)).card <= (if g8 d a=true then 1 else 0)+(if g8 d b=true then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>g8 d w=true)).card=(c.filter (fun w=>g8 d w=true)).card+(if g8 d z=true then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f6] using (be.mp hz).1
    have v:g8 d a=true->g8 d b=true->g8 d z=true:=fun j l=>by
     rw[z9] at j l ⊢;rcases d3 with rfl | rfl
     . rw[B6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[E0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:g8 d a=true\/g8 d b=true\/g8 d z=true
    . have i:i9 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact Q9 j a1 d3
       . exact Q9 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((z9 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:g8 d a<;>cases l:g8 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Jo t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,i9 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:g8 d z=g8 d a:=by
     rw[e3,Bool.eq_iff_iff,z9,z9,L7 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>g8 d w=true)).card <= (c.filter (fun w=>g8 d w=true)).card+(if g8 d a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if g8 d a=true then {a} else ∅) (c.filter (fun w=>g8 d w=true));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>g8 d w=true)).card=(c.filter (fun w=>g8 d w=true)).card+(if g8 d a=true then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:g8 d a=true
    . have i:i9 d t (z&&&d):=((z9 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,D4 r (by omega)⟩
    . rcases Jp c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,D4 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y0:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y0 l
lemma Bm (l:W aa) (i:ℕ):(y0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[y0]
 | cons b l c =>
  cases i with
  | zero=>simp only[y0,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y0];cases b
   . simp
   . simp;omega
lemma U8 (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def t5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma mP (c:W (ℕ×ℕ)) (w:ℕ):t6 c w=y0 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t6 e w))) (CC 2 (t6 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[U8,f,bu,y0];cases w.testBit d.1<;>simp
lemma mO (c:W (ℕ×ℕ)) (w:ℕ):t5 c w=y0 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t5 e w))) (CC 2 (t5 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[U8,f,bu,y0];cases w.testBit d.2<;>simp
lemma Kg {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r false=if h:r < l.length then f l[r] else false:=by simp only[cq,BZ];by_cases h:r < l.length<;>simp[h]
lemma u7 (c:W (ℕ×ℕ)) (w r:ℕ):(t6 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else false:=by rw[mP,Bm,Kg]
lemma u6 (c:W (ℕ×ℕ)) (w r:ℕ):(t5 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else false:=by rw[mO,Bm,Kg]
lemma jY (c:W (ℕ×ℕ)) (a b:ℕ):t6 c (a&&&b)=t6 c a&&&t6 c b:=by apply au;intro r;rw[aq,u7,u7,u7];split_ifs<;>simp
lemma kP (c:W (ℕ×ℕ)) (a b:ℕ):t6 c (a|||b)=t6 c a|||t6 c b:=by apply au;intro r;rw[ar,u7,u7,u7];split_ifs<;>simp
lemma jN (c:W (ℕ×ℕ)) (a b:ℕ):t5 c (a&&&b)=t5 c a&&&t5 c b:=by apply au;intro r;rw[aq,u6,u6,u6];split_ifs<;>simp
lemma kE (c:W (ℕ×ℕ)) (a b:ℕ):t5 c (a|||b)=t5 c a|||t5 c b:=by apply au;intro r;rw[ar,u6,u6,u6];split_ifs<;>simp
lemma jZ {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=true) (a:ℕ):t6 c (M^^^a)=(2^c.length - 1)^^^t6 c a:=by
 apply au;intro r;rw[ax,aw,u7,u7];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma jO {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=true) (a:ℕ):t5 c (M^^^a)=(2^c.length - 1)^^^t5 c a:=by
 apply au;intro r;rw[ax,aw,u6,u6];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def M2 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bq (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bq (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bq (p,q)).map fun q=>(p,q))
lemma Av (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v0 M c d<->g ∈ M2 M c d:=by
 simp only[v0,M2,bk,BL,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Bq (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Bf (M c:ℕ) (e:W ℕ):∀ f ∈ v0 M c e,M.testBit f.1=true/\c.testBit f.1=true/\M.testBit f.2=true/\c.testBit f.2=false:=by intro f d;rw[Av] at d;simp only[M2,BL,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g4 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j4 where
 | nil:j4
 | cons:J->ℕ->ℕ->j4->j4
inductive g1 where
 | nil:g1
 | cons:J->ℕ->ℕ->ℕ->g1->g1
inductive e9 where
 | nil:e9
 | cons:J->aa->ℕ->ℕ->e9->e9
section FastEval
def y3 (n:ℕ) (f:ℕ->aa):aa:=f n
def P7 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j0 (n:ℕ) (f:ℕ->aa):y3 n f=f n:=rfl
lemma Cn {α:Type} (n:ℕ) (f:ℕ->α):P7 n f=f n:=rfl
lemma g0 (x y:aa):AA y true x=(x||y):=by cases x<;>rfl
lemma M8 (x y:aa):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:aa} (h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma g2 {c t:aa} (e:c=true) (d:t=true):AA false t c=true:=by rw[e];exact d
def i6 (ls a b s:ℕ):aa:=AA (AA (AA (AA true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def E6 (ls a s:ℕ):aa:=AA (AA (AA true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma kA (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):i6 c a b s=true:=by
 unfold i6;simp only[i0];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=false:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma jC (c a s:ℕ) (h:c=0\/c=a\/c < s):E6 c a s=true:=by
 unfold E6;simp only[i0];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=false:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma C0 (c a b s:ℕ):i6 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by
 unfold i6;simp only[i0];by_cases i:beq c 0=true
 . simp[beq_eq.mp i]
 . simp only[i,ad,↓reduceIte];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true
   . simp[beq_eq.mp h]
   . simp only[h,ad,↓reduceIte];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true
     . simp[beq_eq.mp g]
     . simp only[g,ad,↓reduceIte];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c
       . have f:c < s:=by
          by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',f]
       . have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]
def e6 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def b3 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma x7 (d:aa):b3 d []=0:=rfl
lemma o5 (d:aa) (w:J) (c:W J):b3 d (w::c)=(e6 d w)|||b3 d c:=rfl
lemma A0 (d:aa) (c e:W J):b3 d (c++e)=b3 d c|||b3 d e:=by
 induction c with
 | nil=>simp[x7]
 | cons x xs f=>simp[o5,f,bg]
lemma y4 (d:aa) (l:W J):b3 d l.reverse=b3 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,A0,c,o5,o5,x7,co,bh]
lemma m7 (d:aa) (c:W J) (r:ℕ):(b3 d c).testBit r=c.any (fun w=>(e6 d w).testBit r):=by
 induction c with
 | nil=>simp[x7]
 | cons w c e=>simp[o5,e]
def b9 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def I0 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=I0 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g6::_=>lor (e6 d w2) g6::e
  | _,[]=>[0]
lemma iF (d:aa):∀ c:W J,I0 d c=match c with | []=>[] | _::e=>b3 d e::I0 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold I0
   simp only[f];rfl
lemma g7 (c:W J):b9 c=b3 false c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (b9 c)=lor w.s0 (b3 false c);rw[d]
lemma j6 (c:W J):e7 c=b3 true c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e7 c)=lor w.s1 (b3 true c);rw[d]
def i1:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i1 tl)
lemma Q3 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=true):(i1 c).testBit r=true:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[i1,h7,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Ka {w:J} {ws:W J} (d:w ∈ ws):w.tt<=i1 ws :=
 Bp (fun _ c=>Q3 d c)
lemma fP {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (i1 ws) :=
 Bp fun r h=>by
  simp only[h7,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (Q3 e d)
lemma fQ {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=i1 ws :=
 Bp fun r h=>by
  simp only[h7,ar,ae] at h
  rcases h with f | e
  . exact Q3 d f
  . exact Q3 c e
def f2:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma G9 (c:W J):AV (f2 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma gK (d:aa) (c:W J):b3 d (f2 c)=b3 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,o5,y4]
lemma D5 (c:W J):b9 (f2 c)=b9 c:=by rw[g7,g7,gK]
def j2:W J->j4
 | []=>.nil
 | w::tl=>.cons w (b9 tl) (lor w.tt (i1 tl)) (j2 tl)
def e5:W J->g1
 | []=>.nil
 | w::tl=>.cons w (e7 tl) (b9 tl) (lor w.tt (i1 tl)) (e5 tl)
def f3 (ck:J->aa):W J->e9
 | []=>.nil
 | w::tl=>.cons w (ck w) (e7 tl) (lor w.tt (i1 tl)) (f3 ck tl)
def M6 (l:j4):W J:=j4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m5 (l:g1):W J:=g1.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def l9 (l:e9):W J:=e9.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma fN (c:W J):M6 (j2 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::M6 (j2 d)=w::d;rw[e]
lemma j5 (c:W J):m5 (e5 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m5 (e5 d)=w::d;rw[e]
lemma o3 (e:J->aa) (c:W J):l9 (f3 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::l9 (f3 e d)=w::d;rw[f]
def T4 (ws:W J) (s0 tt:ℕ) (sl:j4) (k:ℕ->ℕ->j4->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j4->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def T5 (ws:W J) (s0 s1 tt:ℕ) (sl:g1) (k:ℕ->ℕ->ℕ->g1->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g1->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def S5 (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w false s1 ntt sl)) ws s0 s1 tt sl
def R1 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w false s1 ntt sl)) ws s0 s1 dup tt sl
def L9 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w false s1 ntt sl)) (ih ns0 ns1 ntt (.cons w true s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def N3 (ws:W J) (k:ℕ->g1->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>T5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Ck (pz d:ℕ) (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>L9 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Kw (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>S5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a false s1 (lor a.tt tt) sl)) ws
def Ki (ws:W J) (k:ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>R1 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a false s1 (lor a.tt tt) sl)) ws
def Cm (ws:W J) (k:ℕ->j4->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>T4 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma gL (d:W J):∀ c k,T4 d (b9 c) (i1 c) (j2 c) k=k (b9 (d.reverse++c)) (i1 (d.reverse++c)) (j2 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change T4 e (b9 (w::c)) (i1 (w::c)) (j2 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma gM (d:W J):∀ c k,T5 d (b9 c) (e7 c) (i1 c) (e5 c) k=k (b9 (d.reverse++c)) (e7 (d.reverse++c)) (i1 (d.reverse++c)) (e5 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change T5 e (b9 (w::c)) (e7 (w::c)) (i1 (w::c)) (e5 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma eU (d:W J):∀ c k,S5 d (b9 c) (e7 c) (i1 c) (f3 (fun _=>false) c) k=k (b9 (d.reverse++c)) (e7 (d.reverse++c)) (i1 (d.reverse++c)) (f3 (fun _=>false) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change S5 e (b9 (w::c)) (e7 (w::c)) (i1 (w::c)) (f3 (fun _=>false) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma gD (e c:ℕ) (f:W J):∀ d k,L9 e c f (b9 d) (e7 d) (i1 d) (f3 (fun w=>beq (land (sub e w.c) c) c) d) k=k (b9 (f.reverse++d)) (e7 (f.reverse++d)) (i1 (f.reverse++d)) (f3 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f3 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e7 d) (lor w.tt (i1 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f3,j]
  change AA (motive:=fun _=>aa)
   (L9 e c g (b9 (w::d)) (e7 (w::d)) (i1 (w::d)) (.cons w false (e7 d) (lor w.tt (i1 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (L9 e c g (b9 (w::d)) (e7 (w::d)) (i1 (w::d)) (.cons w true (e7 d) (lor w.tt (i1 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma U0 (c:W J) (k:ℕ->j4->aa):Cm c k=k (b9 c) (j2 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change T4 d (b9 []) (i1 []) (j2 []) _=_;rw[gL];simp only[AK,f2,j2];congr 1;change lor a.s0 (b9 d.reverse)=lor a.s0 (b9 d);rw[g7,g7,y4]
lemma E4 (c:W J) (k:ℕ->g1->aa):N3 c k=k (b9 c) (e5 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change T5 d (b9 []) (e7 []) (i1 []) (e5 []) _=_;rw[gM];simp only[AK,f2,e5];congr 1;change lor a.s0 (b9 d.reverse)=lor a.s0 (b9 d);rw[g7,g7,y4]
lemma T3 (e c:ℕ) (d:W J) (k:ℕ->e9->aa):Ck e c d k=k (b9 d) (f3 (fun w=>beq (land (sub e w.c) c) c) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change L9 e c f (b9 []) (e7 []) (i1 []) (f3 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[gD];simp only[AK,f2,f3];congr 1;change lor a.s0 (b9 f.reverse)=lor a.s0 (b9 f);rw[g7,g7,y4]
lemma Kj (c:W J) (k:ℕ->e9->aa):Kw c k=k (b9 c) (f3 (fun _=>false) (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change S5 d (b9 []) (e7 []) (i1 []) (f3 (fun _=>false) []) _=_;rw[eU];simp only[AK,f2,f3];congr 1;change lor a.s0 (b9 d.reverse)=lor a.s0 (b9 d);rw[g7,g7,y4]
def f1:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def d8:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||d8 tl
lemma L8 (c d:W J):f1 (c++d)=f1 c|||f1 d:=by
 induction c with
 | nil=>simp[f1]
 | cons w tl e=>simp[f1,e,bg]
lemma T0 (d c:W J):d8 (d++c)=(f1 d&&&f1 c)|||d8 d|||d8 c:=by
 induction d with
 | nil=>simp[f1,d8]
 | cons w e f=>simp only[cd,d8,f1,L8,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f1 e).testBit r<;>cases (f1 c).testBit r<;>cases (d8 e).testBit r<;>cases (d8 c).testBit r<;>rfl
lemma G8 (l:W J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,L8,c];simp[f1,bh]
lemma Jy (c:W J):f1 c=e7 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f1 d=lor w.s1 (e7 d);rw[e];rfl
lemma L3 (l:W J):d8 l.reverse=d8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,T0,G8,c];simp only[f1,d8,co,Nat.and_zero];rw[bj,bh]
lemma Bh (c:W J):d8 (f2 c)=d8 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,d8,G8,L3]
lemma dX (d:W J):∀ c k,R1 d (b9 c) (e7 c) (d8 c) (i1 c) (f3 (fun _=>false) c) k=k (b9 (d.reverse++c)) (e7 (d.reverse++c)) (d8 (d.reverse++c)) (i1 (d.reverse++c)) (f3 (fun _=>false) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (d8 c) (land w.s1 (e7 c))=d8 (w::c):=by
   rw[<- Jy];change d8 c|||(w.s1&&&f1 c)=(w.s1&&&f1 c)|||d8 c;exact bh _ _
  change R1 e (b9 (w::c)) (e7 (w::c)) (lor (d8 c) (land w.s1 (e7 c))) (i1 (w::c)) (f3 (fun _=>false) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Jr (d:W J) (k:ℕ->ℕ->e9->aa):Ki d k=k (b9 d) (d8 d) (f3 (fun _=>false) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change R1 c (b9 []) (e7 []) (d8 []) (i1 []) (f3 (fun _=>false) []) _=_;rw[dX];simp only[AK,f2,f3]
  have e:lor a.s0 (b9 c.reverse)=b9 (a::c):=by
   change lor a.s0 (b9 c.reverse)=lor a.s0 (b9 c);rw[g7,g7,y4]
  have f:lor (d8 c.reverse) (land a.s1 (e7 c.reverse))=d8 (a::c):=by
   rw[<- Jy,G8,L3];change d8 c|||(a.s1&&&f1 c)=(a.s1&&&f1 c)|||d8 c;exact bh _ _
  rw[e,f]
lemma Bj (c:W J) (r:ℕ):(f1 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f1]
 | cons w tl d=>simp[f1,d]
lemma F9 (i:W J) (r:ℕ):(d8 i).testBit r=false->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=true->w2.s1.testBit r=true->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[d8,ar,aq,BP,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f1 q).testBit r=true:=by
     rw[Bj,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f1 q).testBit r=true:=by
     rw[Bj,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def v8 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma y5 (c:W J):∀ s d k,v8 c s d k=k (s|||f1 c) (d|||(s&&&f1 c)|||d8 c):=by
 induction c with
 | nil=>intro s d k;simp[v8,f1,d8]
 | cons w e f =>
  intro s d k;change v8 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f1,h7,bg]
  . simp only[f1,d8,h7,h9];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 e).testBit r<;>cases (d8 e).testBit r<;>rfl
def Ky (ws:g1) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g1.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma gV (c:g1):∀ s d k,Ky c s d k=v8 (m5 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def k8 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def y9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m6 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>y9 d w|||m6 d tl
lemma S2 (c:ℕ) (d e:W J):m6 c (d++e)=m6 c d|||m6 c e:=by
 induction d with
 | nil=>simp[m6]
 | cons w tl f=>simp[m6,f,bg]
lemma Au (c:ℕ) (l:W J):m6 c l.reverse=m6 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,S2,d];simp[m6,bh]
lemma fU (c:ℕ) (d:W J) (r:ℕ):(m6 c d).testBit r=d.any (fun w=>(y9 c w).testBit r):=by
 induction d with
 | nil=>simp[m6]
 | cons w tl e=>simp[m6,e]
def o6 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma S9 (c:ℕ) (e:W J):∀ d k,o6 c e d k=(e.all (k8 c)&&k (d|||m6 c e)):=by
 induction e with
 | nil=>intro d k;simp[o6,m6]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA false (o6 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (o6 c f (lor d w.a0) k) (o6 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i0,g,all_cons,k8,y9,m6,h7,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def M5 (d:ℕ) (ws:g1) (e:ℕ) (k:ℕ->aa):aa:=g1.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma gU (c:ℕ) (e:g1):∀ d k,M5 c e d k=o6 c (m5 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA false (M5 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (M5 c f (lor d w.a0) k) (M5 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def k5 (f:ℕ) (ws:W J):aa:=v8 ws 0 0 fun _ d=>let e:=xor f d;o6 e ws 0 fun g=>beq g f
lemma D9 (c:ℕ) (d:W J):k5 c d=(d.all (k8 (c^^^d8 d))&&beq (m6 (c^^^d8 d) d) c):=by unfold k5;rw[y5,S9];simp
def Ay (k h g f:ℕ) (i j:W J) (e:g1):aa :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun g6 d2 =>
 Ky e g6 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    o6 d i l fun c1 =>
    o6 d j c1 fun c2 =>
    M5 d e c2 fun c3=>beq c3 k
   AA
    (AA false (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def z6 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def f4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q8 (g:ℕ) (f:J) (d e:W J) (c:g1):Ay g f.s0 f.s1 f.a0 d e c=k5 g (f::f4 d e (m5 c)):=by
 unfold Ay;rw[y5,y5,gV,y5,D9]
 have i :
   ((((0|||(f.s1&&&f1 d)|||d8 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||d8 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m5 c))|||d8 (m5 c))) =
   d8 (f::f4 d e (m5 c)):=by
  simp only[f4,d8,T0,L8,L3,G8];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (d8 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f1 (m5 c)).testBit r<;>cases (d8 (m5 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (f::f4 d e (m5 c)) from congrArg (g^^^·) i];set h:=g^^^d8 (f::f4 d e (m5 c))
 simp only[i0,gU,S9,f4,all_cons,all_append,all_reverse,
  k8,y9,m6,S2,Au,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Bn (ws:e9) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ke (c:e9):∀ s d k,Bn c s d k=v8 (l9 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def B8 (d:ℕ) (ws:e9) (e:ℕ) (k:ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Kd (c:ℕ) (e:e9):∀ d k,B8 c e d k=o6 c (l9 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA false (B8 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (B8 c f (lor d w.a0) k) (B8 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def F8 (j m k l:ℕ) (e:J) (h i:W J) (f:e9):aa :=
 v8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v8 i s1 d1 fun g6 d2 =>
 Bn f g6 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA false
     (o6 d h (lor g e.s0) fun c1 =>
      o6 d i c1 fun c2 =>
      B8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o6 d h (lor g e.a0) fun c1 =>
      o6 d i c1 fun c2 =>
      B8 d f c2 fun c3=>beq c3 j)
     (o6 d h (lor g e.s1) fun c1 =>
      o6 d i c1 fun c2 =>
      B8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA false (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Ix (i:ℕ) (h c:J) (e f:W J) (d:e9):F8 i h.s0 h.s1 h.a0 c e f d=k5 i (h::c::f4 e f (l9 d)):=by
 unfold F8;rw[y5,y5,Ke,y5,D9]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f1 e)|||d8 e) |||
    ((lor h.s1 c.s1|||f1 e)&&&f1 f)|||d8 f) |||
    (((lor h.s1 c.s1|||f1 e)|||f1 f)&&&f1 (l9 d))|||d8 (l9 d))) =
   d8 (h::c::f4 e f (l9 d)):=by
  simp only[f4,d8,f1,T0,L8,L3,G8,h9,h7];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f1 e).testBit r <;>
  cases (d8 e).testBit r<;>cases (f1 f).testBit r<;>cases (d8 f).testBit r <;>
  cases (f1 (l9 d)).testBit r<;>cases (d8 (l9 d)).testBit r<;>rfl
 rw[show xor i _=i^^^d8 (h::c::f4 e f (l9 d)) from congrArg (i^^^·) j];set g:=i^^^d8 (h::c::f4 e f (l9 d))
 simp only[i0,Kd,S9,f4,all_cons,all_append,all_reverse,
  k8,y9,m6,S2,Au,h7,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def Q4 (k h g f:ℕ) (i j:W J) (e:e9):aa :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun g6 d2 =>
 Bn e g6 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   o6 d i l fun c1 =>
   o6 d j c1 fun c2 =>
   B8 d e c2 fun c3=>beq c3 k
  AA
   (AA false (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma Q0 (g:ℕ) (f:J) (d e:W J) (c:e9):Q4 g f.s0 f.s1 f.a0 d e c=k5 g (f::f4 d e (l9 c)):=by
 unfold Q4;rw[y5,y5,Ke,y5,D9]
 have i :
   ((((0|||(f.s1&&&f1 d)|||d8 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||d8 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (l9 c))|||d8 (l9 c))) =
   d8 (f::f4 d e (l9 c)):=by
  simp only[f4,d8,T0,L8,L3,G8];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (d8 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f1 (l9 c)).testBit r<;>cases (d8 (l9 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (f::f4 d e (l9 c)) from congrArg (g^^^·) i];set h:=g^^^d8 (f::f4 d e (l9 c))
 simp only[i0,Kd,S9,f4,all_cons,all_append,all_reverse,
  k8,y9,m6,S2,Au,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Cd (d:ℕ) (ws:W J)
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
lemma Kk (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Cd c s r q p o=match s.filter (fun w=>!k8 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
 have t:∀ (l:W J) (g:W J) (e h:ℕ),
   (g=[]/\e=0/\h=0 \/
    (∃ d,g=[d]/\e=succ d.tt/\h=0) \/
    (∃ d j,g=[d,j]/\e=succ d.tt/\h=succ j.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun e h=>AA (AA (p (AN e) (AN h)) (q (AN e)) (beq h 0)) r (beq e 0))
    (fun w _ i e h=>AA (AA (AA (AA o (i e (succ w.tt)) (beq h 0)) (i (succ w.tt) 0) (beq e 0)) (i e h) (beq (land c w.a0) 0)) (i e h) (beq (land c w.s0) 0))
    l e h =
   match g++l.filter (fun w=>!k8 c w) with
   | []=>r
   | [d]=>q d.tt
   | [d,j]=>p d.tt j.tt
   | _::_::_::_=>o:=by
  intro l;induction l with
  | nil=>intro g e h f;rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩<;>rfl
  | cons w tl i =>
   intro g e h f;dsimp only;rw[BM];have m:(!k8 c w)=!((beq (land c w.s0) 0)||(beq (land c w.a0) 0)):=rfl;rw[m];cases hs:beq (land c w.s0) 0
   . cases ha:beq (land c w.a0) 0
     . simp only[an,ai,↓reduceIte];rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩
       . exact i [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i0,↓reduceIte] using this
       . simp only[cd,Nat.beq,i0];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Cd;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Kt (d:ℕ) (ws:e9)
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
lemma Kc (d:ℕ) (m:e9) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Kt d m j i h g=Cd d (l9 m) j i h g:=by
 have o:∀ (l:e9) (c e:ℕ),
   e9.rec (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ _ _ _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    l c e =
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    (l9 l) c e:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl f=>intro c e;dsimp only[l9];rw[f c (succ w.tt),f (succ w.tt) 0,f c e];rfl
 exact o m 0 0
def E9 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) false (fun x _ ih=>AA ih true (beq z x.tt)) ws
lemma kQ (z:ℕ) (c:W J):E9 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (E9 z d) true (beq z x.tt)=_;rw[i0,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w3 (d z:ℕ) (ws:W J):aa:=AA (AA (AA true false (E9 z ws)) false (beq z d)) false (beq z 0)
def n7 (z:ℕ) (ws:W J):aa:=AA (AA true false (E9 z ws)) false (beq z 0)
def n8 (d z:ℕ) (ws:W J):aa:=AA (AA true false (E9 z ws)) false (beq z d)
lemma Kh {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w3 c z d=true:=by
 unfold w3;simp only[i0,kQ]
 have l:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) g
 have j:beq z c=false:=by
  cases h:beq z c
  . rfl
  . exact absurd (beq_eq.mp h) f
 have i:(d.map J.tt).contains z=false:=by
  cases h:(d.map J.tt).contains z
  . rfl
  . exact absurd (bp.mp h) e
 simp only[l,j,i,ad,↓reduceIte]
lemma dZ {c z:ℕ} {d:W J} (h:w3 c z d=true):n7 z d=true:=by unfold w3 at h;unfold n7;simp only[i0] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:E9 z d<;>simp_all
lemma eH {c z:ℕ} {d:W J} (h:w3 c z d=true):n8 c z d=true:=by unfold w3 at h;unfold n8;simp only[i0] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:E9 z d<;>simp_all
def Dd (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Lg (d:W J):∀ c k,Dd d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Dd d (x::c) k=_;rw[e];simp
def Co (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Lc (d c:W J):∀ k,Co d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Co e c (fun r=>k (x::r))=_;rw[f];rfl
def By (l:j4) (d:W J) (k:W J->aa):aa :=
 j4.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Bz (l:g1) (d:W J) (k:W J->aa):aa :=
 g1.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Bt (l:e9) (d:W J) (k:W J->aa):aa :=
 e9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Kp (l:j4):∀ c k,By l c k=k ((M6 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change By d (w::c) k=_;rw[e];simp[M6]
lemma Kq (l:g1):∀ c k,Bz l c k=k ((m5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Bz d (w::c) k=_;rw[e];simp[m5]
lemma Ko (l:e9):∀ c k,Bt l c k=k ((l9 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Bt d (w::c) k=_;rw[e];simp[l9]
def r9:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match r9 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Aw (c:W J) (h:J):r9 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match r9 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def l7 (f e d:W J):W J :=
 match r9 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma hI (c:W J) (h:J) (e d:W J):l7 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[l7,Aw]
lemma A3 (f e c:W J):AV (l7 f e c) (f4 f e c):=by
 unfold l7 f4;cases f with
 | nil=>simp only[r9,BN,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Aw,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def L2 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c false ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c true x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Co e initP fun m=>k hasH h m)
lemma At (f g:W J) (k:aa->J->W J->aa):L2 f g k=match r9 f with | none=>k false ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k true h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c false ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c true x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match r9 l with
   | none=>c false ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c true h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,r9 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg r9 i).trans (Aw _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[r9,r])
 unfold L2;rw[v];cases r9 f with
 | none=>simp[Lc]
 | some p=>simp[Lc]
def U4 (e f:W J) (d:j4) (k:W J->aa):aa :=
 L2 e f fun hasH h m=>By d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z3 (e f:W J) (d:g1) (k:W J->aa):aa :=
 L2 e f fun hasH h m=>Bz d m fun r0=>AA (k r0) (k (h::r0)) hasH
def y8 (e f:W J) (d:e9) (k:W J->aa):aa :=
 L2 e f fun hasH h m=>Bt d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma iQ (d e:W J) (c:j4) (k:W J->aa):U4 d e c k=k (l7 d e (M6 c)):=by
 unfold U4 l7;rw[At];cases r9 d with
 | none=>simp[Kp]
 | some p=>simp[Kp]
lemma r8 (d e:W J) (c:g1) (k:W J->aa):z3 d e c k=k (l7 d e (m5 c)):=by
 unfold z3 l7;rw[At];cases r9 d with
 | none=>simp[Kq]
 | some p=>simp[Kq]
lemma y6 (d e:W J) (c:e9) (k:W J->aa):y8 d e c k=k (l7 d e (l9 c)):=by
 unfold y8 l7;rw[At];cases r9 d with
 | none=>simp[Ko]
 | some p=>simp[Ko]
lemma jA {f e:W J} (h:AV f e):f1 f=f1 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f1,g]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma iZ {f e:W J} (h:AV f e):d8 f=d8 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=jA ‹_›;simp[d8,i,g]
 | swap x y l=>simp only[d8,f1];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (d8 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma gT (c:ℕ) {g f:W J} (h:AV g f):m6 c g=m6 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[m6,i]
 | swap x y l=>simp[m6,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Kf (c:ℕ) {e d:W J} (h:AV e d):k5 c e=k5 c d:=by
 rw[D9,D9,iZ h,gT _ h]
 have f:e.all (k8 (c^^^d8 d))=d.all (k8 (c^^^d8 d)):=by
  cases i:e.all (k8 (c^^^d8 d))<;>cases g:d.all (k8 (c^^^d8 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (k8 (c^^^d8 d))=true:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (k8 (c^^^d8 d))=true:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma B4 (f:ℕ) (g:J) (d e c:W J):k5 f (g::l7 d e c)=k5 f (g::f4 d e c) :=
 Kf f (List.Perm.cons g (A3 d e c))
lemma Q1 (g:ℕ) (h c:J) (e f d:W J):k5 g (h::c::l7 e f d)=k5 g (h::c::f4 e f d) :=
 Kf g (List.Perm.cons h (List.Perm.cons c (A3 e f d)))
lemma H2 (d:aa) {g f:W J} (h:AV g f):b3 d g=b3 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[o5,i]
 | swap x y l=>simp[o5,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w4 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) false (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Ku (c:ℕ) (d:W J):w4 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w4];rfl
  | cons _ _=>simp[w4]
def w5 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) false (fun a t _=>AD (motive:=fun _=>aa) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def B0 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) false (fun a t _=>AD (motive:=fun _=>aa) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA false (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def h5 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma x9 (c:W J):h5 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h5 _+1=_+1;rw[d]
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) false (fun tt _=>AE (motive:=fun _=>aa) false (fun g _=>AE (motive:=fun _=>aa) false (fun h _=>AE (motive:=fun _=>aa) false (fun f _=>AE (motive:=fun _=>aa) false (fun e _=>AE (motive:=fun _=>aa) false (fun i _=>AE (motive:=fun _=>aa) false (fun x _=>AE (motive:=fun _=>aa) false (fun y _=>AE (motive:=fun _=>aa) false (fun zc _=>AE (motive:=fun _=>aa) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j3 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) false (fun tt _=>AE (motive:=fun _=>aa) false (fun g _=>AE (motive:=fun _=>aa) false (fun h _=>AE (motive:=fun _=>aa) false (fun f _=>AE (motive:=fun _=>aa) false (fun e _=>AE (motive:=fun _=>aa) false (fun i _=>AE (motive:=fun _=>aa) false (fun x _=>AE (motive:=fun _=>aa) false (fun y _=>AE (motive:=fun _=>aa) false (fun zc _=>AE (motive:=fun _=>aa) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Ce (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA false
  (let f:=sub pz a.c;
   AA false
    (AA false
     (let baseZ0:=lor (lor (b9 l) (b9 j)) a.a0;
      AE (motive:=fun _=>aa) false (fun tt _ =>
      AE (motive:=fun _=>aa) false (fun m _ =>
      AE (motive:=fun _=>aa) false (fun n _ =>
       Dd l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA false
          (let h:=sub f a.c;
           AA false
            (AA false
             (AE (motive:=fun _=>aa) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (AA false
          (AE (motive:=fun _=>aa) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (w3 k tt ws))
    (beq (land f d) d))
  (E6 ls a.tt tt)
def t8 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>false) (fun a i ih f=>AA (ih (a::f)) true (AA false (Ce k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev r7:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g1->ℕ->aa
abbrev t9:=J->aa->J->aa->ℕ->ℕ->W J->W J->e9->ℕ->aa
abbrev J7:=J->J->W J->W J->j4->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def z8 (j m:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) true (m a b g d h e k i f (lor a.tt b.tt))) true (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def K1 (ls:ℕ) (m j:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) true (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) false (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) true (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def K0 (ls:ℕ) (g m:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) true (m a b h d i e k j f (lor a.tt b.tt))) true (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) false (ble tt ls)) false (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def C4 (ls:ℕ) (j:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) true
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) false (ble tt ls)))
    false (ble (lor a.tt q) ls))
  l m0 p1 p0
def C2 (j:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) true (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def C3 (ls:ℕ) (m j:r7) (a:J) (k:W J) (l:g1) (m0:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) true (j a b g e h f k i d (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) false (ble tt ls))
      false (ble b.tt ls)))
    (AA (C2 j a k d (b::i) (lor g b.s1) (lor h b.s0)) true (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def C5 (f i:r7) (l2:g1) (d:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) true (z8 f i a h g [] e d))
  l2 d p1 p0
def I2 (ls:ℕ) (e h:r7) (l2:g1) (d:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) true (AA
     (AA (K0 ls e h a i g [] f d) (K1 ls e h a i g [] f d) (ble a.tt ls))
     (z8 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def C6 (ls:ℕ) (i g:r7) (l2:g1) (d:W J) (p1 p0:ℕ):aa :=
 g1.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>false)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) true
     (AA (C3 ls i g a2 h e [] f d) (C4 ls g a2 h e [] f d) (ble a2.tt ls)))
    false (ble q ls))
  l2 d p1 p0
def p3 (ls:ℕ) (d e:r7) (l2:g1):aa :=
 AA
  (g1.rec (motive:=fun _=>aa) false
   (fun a _ _ _ f _ =>
    AA (I2 ls d e l2 [] 0 0)
     (AA (C6 ls d e f [a] a.s1 a.s0) true (z8 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (C5 d e l2 [] 0 0)
  (beq ls 0)
def R2 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j4) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA false
  (AA false
   (let m:=xor g h
    j1 d tt k l h g m a b fun nw =>
     U4 n o i fun r =>
      AE (motive:=fun _=>aa) false (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n7 tt ws))
  (beq (land f e) e)
def R8 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j4) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA false
  (AA false
   (let n:=xor g h
    j3 d tt l m h g n a b fun nw =>
     U4 o p i fun r =>
      AE (motive:=fun _=>aa) false (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n8 k tt ws))
  (beq (land f e) e)
def D7 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j4) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA false (R2 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def A4 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j4) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA false (R8 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Z2 (m:ℕ) (dA dO:J7) (a:J) (zt zl zh:ℕ) (l:W J) (n:j4) (m0:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) true
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA false (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    true
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA false (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Ct (n ls:ℕ) (dO:J7) (a:J) (zt zl zh:ℕ) (m:W J) (l:j4) (m0:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b h q i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) true
     (let tt:=lor zt b.tt
      AA
       (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
       AA false (dO a b m k i tt d g f e) (beq (lor (lor j h) f) n))
       false (ble tt ls)))
    false (ble (lor zt q) ls))
  l m0 p0
def Cg (n:ℕ) (dO:J7) (a:J) (zt zl zh:ℕ) (m:W J) (l:j4) (m0:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) true
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA false (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Cs (m ls:ℕ) (dA dO:J7) (a:J) (zt zl zh:ℕ) (l:W J) (n:j4) (m0:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b i q h ih k j =>
   AA
    (AA
     (AA (ih (b::k) (lor j b.s0)) true
      (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
       AA false (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
     true
     (AA
      (let tt:=land zt b.tt
       AA
        (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
        AA false (dA a b l k h tt d g f e) (beq (lor (lor j i) f) m))
        false (ble tt ls))
      false (ble b.tt ls)))
    (AA (Cg m dO a zt zl zh l h (b::k) (lor j b.s0)) true
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA false (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Cv (g ls:ℕ) (dA dO:J7) (l1:j4) (d:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) true
     (AA (Cs g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Ct g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    false (ble q ls))
  l1 d p0
def Cu (g:ℕ) (dA dO:J7) (l1:j4) (d:W J) (p0:ℕ):aa :=
 j4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) true (Z2 g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def D8 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j4):aa :=
 let dA:=R2 e d pz f ws
 let dO:=R8 k e d pz f ws
 AA
  (j4.rec (motive:=fun _=>aa) false
   (fun a _ _ j _ =>
    AA
     (N3 ws fun _ l2 =>
      p3 ls
       (fun a b _ _ m g l n h tt=>D7 i e d pz f ws a b m g l n (j2 (m5 h)) tt)
       (fun a b _ _ m g l n h tt=>A4 k i e d pz f ws a b m g l n (j2 (m5 h)) tt)
       l2)
     (AA (Cv i ls dA dO j [a] a.s0) true (Z2 i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Cu i dA dO o [] 0)
  (beq ls 0)
def U2 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g1) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA false
   (let x:=xor l m
    AA
     (j1 e tt n u m l x a b fun nw=>z3 v z s fun r=>k nw r)
     (j3 e tt n u m l x a b fun nw=>z3 v z s fun r=>k nw r)
     t)
   (AA (n7 tt ws) (n8 z0 tt ws) t)
 AA (AA (AA (AA false
   (let g:=sub (sub i a.c) b.c
    AA false (q fun nw r=>AE (motive:=fun _=>aa) false (fun g _=>h nw.tt g (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty)) (add g 1)) (beq (land g d) d))
   (ble (succ sz) j)) true (AA false
   (let o:=sub i b.c
    AA false (q fun nw r=>AE (motive:=fun _=>aa) false (fun o _=>h nw.tt o (nw::b::r)) (add o 1)) (beq (land o d) d))
   (beq (lor f b.s0) w))) true (AA false
   (let p:=sub i a.c
    AA false (q fun nw r=>AE (motive:=fun _=>aa) false (fun p _=>h nw.tt p (nw::a::r)) (add p 1)) (beq (land p d) d))
   (beq (lor f a.s0) w))) true (AA false (q fun nw r=>AE (motive:=fun _=>aa) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def M0 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g1):aa :=
 p3 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA false (U2 k o d e f sz pz j ws false a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA false (U2 k o d e f sz pz j ws true a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def P5 (h j:t9) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) true (j a ka b kb f d i g e (lor a.tt b.tt))) true (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Hj (ls:ℕ) (j h:t9) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) true (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) false (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) true (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Hi (ls:ℕ) (f j:t9) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) true (j a ka b kb g d i h e (lor a.tt b.tt))) true (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) false (ble tt ls)) false (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Cy (ls:ℕ) (h:t9) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) true
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) false (ble tt ls)))
    false (ble (lor a.tt q) ls))
  i m0 p1
def Cj (h:t9) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) true (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Cx (ls:ℕ) (j h:t9) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) true (h a ka b kb f e i g d (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) false (ble tt ls))
      false (ble b.tt ls)))
    (AA (Cj h a ka i d (b::g) (lor f b.s1)) true (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Cz (e i:t9) (l1:e9) (g:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) true (P5 e i a ka h f [] d))
  l1 g p1
def Da (ls:ℕ) (d g:t9) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) true (AA
     (AA (Hi ls d g a ka h f [] e) (Hj ls d g a ka h f [] e) (ble a.tt ls))
     (P5 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Db (ls:ℕ) (h f:t9) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>false)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) true
     (AA (Cx ls h f a2 ka2 g d [] e) (Cy ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    false (ble q ls))
  l1 i p1
def x6 (ls:ℕ) (d e:t9) (l1:e9):aa :=
 AA
  (e9.rec (motive:=fun _=>aa) false
   (fun a ka _ _ f _ =>
    AA (Da ls d e l1 [] 0)
     (AA (Db ls d e f [a] a.s1) true (P5 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Cz d e l1 [] 0)
  (beq ls 0)
def M1 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:e9) (tt g:ℕ):aa :=
 AA false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j1 d tt f i h e l a b fun nw=>y8 m n j fun r=>AE (motive:=fun _=>aa) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def M4 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:e9) (tt g:ℕ):aa :=
 AA false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j3 d tt f i h e m a b fun nw=>y8 n o j fun r=>AE (motive:=fun _=>aa) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def E1 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA false (let h:=land m g;let l:=xor g h;AA false (AA false (AA false (j1 e tt m s h g l a b fun nw=>y8 n p k fun r=>AE (motive:=fun _=>aa) false (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (F8 q h g l d n p k)) (z6 q j h l d.s0 d.a0)) (beq (land i f) f)
def E3 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA false (let h:=land m g;let l:=xor g h;AA false (AA false (AA false (j3 e tt m t h g l a b fun nw=>y8 n p k fun r=>AE (motive:=fun _=>aa) false (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n8 s tt ws)) (F8 q h g l d n p k)) (z6 q j h l d.s0 d.a0)) (beq (land i f) f)
def Bg (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:e9) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA false (let h:=land i g;AA false (AA false (let o:=xor g h;j1 e tt i n h g o a b fun nw=>y8 j q k fun r=>AE (motive:=fun _=>aa) false (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n7 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Bk (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:e9) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA false (let h:=land i g;AA false (AA false (let p:=xor g h;j3 e tt i o h g p a b fun nw=>y8 j s k fun r=>AE (motive:=fun _=>aa) false (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n8 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def G3 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e9) (tt:ℕ):aa :=
 AA false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (M1 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def G6 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e9) (tt:ℕ):aa :=
 AA false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (M4 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def R6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e9) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA false (E1 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (AA false (M1 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def R9 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA false (E3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (AA false (M4 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA false (Bg j e d i ws a b p q h tt l n o m) k) true (AA false (AA false (E1 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (AA false (AA false (E1 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (AA false (M1 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p7 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:e9) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA false (Bk j k e d i ws a b q r h tt m o p n) l) true (AA false (AA false (E3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (AA false (AA false (E3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (AA false (M4 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def M9 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (G3 l e d pz h ws a b j f i k g tt)
       (R6 l e d pz h ws a b b j f i k g tt) kb)
  (AA (R6 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def N2 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (G6 i m e d pz h ws a b k f j l g tt)
       (R9 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (R9 i m e d pz h ws a b a k f j l g tt)
       (p7 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Ba (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:e9):aa :=
 x6 ls (fun a _ b _=>G3 g e d pz f ws a b)
        (fun a _ b _=>G6 h g e d pz f ws a b) l1
def Ca (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Ck pz e ws fun _ i =>
  x6 ls (M9 g e d pz f ws) (N2 h g e d pz f ws) i
def Cb (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=G3 l e d pz k ws
 let drO:=G6 m l e d pz k ws
 let doA:=M9 l e d pz k ws
 let doO:=N2 m l e d pz k ws
 x6 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Cc (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=G3 l e d pz k ws
 let drO:=G6 m l e d pz k ws
 let doA:=M9 l e d pz k ws
 let doO:=N2 m l e d pz k ws
 x6 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def I1 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9):aa :=
 AA
  (Kt (xor i dup) l1d
   (AA (t8 g i e h ls pz true j ws ws []) true (Ca g i e d ls pz f ws))
   (fun v1=>AA (t8 g i e h ls pz true j ws ws []) true (Cb g i e d ls pz f ws l1d v1))
   (Cc g i e d ls pz f ws l1d)
   (Ba g i e d ls pz f ws l1d))
  (AA (t8 g i e h ls pz true j ws ws []) true
   (Ck pz e ws fun _ k =>
    x6 ls (p5 i e d pz true f ws) (p7 g i e d pz true f ws) k))
  (beq h i)
def Ax (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
 let l:=land a.lo b.lo
 let n:=land a.hi b.hi
 let f:=xor l n
 let d:=lor t o
 AA false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA false
    (let h:=land l f
    let m:=xor f h
    AA false
     (AA false
      (AA false
       (j1 e tt l n h f m a b fun nw =>
        y8 p s k fun r =>
         AE (motive:=fun _=>aa) false (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (Q4 j h f m p s k))
     (AA (beq (lor d m) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bb (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
 let l:=lor a.lo b.lo
 let n:=lor a.hi b.hi
 let f:=xor l n
 let d:=lor u o
 AA false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA false
    (let h:=land l f
    let m:=xor f h
    AA false
     (AA false
      (AA false
       (j3 e tt l n h f m a b fun nw =>
        y8 p s k fun r =>
         AE (motive:=fun _=>aa) false (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n8 t tt ws))
      (Q4 j h f m p s k))
     (AA (beq (lor d m) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bw (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g1):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g1) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA false
    (AA
     (j1 g tt w z0 j i p a b fun nw=>z3 n o f fun r=>k nw r)
     (j3 g tt w z0 j i p a b fun nw=>z3 n o f fun r=>k nw r)
     z)
    (AA (n7 tt ws) (n8 zb tt ws) z)
  AA
   (AA
    (AA false
     (let x:=sub e b.c
      AA false (z1 (xor i j) fun nw r=>AE (motive:=fun _=>aa) false (fun x _=>u nw.tt x (nw::b::r)) (add x 1)) (beq (land x d) d))
     (beq (lor v b.s0) q))
    true
    (AA false
     (let y:=sub e a.c
      AA false (z1 (xor i j) fun nw r=>AE (motive:=fun _=>aa) false (fun y _=>u nw.tt y (nw::a::r)) (add y 1)) (beq (land y d) d))
     (beq (lor v a.s0) q)))
   true
   (let h:=lor s l
    AA false
     (let p:=xor i j
     AA false
      (AA false
       (z1 p fun nw r=>AE (motive:=fun _=>aa) false (fun e _=>u nw.tt e (nw::r)) (add e 1))
       (Ay q j i p n o f))
      (AA (beq (lor h p) q) true (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g1) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA false (bOneG false a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g1) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA false (bOneG true a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p3 ls z2 za l2
def N5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:e9):aa :=
 AA
  (x6 ls (fun a _ b _=>Ax h e d pz f ws a b)
          (fun a _ b _=>Bb i h e d pz f ws a b) j)
  (N3 ws fun _ l2=>Bw i h e d ls pz f ws l2)
  (beq g h)
def N6 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g1):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g1) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA false
    (let w:=land h p
     let z:=xor p w
     AA
      (j1 g tt h l w p z a b fun nw=>z3 m o f fun r=>k nw r)
      (j3 g tt h l w p z a b fun nw=>z3 m o f fun r=>k nw r)
      v)
    (AA (n7 tt ws) (n8 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA false
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA false (j tt q c) (k5 u c)) y)
     (beq (land q d) d)) true (AA false
    (let z0:=sub e b.c
     AA false (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) true (AA false
    (let z1:=sub e a.c
     AA false (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) true (AA false (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:g1) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA false (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG false a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:g1) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA false (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG true a b s i m o f tt e h l) (beq (land e d) d)
 p3 ls x z2 l2
def T6 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h5 ws;let d:=succ nk
 AA (AA false
  (AA
   (N3 ws fun f l2=>AA false (M0 k j h e d sz ls pz g ws l2) (beq f j))
   (Cm ws fun f l0=>AA false (D8 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) true (w4 i ws)
def U1 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h5 ws;let e:=succ nk
 AA (AA false (AA (AA (AA
  (N3 ws fun d l2=>AA (t8 h k g d ls pz true i ws ws []) true (N6 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Ki ws fun d dup l1d=>I1 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Kw ws fun d m=>AA (t8 h k g d ls pz false i ws ws []) true (N5 h k g f d ls pz j ws m)) (beq sz e))
  (Cm ws fun d l0=>AA false (D8 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) true (w4 l ws)
def x5 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w4 d ws,fun _ _ ws=>w4 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w5 false d f ws,fun _ _ ws=>w5 true d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>B0 false h d f ws,fun _ _ ws=>B0 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(T6 h d i g e (succ (succ k2)) ih0,U1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k9 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (x5 g d e h f k).2 ls pz ws else (x5 g d e h f k).1 ls pz ws
lemma R4 (e d f g c k:ℕ):x5 e d f g c (k+3)=(T6 e d g c (shiftRight c 5) (k+2) (x5 e d f g c (k+2)).1,U1 e d g c (shiftRight c 5) (k+2) (x5 e d f g c (k+2)).1 (x5 e d f g c (k+2)).2):=by rfl
def u9 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g4:=if chkT then (if beq (b3 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def t1 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i6 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n8 v tt ws else n7 tt ws) then [] else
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
 let other:=lor pmCut (b3 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then u9 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n a.s0 a.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n b.s0 b.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then u9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def B9 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g4
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=f4 j k g
  t1 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  t1 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  B9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k4 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g4
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  B9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def H4 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g4 :=
 let tt:=xor h a.tt
 if !E6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w3 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (b3 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g4
 | [],_,_=>[]
 | a::post,h,d =>
  H4 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w6 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def q0 (f g e nk:ℕ) (p:aa×g4):W (aa×g4) :=
 let sz:=h5 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (b3 false p.2.ws) g then
   (k4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (k4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (w6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma n5 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=true then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma n6 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g4->aa):(u9 d e g i h c).any f=if e then (beq (b3 false c) d&&f ⟨i,h,c⟩) else if g then (k5 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold u9;cases e<;>cases g<;>cases beq (b3 false c) d<;>cases k5 d c<;>simp
lemma eK (f a b:J) (d e c:W J):b3 false (f::a::b::f4 d e c)=lor (b9 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f4,g7,o5,A0,y4,e6,h7];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b3 false d).testBit r<;>cases (b3 false e).testBit r<;>cases (b3 false c).testBit r<;>rfl
lemma eQ (f a:J) (d e c:W J):b3 false (f::a::f4 d e c)=lor (lor (lor (lor (b9 d) (b9 e)) (b9 c)) f.s0) a.s0:=by
 simp only[f4,g7,o5,A0,y4,e6,h7];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b3 false d).testBit r<;>cases (b3 false e).testBit r<;>cases (b3 false c).testBit r<;>rfl
def l5 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i6 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n8 w tt ws else n7 tt ws) then [] else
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
 let r:=l7 v z p
 let other:=lor pmCut (b3 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then u9 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n a.s0 a.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n b.s0 b.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then u9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma dM (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g4->aa):(l5 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b3 d []) (b3 d e)) [] e c h).any P=(t1 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b3 d []) (b3 d c)) (f4 [] c e) e h).any P:=by
 have l:lor (lor (b3 d []) (b3 d e)) (b3 d c)=lor (lor (b3 d []) (b3 d c)) (b3 d e):=by
  simp only[x7,h7,Nat.zero_or];exact bh _ _
 have r:l7 [] e c=f4 [] c e:=by simp[l7,f4,r9]
 unfold l5 t1;simp only[l,r,List.isEmpty_nil]
lemma N0 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma dI (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g4->aa):(l5 l s i d j sz m p ws a b (e6 d a) (e6 d b) (lor (b3 d (e++[h])) (b3 d g)) (e++[h]) g f c).any P=(t1 l s i d j sz m p ws b a (e6 d b) (e6 d a) (lor (b3 d (f++[h])) (b3 d g.reverse)) (f4 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (b3 d (e++[h])) (b3 d g)) (b3 d f) =
   lor (lor (b3 d (f++[h])) (b3 d g.reverse)) (b3 d e):=by
  simp only[A0,o5,x7,y4,h7,co];apply au;intro r;simp only[ar];cases (b3 d e).testBit r<;>cases (e6 d h).testBit r<;>cases (b3 d g).testBit r<;>cases (b3 d f).testBit r<;>rfl
 have hr:l7 (e++[h]) g f=f4 (f++[h]) g.reverse e:=by simp[hI,f4]
 have a1:(e++[h]).isEmpty=false:=by cases e<;>rfl
 have v:i6 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   i6 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[N0 c a.tt b.tt];cases h1:i6 m a.tt b.tt _<;>cases h2:i6 m b.tt a.tt _
  . rfl
  . exfalso;rw[C0] at h2;rw[(C0 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[C0] at h1;rw[(C0 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l5 t1;dsimp only;rw[v]
 simp only[y,hr,a1,N0 c a.tt b.tt,t,a0,N0 c a.b b.b,
  N0 c a.lo b.lo,N0 c a.hi b.hi,q]
 cases i6 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then n8 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else n7 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma D6 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BU d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BU d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma u4 {c a b z:ℕ} (h:i6 c a b z=true) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (C0 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma H7 {c a b z:ℕ} (h:c < z):i6 c a b z=true:=(C0 ..).mpr (inr (inr (inr h)))
lemma La {c a b z:ℕ} (h:b=c):i6 c a b z=true:=(C0 ..).mpr (inr (inr (inl h)))
lemma dL (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g4->aa):∀ j g,(B9 q v i d e sz ls pz ws a (e6 d a) l j g (lor (b3 d l) (b3 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(t1 q v i d e sz ls pz ws a b (e6 d a) (e6 d b) (lor (b3 d l) (b3 d (o++g))) (f4 l (o++g) c) c t).any P=true:=by
 have z:∀ (p m:W J) (b:J),lor (lor (b3 d p) (b3 d m)) (e6 d b)=lor (b3 d p) (b3 d (b::m)):=fun p m b=>by
  change (b3 d p|||b3 d m)|||e6 d b=b3 d p|||(e6 d b|||b3 d m);rw[bg,bh (b3 d m) (e6 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[B9,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[B9,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,false,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,true,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases D6 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma dN (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g4->aa):∀ l f,(k4 p r j d i sz ls pz ws l f (b3 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(t1 p r j d i sz ls pz ws a b (e6 d a) (e6 d b) (lor (b3 d (m++f)) (b3 d g)) (f4 (m++f) g c) c o).any P=true:=by
 have q:∀ (x:J) (v:W J),lor (b3 d v) (e6 d x)=b3 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,b3 d f=lor (b3 d f) (b3 d []):=fun f=>by change b3 d f=b3 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k4,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[k4,ap,ae,q,ih (a::f)];rw[h0 f,dL];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases D6 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Iq (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g4->aa):(k4 j m i d f y ls z p p [] 0).any P=true<->∃ g a e b c,f2 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l5 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b3 d g) (b3 d e)) g e c s).any P=true:=by
 have o:=dN j m i d f y ls z p P p [];simp only[x7,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then t1 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b3 d g) (b3 d e)) (f4 g e c) c s
   else l5 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b3 d g) (b3 d e)) g e c s).any P=true
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases D6 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BU t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,dM] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BU t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,dI,AO] using r
 cases p with
 | nil=>simp only[f2];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f2];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v true (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse false (by simpa only[K,ad,↓reduceIte] using hx)
lemma U7 (x:J) (c:W J):lor (e7 c) x.s1=e7 (x::c):=bh _ _
lemma E8 (x:J) (c:W J):lor (b9 c) x.s0=b9 (x::c):=bh _ _
lemma z4 (p m:W J) (x:J):lor (lor (e7 p) (e7 m)) x.s1=lor (e7 p) (e7 (x::m)):=by change (e7 p|||e7 m)|||x.s1=e7 p|||(x.s1|||e7 m);rw[bg,bh (e7 m) x.s1]
lemma q1 (p m:W J) (x:J):lor (lor (b9 p) (b9 m)) x.s0=lor (b9 p) (b9 (x::m)):=by change (b9 p|||b9 m)|||x.s0=b9 p|||(x.s0|||b9 m);rw[bg,bh (b9 m) x.s0]
lemma U6 (p:W J):e7 p=lor (e7 p) (e7 []):=by change e7 p=e7 p|||0;simp
lemma E7 (p:W J):b9 p=lor (b9 p) (b9 []):=by change b9 p=b9 p|||0;simp
lemma lB (a:J):a.s1=e7 [a]:=by change a.s1=a.s1|||0;simp
lemma Ll (a:J):a.s0=b9 [a]:=by change a.s0=a.s0|||0;simp
lemma E5 {x y:ℕ} (h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma A8 {x y:ℕ} (h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma y7 {x y:ℕ} (h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma H5 {x y:ℕ} (h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Jb (o:ℕ) (k2:W J) (y v:r7):let S1 p m:=lor (e7 p) (e7 m)
  let S0 p m:=lor (b9 p) (b9 m)
  let Hit a b e c d :=
   (i6 o a.tt b.tt (land a.tt b.tt)=true /\
    y a b (S1 e c) (e7 d) (S0 e c) (b9 d) e c (e5 d) (land a.tt b.tt)=true) \/
   (i6 o a.tt b.tt (lor a.tt b.tt)=true /\
    v a b (S1 e c) (e7 d) (S0 e c) (b9 d) e c (e5 d) (lor a.tt b.tt)=true)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p3 o y v (e5 k2)=true->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p3 o y v (e5 k2)=true):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (z8 y v a e (e5 f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[z8,e5,d2]
  | cons b d ih =>
   intro c o0;unfold z8 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[z4,q1,ih (b::c) o0];have hp:∀ t,i6 o a.tt b.tt t=true:=fun t=>(C0 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (K1 o y v a e (e5 f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[K1,e5,d2]
  | cons b d ih =>
   intro c g l e1;unfold K1 at ih ⊢;dsimp only[e5];rw[g0,ae,s];dsimp only[S1,S0];rw[z4,q1,ih (b::c) g l e1];apply or_congr_left;simp only[i0,M8,Hit,S1,S0];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,ae,La (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,H7 (E5 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (G1 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (G1 a.tt b.tt) e1))
       . exact absurd (u4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (K0 o y v a e (e5 f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[K0,e5,d2]
  | cons b d ih =>
   intro c g l e3;unfold K0 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[z4,q1,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i6 o a.tt b.tt (lor a.tt b.tt)=true:=H7 (lt_of_lt_of_le e3 (S4 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i0];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,La (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,H7 (E5 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (Aq a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (C4 o v a e (e5 f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->C4 o v a e (e5 f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold C4;simp only[e5];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (i1 d))) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i0] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨H7 (E5 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[z4,q1] at h2;exact inr (ih1 h2)
     . simp only[c3,i0,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (u4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (G1 a.tt c2.tt) e1))
      . exact u4 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (i1 d))) o=false:=A8 (lt_of_lt_of_le m0 (fP (ws:=b::d) b2));simp only[c3,g0,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i0];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (u4 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (G1 a.tt b.tt) e1))
       . simp only[A8 (u4 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[z4,q1];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (C2 v a e (e5 f) c (S1 e c) (S0 e c)=true <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e7 d) (S0 e (m1++c)) (b9 d) e (m1++c) (e5 d) (lor a.tt b.tt)=true):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[C2,e5,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold C2 at ih ⊢;dsimp only[e5];rw[g0,ae];dsimp only[S1,S0];rw[z4,q1,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (C3 o y v a e (e5 f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->C3 o y v a e (e5 f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,i6 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>H7 (lt_of_lt_of_le e3 (S4 a.tt x.tt));unfold C3;simp only[e5];constructor
   . intro h;cases c3:ble (lor b.tt (i1 d)) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i0] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨H7 (E5 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[z4,q1] at h3;exact inr (ih1 h3)
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[z4,q1] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (i1 d)) o
     . simp only[g0,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i0];have s1:=u4 i g l (b1 b (by simp));simp only[A8 (lt_of_lt_of_le s1 (Aq a.tt b.tt)),A8 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[z4,q1];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Ka (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e7 j) (S0 e (m1++c)) (b9 j) e (m1++c) (e5 j) (lor a.tt c2.tt)=true:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (u4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Aq a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g0,ae];rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[z4,q1];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(C5 y v (e5 f) r (e7 r) (b9 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[C5,e5,d1]
  | cons a a1 ih=>intro r o0;unfold C5 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,U7,E8,ih (a::r) o0,U6 r,E7 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(I2 o y v (e5 f) r (e7 r) (b9 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[I2,e5,d1]
  | cons a a1 ih =>
   intro r g;unfold I2 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,U7,E8,ih (a::r) g,U6 r,E7 r,i0];apply or_congr_left;by_cases h4:beq a.tt o=true
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (E5 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (C6 o y v (e5 f) r (e7 r) (b9 r)=true->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->C6 o y v (e5 f) r (e7 r) (b9 r)=true):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold C6;simp only[e5];constructor
   . intro h;cases c3:ble (lor a2.tt (i1 a0)) o
     . simp only[c3,g0,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[U6 r,E7 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (E5 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[U7,E8] at h2;exact inr (ih1 h2)
     . simp only[c3,i0,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (i1 a0)) o=false:=by
      apply A8;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (u4 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (G1 r1.tt c2.tt) (Ka (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (u4 i g (b1 r1 k0) (b1 c2 k3)) (fQ (ws:=a2::a0) k0 k3)
     simp only[c3,g0,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g6 | s0
     . left;rw[U6 r,E7 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (E5 q)).2 (fun z hz=>b1 z (by simp[hz])) g6
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g6
     . right;rw[U7,E8];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p3;rw[i0];by_cases h0:beq o 0=true
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e5];rw[i0];by_cases h4:beq a.tt o=true
    . simp only[h4,↓reduceIte];rw[g0,ae,<- r0,b0,lB,Ll];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma fH (p:J->aa) (r:ℕ) (h j:t9) (l o:r7) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e7 g) c e (f3 p g) tt=l a b f (e7 g) (lor (b9 c) (b9 e)) (b9 g) c e (e5 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e7 g) c e (f3 p g) tt=o a b f (e7 g) (lor (b9 c) (b9 e)) (b9 g) c e (e5 g) tt) (ws:W J):x6 r h j (f3 p ws)=p3 r l o (e5 ws):=by
 have t:∀ a c d e f,P5 h j a (p a) c (f3 p d) e f=z8 l o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[P5,z8,f3,e5] at m ⊢;rw[hA,hO,q1,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Hj r h j a (p a) c (f3 p d) e f=K1 r l o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Hj,K1,f3,e5] at m ⊢;rw[hA,hO,q1,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Hi r h j a (p a) c (f3 p d) e f=K0 r l o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Hi,K0,f3,e5] at m ⊢;rw[hA,hO,q1,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Cy r j a (p a) c (f3 p d) e f=C4 r o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Cy,C4,f3,e5] at m ⊢;rw[hO,q1,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Cj j a (p a) c (f3 p d) e f=C2 o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Cj,C2,f3,e5] at m ⊢;rw[hO,q1,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Cx r h j a (p a) c (f3 p d) e f=C3 r l o a c (e5 d) e f (lor (b9 c) (b9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Cx,C3,f3,e5] at m ⊢;rw[hA,hO,q1,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Cz h j (f3 p d) c i=C5 l o (e5 d) c i (b9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Cz,C5,f3,e5] at m ⊢;rw[E8,m,E7 c,t]
 have y:∀ d c i,Da r h j (f3 p d) c i=I2 r l o (e5 d) c i (b9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Da,I2,f3,e5] at m ⊢;rw[E8,m,E7 c,b1,b0,t]
 have v:∀ d c i,Db r h j (f3 p d) c i=C6 r l o (e5 d) c i (b9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Db,C6,f3,e5] at m ⊢;rw[E8,m,E7 c,a1,a0]
 unfold x6 p3;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f3,e5] at hg ⊢;rw[Ll a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Ip (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):D8 r m i d t pz k s (j2 (f2 s))=p3 t (fun a b _ _ f o c g h tt=>D7 m i d pz k s a b f o c g (j2 (m5 h)) tt) (fun a b _ _ f o c g h tt=>A4 r m i d pz k s a b f o c g (j2 (m5 h)) tt) (e5 (f2 s)):=by
 let dA:=R2 i d pz k s;let z:=R8 r i d pz k s;let fA:r7:=fun a b _ _ f o c g h tt=>D7 m i d pz k s a b f o c g (j2 (m5 h)) tt;let v:r7:=fun a b _ _ f o c g h tt=>A4 r m i d pz k s a b f o c g (j2 (m5 h)) tt
 have hF:∀ a c e g j f,Z2 m dA z a a.tt a.lo a.hi c (j2 e) g f=z8 fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Z2,z8,j2,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,D7,A4];rw[j5]
 have c2:∀ a c e g j f,Ct m t z a a.tt a.lo a.hi c (j2 e) g f=C4 t v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ct,C4,j2,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A4];rw[j5]
 have a0:∀ a c e g j f,Cg m z a a.tt a.lo a.hi c (j2 e) g f=C2 v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Cg,C2,j2,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A4];rw[j5]
 have c3:∀ a c e g j f,Cs m t dA z a a.tt a.lo a.hi c (j2 e) g f=C3 t fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Cs,C3,j2,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,D7,A4];rw[j5]
 have c1:∀ e c p l,Cu m dA z (j2 e) c l=C5 fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[Cu,C5,j2,e5] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Cv m t dA z (j2 e) c l=C6 t fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Cv,C6,j2,e5] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change D8 r m i d t pz k s (j2 (f2 s))=p3 t fA v (e5 (f2 s));unfold D8;cases h0:beq t 0
 . cases b1:f2 s with
   | nil=>unfold p3;simp only[h0,j2,e5]
   | cons a y =>
    dsimp only[j2];cases b2:beq a.tt t
    . rw[E4,b1]
    . unfold p3;simp only[h0,e5,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p3;simp only[h0];exact c1 (f2 s) [] 0 0
lemma G0 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:r7) (v:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->i6 q a.tt b.tt (land a.tt b.tt)=true->j a b (lor (e7 e) (e7 f)) (e7 c) (lor (b9 e) (b9 f)) (b9 c) e f (e5 c) (land a.tt b.tt)=true->(l5 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b3 d e) (b3 d f)) e f c false).any (fun s=>k s.ls s.pz s.ws)=true) (a0:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->i6 q a.tt b.tt (lor a.tt b.tt)=true->l a b (lor (e7 e) (e7 f)) (e7 c) (lor (b9 e) (b9 f)) (b9 c) e f (e5 c) (lor a.tt b.tt)=true->(l5 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b3 d e) (b3 d f)) e f c true).any (fun s=>k s.ls s.pz s.ws)=true):p3 q j l (e5 (f2 o))=true->(k4 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Jb q (f2 o) j l).1 h;rw[Iq];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨false,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨true,a0 a b e f c r hp hd⟩)⟩
lemma F7 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:r7) (v:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l5 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b3 d e) (b3 d f)) e f c false).any (fun s=>k s.ls s.pz s.ws)=true->i6 r a.tt b.tt (land a.tt b.tt)=true/\i a b (lor (e7 e) (e7 f)) (e7 c) (lor (b9 e) (b9 f)) (b9 c) e f (e5 c) (land a.tt b.tt)=true) (a1:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l5 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b3 d e) (b3 d f)) e f c true).any (fun s=>k s.ls s.pz s.ws)=true->i6 r a.tt b.tt (lor a.tt b.tt)=true/\m a b (lor (e7 e) (e7 f)) (e7 c) (lor (b9 e) (b9 f)) (b9 c) e f (e5 c) (lor a.tt b.tt)=true):(k4 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=true->p3 r i m (e5 (f2 p))=true:=by
 intro l;rw[Iq] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Jb r (f2 p) i m).2 (((G9 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma R5 (g:J->aa) (o:ℕ) (c f:t9) (l:W J):x6 o c f (f3 g l)=p3 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f3 g (m5 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f3 g (m5 e)) m) (e5 l) :=
 fH g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[j5]) (fun _ _ _ _ _ _ _=>by simp only[j5]) l
lemma R3 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA false (if f then A4 l h d (shiftRight d 5) q k p a b g (b9 e) m o (j2 e) (lor a.tt b.tt) else D7 h d (shiftRight d 5) q k p a b g (b9 e) m o (j2 e) (land a.tt b.tt)) (i6 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l5 l h d false c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=false:=A8 (by omega);have i:ble (succ (succ c)) c=false:=A8 (by omega)
 cases f<;>(
  unfold D7 R2 A4 R8 j1 j3 l5;simp only[i0,iQ,fN,g7,ak,ad,↓reduceIte];first
  | (cases i6 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b3 false e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases n7 (land a.tt b.tt) p<;>simp[j,i,n6])
  | (cases i6 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b3 false e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases n8 l (lor a.tt b.tt) p<;>simp[j,i,n6]))
lemma Ju (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):D8 e f d (shiftRight d 5) r q k o (j2 (f2 o))=true->(k4 e f d false c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 intro h;rw[Ip] at h;refine G0 e f d false c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[j5] at p
 all_goals first
  | (have g:=R3 e f d c r q k o false a b (lor (b9 i) (b9 j)) i j l;simp only[ad,↓reduceIte,e6,g7] at g ⊢;rw[<- g];exact g2 m p)
  | (have g:=R3 e f d c r q k o true a b (lor (b9 i) (b9 j)) i j l;simp only[↓reduceIte,e6,g7] at g ⊢;rw[<- g];exact g2 m p)
lemma Jc (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(k4 e f d false c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=true->D8 e f d (shiftRight d 5) q p k j (j2 (f2 j))=true:=by
 intro m;rw[Ip];refine F7 e f d false c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=R3 e f d c q p k j false a b (lor (b9 h) (b9 i)) h i l;simp only[ad,↓reduceIte,e6,g7] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[j5,g7] using v⟩)
  | (have g:=R3 e f d c q p k j true a b (lor (b9 h) (b9 i)) h i l;simp only[↓reduceIte,e6,g7] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[j5,g7] using v⟩)
lemma R7 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA false (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA false
     (U2 i a0 d (shiftRight d 5) e p r k ws f a b y (b9 g) t z (e5 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (i6 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l5 i a0 d false e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=true:=H5 (by omega);have m:ble p e=true:=ble_eq.mpr b0;have h:∀ c:aa,(if c=true then false else false)=false:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=true then v else false)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=true then if j=true then v else false else false)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=true then if j=true then v else false else false)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold U2 j1 j3 l5
 simp only[i0,M8,r8,j5,g7,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases i6 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n7 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases i6 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n8 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,n5,n6];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma fX (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):M0 e f d (shiftRight d 5) c p r q k o (e5 (f2 o))=true->(k4 e f d false c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 intro h;unfold M0 at h;refine G0 e f d false c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=R7 e f d c p r q k o t false a b (lor (b9 i) (b9 j)) i j l;simp only[ad,↓reduceIte,e6,g7] at g ⊢;rw[<- g];exact g2 m v)
  | (have g:=R7 e f d c p r q k o t true a b (lor (b9 i) (b9 j)) i j l;simp only[↓reduceIte,e6,g7] at g ⊢;rw[<- g];exact g2 m v)
lemma eE (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(k4 e f d false c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=true->M0 e f d (shiftRight d 5) c o r q k j (e5 (f2 j))=true:=by
 intro m;unfold M0;refine F7 e f d false c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=R7 e f d c o r q k j t false a b (lor (b9 h) (b9 i)) h i l;simp only[ad,↓reduceIte,e6,g7] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g7] using z⟩)
  | (have g:=R7 e f d c o r q k j t true a b (lor (b9 h) (b9 i)) h i l;simp only[↓reduceIte,e6,g7] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g7] using z⟩)
lemma Be (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,t8 l o g i ls pz c f z m e=true->(w6 l o g d y ls pz z m e (b9 e)).any (fun s=>f s.ls s.pz s.ws)=true:=by
 have q:ble y d=true:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (t8 l o g i ls pz c f z r (a::e)) true _=true at h;rw[g0,ae] at h;simp only[w6,ap,ae];rcases h with j | h2
  . left;unfold H4;simp only[Ce,Lg,g7] at j;obtain ⟨_,j⟩:=f5 j;obtain ⟨hp,j⟩:=f5 j;obtain ⟨hg,j⟩:=f5 j;obtain ⟨hf,j⟩:=f5 j;rw[g0,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,n5,List.any_cons,any_nil,bl,q,aj,<- a2,g7,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f5 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f5 p;obtain ⟨t,p⟩:=f5 p;obtain ⟨a1,p⟩:=f5 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:b9 (a::e)=lor (b9 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma D2 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:e9) (o:ℕ):G3 h d c l k m a b g e i j f o=p5 h d c l false k m a false b false g e i j f o:=by
 unfold G3 p5;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i0]
lemma D3 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:e9) (p:ℕ):G6 g i d c m k o a b h e j l f p=p7 g i d c m false k o a false b false h e j l f p:=by
 unfold G6 p7;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i0]
lemma H0 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:e9) (p:ℕ):M9 j d c q k o a m b l h e g i f p=p5 j d c q false k o a m b l h e g i f p:=by
 unfold M9;cases m<;>cases l
 . exact D2 ..
 . simp[R6,p5,i0]
 . simp[R6,p5,i0]
 . rfl
lemma H3 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:e9) (q:ℕ):N2 g l d c r k p a o b m i e h j f q=p7 g l d c r false k p a o b m i e h j f q:=by
 unfold N2;cases o<;>cases m
 . exact D3 ..
 . simp[R9,p7,i0]
 . simp[R9,p7,i0]
 . rfl
lemma Aj {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:e9} {q:ℕ}:p5 l d c o m k p a false b false i e g j f q=true->p5 l d c o m k p a s b r i e g j f q=true:=by
 unfold p5;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i0]<;>tauto
lemma Al {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:e9} {r:ℕ}:p7 g m d c p o k q a false b false j e i l f r=true->p7 g m d c p o k q a t b s j e i l f r=true:=by
 unfold p7;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i0]<;>tauto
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
abbrev E2 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 y3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA false
   (y3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    y3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    y3 (xor zlo zhi) fun zs1 =>
    y3 (lor (lor (lor (e7 pre) (e7 mid)) (e7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA false (y3 (land zlo zs1) fun zs0=>y3 (xor zs1 zs0) fun za0=>AA (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z3 pre mid (e5 post) fun r=>k nw r) (j3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z3 pre mid (e5 post) fun r=>k nw r) isOr) (AA (n7 tt ws) (n8 cell tt ws) isOr)
     AA (AA (AA (y3 (sub (sub pz0 a.c) b.c) fun pzab=>AA false (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA false (next tt pzab c) (k5 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (AA false (y3 (sub pz0 b.c) fun pzb=>AA false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (AA false (y3 (sub pz0 a.c) fun pza=>AA false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (AA false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Iy (f a b:J) (d e c:W J):b3 false (AA (f::b::a::l7 d e c) (f::a::b::l7 d e c) d.isEmpty)=lor (b9 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::l7 d e c) (f::a::b::l7 d e c) d.isEmpty)
   (f::a::b::f4 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A3 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A3 d e c)))
 rw[H2 false g];exact eK f a b d e c
lemma B3 (f a:J) (d e c:W J):b3 false (f::a::l7 d e c)=lor (lor (lor (lor (b9 d) (b9 e)) (b9 c)) f.s0) a.s0:=by rw[H2 false (List.Perm.cons f (List.Perm.cons a (A3 d e c)))];exact eQ f a d e c
lemma Q5 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l5 g t c d f y p o j a b (e6 d a) (e6 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=true):i6 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=true/\(if e then n8 g (lor a.tt b.tt) j else n7 (land a.tt b.tt) j)=true:=by
 unfold l5 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:i6 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n7 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:i6 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n8 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma P9 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(i6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true/\E2 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=true)<->(l5 a2 c3 a0 true c sz ls pz ws a b a.s1 b.s1 (lor (e7 b0) (e7 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) c=true:=H5 (by omega);have t:ble sz c=true:=ble_eq.mpr (by omega);have r:ble (succ sz) c=true:=ble_eq.mpr (by omega);have z:beq sz c=false:=y7 (by omega);have y:beq (succ sz) c=false:=y7 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[E2,ad,↓reduceIte] at d h;rw[j0] at h;obtain ⟨q,h⟩:=f5 h;rw[j0,j0,j0,j0,g0,g0,g0,ae,ae,ae] at h;unfold l5;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,j6];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f5 h1;obtain ⟨j,h1⟩:=f5 h1;simp only[j6] at f;rw[j0,j0] at h1
      (first | unfold j1 at h1 | unfold j3 at h1);simp only[r8,j5] at h1
      simp only[j,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f5 m;simp only[j6] at f;rw[j0] at m;obtain ⟨p,m⟩:=f5 m;obtain ⟨j,m⟩:=f5 m;rw[j0,j0] at m;(first | unfold j1 at m | unfold j3 at m);simp only[r8,j5] at m;simp only[j,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f5 l;simp only[j6] at f;rw[j0] at l;obtain ⟨o,l⟩:=f5 l;obtain ⟨j,l⟩:=f5 l;rw[j0,j0] at l;(first | unfold j1 at l | unfold j3 at l);simp only[r8,j5] at l;simp only[j,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j0] at g;obtain ⟨i,g⟩:=f5 g;obtain ⟨j,g⟩:=f5 g;rw[j0,j0] at g
      (first | unfold j1 at g | unfold j3 at g);simp only[r8,j5] at g
      simp only[j,ah,ad,↓reduceIte,ap,n5,n6,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f5 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=Q5 (by simpa only[e6] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l5 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,j6,ap,n5,n6,ae] at h;refine ⟨d,?_⟩;simp only[E2,ad,↓reduceIte];rw[j0];apply g2 q;rw[j0,j0,j0,j0,g0,g0,g0,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- j6] at f;apply g2 f;apply g2 j;rw[j0,j0];(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- j6] at f;apply g2 f;rw[j0];apply g2 p;apply g2 j;rw[j0,j0];(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- j6] at f;apply g2 f;rw[j0];apply g2 o;apply g2 j;rw[j0,j0];(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j0];apply g2 i;apply g2 j;rw[j0,j0];(first | unfold j1 | unfold j3);simp only[r8,j5]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g2 b2 hn)
lemma jE (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):I1 p j c (shiftRight c 5) (b9 m) (d8 m) ls pz a1 i m (f3 (fun _=>false) (f2 m))=true->(k4 p j c true d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=true\/t8 p j c (b9 m) ls pz true a1 m m []=true:=by
 have e4:ble (sub sz 1) d=true:=H5 (by omega);have e3:ble sz d=true:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=true:=ble_eq.mpr (by omega);have k1:beq sz d=false:=y7 (by omega);have k0:beq (succ sz) d=true:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=false:=y7 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f2 m=f.reverse++a::(g.reverse++b::e) ->
   i6 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if l then p7 p j c (shiftRight c 5) pz (beq (b9 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (lor a.tt b.tt)
    else p5 j c (shiftRight c 5) pz (beq (b9 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (land a.tt b.tt))=true ->
   (l5 p j c true d sz ls pz m a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=true:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,F8 j (f0 c l a b).s0 (f0 c l a b).s1 (f0 c l a b).a0 kw f g (f3 o e)=k5 j (f0 c l a b::kw::l7 f g e):=fun kw=>by
   rw[Ix,o3,<- Q1]
  have d1:b3 false (AA (f0 c l a b::b::a::l7 f g e) (f0 c l a b::a::b::l7 f g e) f.isEmpty)=lor (b9 (f2 m)) (f0 c l a b).s0:=by
   rw[Iy,<- a2]
  cases l<;>(
   simp only[p5,p7,ad,↓reduceIte] at c3 h;simp only[f0,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f5 h;rw[g0,g0,g0,ae,ae,ae] at h;unfold l5;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,j6];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f5 h1;(first | unfold M1 at h1 | unfold M4 at h1);obtain ⟨hf,h1⟩:=f5 h1;simp only[j6] at q
     (first | unfold j1 at h1 | unfold j3 at h1);simp only[y6,o3] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f5 v;obtain ⟨q,v⟩:=f5 v;simp only[j6] at q;(first | unfold E1 at v | unfold E3 at v);obtain ⟨l1,v⟩:=f5 v;obtain ⟨b0,v⟩:=f5 v;simp only[j6] at b0;obtain ⟨c1,v⟩:=f5 v;obtain ⟨hf,v⟩:=f5 v
     (first | unfold j1 at v | unfold j3 at v);simp only[y6,o3] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f5 t;obtain ⟨q,t⟩:=f5 t;simp only[j6] at q;(first | unfold E1 at t | unfold E3 at t);obtain ⟨l0,t⟩:=f5 t;obtain ⟨b0,t⟩:=f5 t;simp only[j6] at b0;obtain ⟨c1,t⟩:=f5 t;obtain ⟨hf,t⟩:=f5 t
     (first | unfold j1 at t | unfold j3 at t);simp only[y6,o3] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f5 h4;have e1:b9 (f2 m)=j:=by rw[D5];exact beq_eq.mp k3
     (first | unfold Bg at h4 | unfold Bk at h4);obtain ⟨d2,h4⟩:=f5 h4;obtain ⟨k2,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j1 at h4 | unfold j3 at h4);simp only[y6,o3] at h4;simp only[hf,ah,ad,↓reduceIte,ap,n5,n6,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:t9),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=true->p5 j c (shiftRight c 5) pz (beq (b9 m) j) i m a (ck a) b (ck b) a0 y f g e tt=true) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=true->p7 p j c (shiftRight c 5) pz (beq (b9 m) j) i m a (ck a) b (ck b) a0 y f g e tt=true) ->
   x6 ls fA fO (f3 o (f2 m))=true->(k4 p j c true d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=true:=fun o fA fO o1 o0 c2=>by
  rw[R5] at c2
  exact G0 p j c true d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e6,j6] using b1 o false a b f g e a2 hp (by simpa only[j5,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e6,j6] using b1 o true a b f g e a2 hp (by simpa only[j5,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold I1;cases r:beq (b9 m) j
 . rw[Kc,o3,Kk];cases (f2 m).filter (fun w=>!k8 (xor j (d8 m)) w) with
   | nil =>
    rw[g0,ae];rintro (q | hu)
    . left;unfold Ca at q;rw[T3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,H0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,H3];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g0,ae];rintro (q | hu)
     . left;unfold Cb at q
       exact b2 (fun _=>false) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[H0] at h;exact h) | (rw[D2] at h;exact Aj h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[H3] at h;exact h) | (rw[D3] at h;exact Al h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Cc at q
      exact b2 (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[H0] at h;exact h) | (rw[D2] at h;exact Aj h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[H3] at h;exact h) | (rw[D3] at h;exact Al h)) q
     | cons _ _=>intro q;left;unfold Ba at q;exact b2 (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[D2] at h;exact Aj h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[D3] at h;exact Al h) q
 . rw[g0,ae];rintro (q | hu)
   . left;rw[T3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma jD (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):N5 o i d (shiftRight d 5) (b9 ws) ls pz k ws (f3 (fun _=>false) (f2 ws))=true->(k4 o i d true c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have z:ble (sub c 1) c=true:=H5 (le_refl _);have y:ble c c=true:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=false:=A8 (by omega);have a1:beq c c=true:=beq_eq.mpr rfl;have a0:beq (succ c) c=false:=y7 (by omega);unfold N5;cases beq (b9 ws) i
 . intro a2;rw[R5] at a2;refine G0 o i d true c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Ax,Bb] at h;simp only[j5] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨b0,h⟩:=f5 h;obtain ⟨j,h⟩:=f5 h;obtain ⟨l,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[j6] at hb j;rw[g0] at j;(first | unfold j1 at h | unfold j3 at h);simp only[y6,o3] at h;unfold l5;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,n5,n6,ae,bl,e6];first
    | (have r:=Q0 i (f0 d false a b) f g (f3 (fun _=>false) e);simp only[o3,<- B4,f0,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=Q0 i (f0 d true a b) f g (f3 (fun _=>false) e);simp only[o3,<- B4,f0,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[E4];unfold Bw;refine G0 o i d true c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f5 h;rw[g0,ae] at h;unfold l5;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e6];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f5 p;simp only[j6] at hb;obtain ⟨j,p⟩:=f5 p;simp only[j6] at j;obtain ⟨l,p⟩:=f5 p;obtain ⟨hf,p⟩:=f5 p
      (first | unfold j1 at p | unfold j3 at p);simp only[r8,j5] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n5,n6,ae,bl];first
      | (have r:=Q8 i (f0 d false a b) f g (e5 e);simp only[j5,<- B4,f0,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=Q8 i (f0 d true a b) f g (e5 e);simp only[j5,<- B4,f0,↓reduceIte] at r;rw[r] at l)
      rw[g0] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g0,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f5 h2;obtain ⟨b2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold j1 at h2 | unfold j3 at h2);simp only[r8,j5] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n5,n6,ae,bl];first
        | (have t:=(B3 (f0 d false a b) a f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(B3 (f0 d true a b) a f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f5 h3;obtain ⟨b1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold j1 at h3 | unfold j3 at h3);simp only[r8,j5] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n5,n6,ae,bl];first
        | (have t:=(B3 (f0 d false a b) b f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(B3 (f0 d true a b) b f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma jF (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):N6 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e5 (f2 j))=true->(k4 e g d true c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 unfold N6
 exact G0 e g d true c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e6,j6] using (P9 e g d c o q p k j r false a b l m f).mp ⟨i,by simpa only[E2,j0,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e6,j6] using (P9 e g d c o q p k j r true a b l m f).mp ⟨i,by simpa only[E2,j0,↓reduceIte] using h⟩)
lemma iR (e i r g d f:ℕ) (p:aa×g4):k9 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=true->(w4 i p.2.ws||(q0 e g d (succ (succ f)) p).any (fun q=>k9 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases z:p.1
 . unfold k9 q0;simp only[z,ad,↓reduceIte,ai,al,R4];unfold T6;simp only[g0,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;cases s:beq (h5 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[E4,g7] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h5 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h5 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact fX e g d (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[U0,g7] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Ju e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold k9 q0;simp only[z,↓reduceIte,ah,an,R4];unfold U1;simp only[g0,U0,E4,Kj,Jr,g7,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;have a0:h5 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h5 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h5 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h5 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h5 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h5 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h5 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h5 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact jF e g d (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Be e g d (b3 false p.2.ws) (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h5 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases jE e g d (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g7] using c) with hb | y
           . exact inl hb
           . exact inr (Be e g d (b3 false p.2.ws) (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g7] using y))
       . rw[m] at c;rw[ae] at c;have a2:h5 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact jD e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g7] using hb)
         . right
           have c1:false=ble (succ (h5 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h5 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Be e g d (b3 false p.2.ws) (succ (succ (succ f))) (h5 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Ju e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma K8 (e c f g d m:ℕ) (o:W (aa×g4)) (j:o.all (fun p=>!w4 c p.2.ws)=true) (i:(o.flatMap (q0 e g d (succ (succ m)))).all (fun q=>!k9 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=true):o.all (fun p=>!k9 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bo] at j i ⊢;intro p s;have y:w4 c p.2.ws=false:=by simpa using j p s
 rw[ce];cases h:k9 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=iR e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (q0 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma Jj (f c e g d l:ℕ) (j:W g4) (i:j.all (fun s=>!w4 c s.ws)=true) (h:(j.flatMap (fun s=>q0 f g d (succ (succ l)) (true,s))).all (fun q=>!k9 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=true):j.all (fun s=>!k9 f c e g d (succ (succ (succ l))) true s.ls s.pz s.ws)=true:=by
 have m:=K8 f c e g d l (j.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def f9 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def z5 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f9 l)) d) d&&beq (b3 (!beq l.length (k+1)) l) f&&(if beq l.length k then k5 f l else true)
end FastEval
section Soundness
def M7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c9 x l<=1/\(c9 x l=1->P l)
structure e8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t6 pairs w.tt
 hhi:w.hi=t5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:M7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:M7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o4 lanes.length^^^w.c
lemma o9 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e8 M d c w):M7 w.c c.length (fun l=>g8 (c.getD l (0,0)).1 w.tt=true):=by
 refine ⟨e.hc ▸ u5 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,v6];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Bx p n;refine ⟨m,fun g=>(z9 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n3 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else false:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n4 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else false:=by
 rw[e.hs1,e.hlo,e.hhi,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma w8 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else false:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma gQ {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma kC {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o4 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[B6,e.sub,f.sub]
 . rw[e.hlo,f.hlo,jY]
 . rw[e.hhi,f.hhi,jN]
 . refine ⟨u5 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[v6];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Bx u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[B6];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v3 e.hb.1,fun l g=>?_⟩;rw[w9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=T8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[B6,uP (j i).1,vP (j i).2,cg]
lemma kR {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o4 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[E0,e.sub,f.sub]
 . rw[e.hlo,f.hlo,kP]
 . rw[e.hhi,f.hhi,kE]
 . refine ⟨v3 e.ha.1,fun l g=>?_⟩;rw[w9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=T8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E0,uP (j i).1,vP (j i).2];rfl
 . refine ⟨u5 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[v6];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Bx u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E0];rcases j i with h | h
   . rw[uP h,bh,L6 (by rw[bi,cg])]
   . rw[vP h,L6 (by rw[bi,cg])]
lemma kD {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=true/\M.testBit o.2=true) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e8 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e8 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,jZ (fun o h=>(j o h).1)]
 . rw[e.hhi,jO (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,u7,u6];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[L7 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[L7 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma iD {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e8 M j c a) (q:e8 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=c9 r l) (a0:∀ l < c.length,c9 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e8 M j c w->∀ l < c.length,¬(c9 w.a l=1/\c9 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Am c.length r (a.c&&&b.c) o (v3 (o9 i).1) (fun l e=>by
  rw[w9];have h0:=a0 l e;have h1:=((o9 i).2 l e).1;have h2:=((o9 q).2 l e).1;have h3:=(T8 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,c9 d l<=1/\c9 d l+c9 (a.c&&&b.c) l=c9 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=m9 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=m9 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact eY c.length _ _ t.1 s.1 (fun l e=>by
   change c9 (r - d) l=c9 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   c9 a.nc l=1^^^(c9 a.a l|||c9 a.b l)/\c9 b.nc l=1^^^(c9 b.a l|||c9 b.b l) /\
   c9 a.c l=c9 a.a l|||c9 a.b l/\c9 b.c l=c9 b.a l|||c9 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Bl,Ak _ _ e,v6],
   by rw[q.hnc,q.hc,Bl,Ak _ _ e,v6],
   by rw[i.hc,v6],by rw[q.hc,v6]⟩
 cases m<;>simp only[↓reduceIte,ad,h9,h7]
 . exact b0 _ _ (u5 (v3 i.ha.1) (v3 q.ha.1))
    (u5 (u5 i.ha.1 q.ha.1) (v3 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v6,w9,e1,e2,e3,e4] using gS (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (u5 (v3 i.hb.1) (v3 q.hb.1))
    (u5 (v3 i.ha.1) (u5 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v6,w9,e1,e2,e3,e4] using hM (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma eF {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e8 M d c a) (g:e8 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   c9 (a.c&&&b.c) l<=c9 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,w9,v6]
 . exact eX o m j i
 . exact fL o m j i
lemma jK (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma kB (M p q:ℕ) (e:M.testBit p=true) (d:M.testBit q=true) (a z:ℕ) (c:z ∈ g5 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g5,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma H6 (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=true/\z.testBit q=false):(a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma iX (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=false/\z.testBit q=true):(a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma L1 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e8 M c g w) (h:i3 (f6 M) (g5 M) e nu s (m.map J.tt).toFinset):b3 true m=2^c.length - 1:=by
 apply au;intro r;rw[m7,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=dV (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (jK M c[r].1 c[r].2) (kB M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=true;rw[n4 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=true at i;rw[n4 (j w p)] at i;simp[l] at i
lemma Ar {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e8 M c f w) (h:i3 (f6 M) (g5 M) e 0 v (m.map J.tt).toFinset):b3 false m=2^c.length - 1:=by
 apply au;intro r;rw[m7,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=true/\e.testBit c[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=dW (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false)
    q (H6 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=true;rw[n3 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=true at g;rw[n3 (i w p)] at g;simp[j] at g
lemma G2 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=true/\d.testBit q.1=true/\M.testBit q.2=true/\d.testBit q.2=false) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e8 M c f w) (h:i3 (f6 M) (g5 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):b3 false i=2^c.length - 1:=by
 have e:=p6 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[m7,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=true/\d.testBit c[r].2=false:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Ap (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false)
    y (H6 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=true;rw[n3 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=true at g;rw[n3 (l w s)] at g;simp[m] at g
lemma It {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=true/\f.testBit pq.1=true/\M.testBit pq.2=true/\f.testBit pq.2=false):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),i3 (f6 M) (g5 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=true/\w.testBit c[r].2=false)\/(∃ w ∈ S,w.testBit c[r].1=false/\w.testBit c[r].2=true):=by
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
      refine ⟨s,∅,cy _,BT _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ap (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (H6 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (H6 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (H6 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (iX M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p6 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ap (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (H6 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Jl {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e8 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=true/\u.testBit c[r].2=false)\/(∃ u ∈ S,u.testBit c[r].1=false/\u.testBit c[r].2=true)):k5 (2^c.length - 1) ws=true:=by
 rw[D9,ag];set c2:=2^c.length - 1;set d:=c2^^^d8 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=true:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=false:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[h9,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(d8 ws).testBit r=false:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(d8 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n3 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=true:=by rw[n4 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (F9 ws r (s h) w j a2 o m (by rw[n4 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=F9 ws r (s h) w j a2 o m (by rw[n4 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[w8 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=true:=by rw[n4 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=F9 ws r (s h) w j a2 o m (by rw[n4 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (F9 ws r (s h) w j a2 o m (by rw[n4 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold k8;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l false w j h1) (l true w j h2))
 . rw[beq_eq];apply au;intro r;rw[fU,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=true:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l true w j b0));unfold y9;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=true
       . simp only[a1,↓reduceIte];rw[n4 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n3 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=true:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l false w j b0));unfold y9;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=true
       . simp only[a0,↓reduceIte];rw[n4 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[w8 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(y9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold y9 at t;split_ifs at t
       . rw[n4 (f w j)] at t;simp[h] at t
       . rw[w8 (f w j)] at t;simp[h] at t
       . rw[n3 (f w j)] at t;simp[h] at t
lemma An {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=true/\c.testBit v.1=true/\M.testBit v.2=true/\c.testBit v.2=false) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e8 M e l w) (h:i3 (f6 M) (g5 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):k5 (2^e.length - 1) i=true:=by
 have f:=p6 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=G2 hp m j h (Nat.le_refl _) (by omega);refine Jl i j (i.map J.tt).toFinset ∅ (cy _) (BT _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m7,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=true at d;rw[n3 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    It hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact Jl i j R S hR hS o t
lemma Iw {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=true/\d.testBit r.1=true/\M.testBit r.2=true/\d.testBit r.2=false) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e8 M c l w) (h:i3 (f6 M) (g5 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=true/\u.testBit c[i].2=false)\/(∃ u ∈ S,u.testBit c[i].1=false/\u.testBit c[i].2=true):=by
 have f:=p6 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=G2 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BT _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m7,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=true at e;rw[n3 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact It y q nu _ h (by rw[bv m,bx,z];omega)
lemma fV {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=true/\e.testBit pq.1=true/\M.testBit pq.2=true/\e.testBit pq.2=false) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e8 M c l w) (h:i3 (f6 M) (g5 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (b3 true r) j.s0) (2^c.length - 1)||beq (lor (b3 true r) j.a0) (2^c.length - 1))=true:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Iw hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e8 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=true->j.tt ∉ S)->(y=false->j.tt ∉ R)->lor (b3 true r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[h7,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n3 d];simp[q,p,o]
      . left;rw[m7,bt];exact ⟨w,m,by change w.s1.testBit i=true;rw[n4 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[w8 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m7,bt];exact ⟨w,m,by change w.s1.testBit i=true;rw[n4 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(b3 true r).testBit i=false:=by rw[m7,BH];intro w t;change ¬ w.s1.testBit i=true;rw[n4 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[w8 d];simp[q]
    . rw[n3 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g true (fun _=>ct.mp v a0) (by simp))
 . exact inr (g false (by simp) (fun _=>a0))
lemma fW {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=true/\g.testBit pq.1=true/\M.testBit pq.2=true/\g.testBit pq.2=false) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e8 M e t w) (h:i3 (f6 M) (g5 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):z6 (2^e.length - 1) (b3 true r) q.s0 q.a0 s.s0 s.a0=true:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Iw hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e8 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=true->q.tt ∉ S)->(b1=false->q.tt ∉ R)->(b2=true->s.tt ∉ S)->(b2=false->s.tt ∉ R) ->
   lor (lor (b3 true r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[h7,h7,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n3 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n3 d];simp[p,o,m]
        . left;left;rw[m7,bt];exact ⟨w,v,by change w.s1.testBit i=true;rw[n4 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[w8 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[w8 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m7,bt];exact ⟨w,v,by change w.s1.testBit i=true;rw[n4 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(b3 true r).testBit i=false:=by rw[m7,BH];intro w hw;change ¬ w.s1.testBit i=true;rw[n4 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[w8 c,w8 d];simp[p]
    . rw[w8 c,n3 d];simp[p]
    . rw[n3 c,w8 d];simp[p]
    . rw[n3 c,n3 d];simp[p]
 unfold z6;simp only[g0,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f true true (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f true false (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f false true (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f false false (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma As {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:i3 (f6 M) (g5 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w5 nb c (M^^^c) m=true:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=Q7 i h;simp[w5,ha]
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
     . rcases r.1 with s | s<;>simp[w5,g0,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w5,g0,ae,beq_eq,h9];left;rw[l,j,bj,<- s]
       . simp only[w5,g0,ae,beq_eq,h7];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=Q7 i hs';simp only[g5,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm
     simp[w5,g0,hx,b2]
lemma Js {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:i3 (f6 M) (g5 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):B0 nb M e (M^^^e) ws=true:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f6] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=As u3 h h1;cases ws with
   | nil=>simp[w5] at l1
   | cons a t=>cases t with
    | nil=>simpa[B0,w5] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w5,B0,g0,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w5] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p6 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g6,a1.toNat+o.toNat<=nb.toNat /\
      t0 (f6 M) (g5 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t0 (f6 M) (g5 M) o s1 z2 g6/\g6={e}:=by
     rcases h with ⟨s1,⟨d1,⟨g6,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨g6,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨false,false,s1,g6,by simp,d1,d2,b1⟩
     . exact ⟨false,true,s1,g6,by simp;omega,d1,d2,b1⟩
     . exact ⟨true,false,s1,g6,by simp;omega,d1,d2,b1⟩
     . exact ⟨true,true,s1,g6,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,g6,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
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
       simp only[B0,g0,ae,beq_eq,h9,h7];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[B0,g0,ae,beq_eq,h9,h7,w7];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[B0,g0,ae,beq_eq,h9,h7,w7];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B0,g0,ae,beq_eq,h9,h7];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def h8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c9 w.c l).sum
lemma eN {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e8 M d c w) {l:ℕ} (y:l < c.length):h8 h l<=((h.map J.tt).toFinset.filter (fun t=>g8 (c.getD l (0,0)).1 t=true)).card:=by
 induction h with
 | nil=>simp[h8]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e8 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(o9 f).2 l y;simp only[h8,bu,cu,BW,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>g8 (c.getD l (0,0)).1 t=true) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:g8 (c.getD l (0,0)).1 w.tt=true
  . simp only[p,↓reduceIte,bq m];unfold h8 at i;omega
  . have q:c9 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p4 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n0 (f6 e) (g5 e) u un (f e) av /\
   (∀ w ∈ ws,i9 e av (w.tt&&&e)) /\
   c9 pz l+lb_l+h8 ws l=32+u+k
lemma fC {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p4 c d k e o m) (hle:f<=e):p4 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma G4 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e8 M j c w) (i:p4 avM_fn c k nu pz v) (b0:i3 (f6 M) (g5 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g3 c.length=g3 c.length:=by
 rw[v4 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,i9 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Iv e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Jx r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (S8 f (by omega) a2)
 have hfc:=eN b2 a1 hl;omega
lemma eI {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g4),(c ∈ t1 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b3 d p)) (f4 m (p.reverse++j) f) f false\/c ∈ t1 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b3 d p)) (f4 m (p.reverse++j) f) f true)->c ∈ B9 l o i d g s v t r a (e6 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,B9,bk,BN,x7,h7,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,B9,bk];right;apply z (y::j) (lor e (e6 d y)) f c;simpa[ba,aN,o5,h7,bg] using q
lemma eJ {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g4),(c ∈ t1 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b3 d o)) (b3 d l)) (f4 (o.reverse++i) l.reverse f) f false\/c ∈ t1 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b3 d o)) (b3 d l)) (f4 (o.reverse++i) l.reverse f) f true)->c ∈ k4 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,k4,bk,BN,x7,h7,co] at p ⊢;left;exact eI l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,k4,bk];right;apply v (y::i) (lor e (e6 d y)) l f c;simpa[ba,aN,o5,h7,bg] using p
lemma gB {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g4),c ∈ H4 i j g f p r q o a (lor d (b3 false l)) ((l.reverse++h).reverse++e) e->c ∈ w6 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,w6,bk,BN,x7,h7,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,w6,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,o5,e6,h7,bg] using m
lemma Kl {d c:W J} (e:d.Perm c) (l:ℕ):h8 d l=h8 c l :=
 (e.map _).sum_eq
lemma dU {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e8 M k1 c a) (m:e8 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f6 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p4 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=c9 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,false=>b1 | true,false=>b1 - a.c | false,true=>b1 - b.c | true,true=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r
  p4 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,c9 b1 l<=62/\c9 b1 l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l):=by
 have f:=o9 i;have g:=o9 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact u5 (u5 i.ha.1 m.ha.1) (v3 i.hb.1)
  . exact u5 (v3 i.ha.1) (u5 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,c9 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,w9,v6]
  . exact gJ (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact gR (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,c9 (a.c&&&b.c) l<=1:=fun l e=>by rw[w9];exact (T8 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Am c.length pz (a.c&&&b.c) e2.1 (v3 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=m9 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=eF i m t
 have d:∀ l < c.length,c9 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c9 ((pz+(a.c&&&b.c)) - nw.c) l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c9 (a.c&&&b.c) l<=c9 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n0 (f6 za) (g5 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),i9 za q (w.tt&&&za))/\c9 ((pz+(a.c&&&b.c)) - nw.c) l+s1+h8 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:h8 ws l=c9 a.c l+c9 b.c l+h8 r l:=by rw[Kl y l];simp only[h8,bu,cu];omega
  have s0:h8 (nw::r) l=c9 nw.c l+h8 r l:=by simp only[h8,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},i9 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,i9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),i9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:c9 a.c l=0/\c9 b.c l=0
  . have z1:c9 (a.c&&&b.c) l=0:=by rw[w9,h0.1,h0.2];rfl
    rcases Jo av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Jk c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Jm c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Bi (j w hw)),by omega⟩
  . have o1:c9 a.c l=1\/c9 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:i9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>Q9 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>Q9 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(gI u2 t3).2 o1;rw[w9] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,c9 x.c l<=1)->(x=a\/x=b) ->
   p4 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g6:=m9 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g6.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g6.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:h8 (nw::x::r) l=c9 x.c l+h8 (nw::r) l:=by simp only[h8,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=m9 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=m9 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:h8 (nw::a::b::r) l=c9 a.c l+c9 b.c l+h8 (nw::r) l:=by simp only[h8,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma eA {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e8 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g5 M a.tt) (y:ws.Perm (a::r)) (q:p4 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=c9 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p4 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c9 a1 l<=62/\c9 a1 l=c9 pz l - c9 a.c l):=by
 have e:=o9 d3;have d:=m9 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n0 (f6 n) (g5 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),i9 n j (w.tt&&&n))/\c9 (pz - a.c) l+h4+h8 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:h8 ws l=c9 a.c l+h8 r l:=by rw[Kl y l];simp only[h8,bu,cu]
  have h3:h8 (nw::r) l=c9 a.c l+h8 r l:=by simp only[h8,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},i9 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,i9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),i9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:c9 a.c l=0
  . rcases Jp (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Jk v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Jn v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Bi (i w hw)),by omega⟩
  . have t:i9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,L7 (z _ c3)];rcases (z9 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=m9 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:h8 (nw::a::r) l=c9 a.c l+h8 (nw::r) l:=by simp only[h8,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Ao {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e8 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(w6 M (2^c.length - 1) g e sz ls pz o p f (b9 f)).any (fun s=>l s.ls s.pz s.ws)=true->t8 M (2^c.length - 1) g (b9 o) ls pz d l o p f=true:=by
 have b2:ble sz e=true:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[w6,ap,ae] at h;change AA (motive:=fun _=>aa) (t8 M (2^c.length - 1) g (b9 o) ls pz d l o m (a::f)) true _=true;rw[g0,ae];rcases h with v | h2
  . left;unfold H4 at v;dsimp only at v;cases t:E6 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w3 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,n5,List.any_cons,any_nil,bl,b2,aj,<- e1,g7,ae] at v;simp only[Ce,i0,M8,Lg,g7]
    have y:beq (lor (b3 false o) a.s1) (2^c.length - 1)=true:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (b3 false f) (b3 false m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (b3 false o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[h7,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=true:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- h7,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:b3 false o|||a.s1=((b3 false f|||b3 false m)|||a.a0)|||a.s0:=by
         rw[b0,A0,y4,o5,<- gQ q];apply au;intro j;simp only[ar,e6];cases (b3 false f).testBit j<;>cases (b3 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,m7,n4 q];have h0:o.any (fun w=>(e6 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[n3 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:b9 (a::f)=lor (b9 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma Q2 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=c9 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c9 δ l<=1) (o:c < 64^L) (p:∀ l < L,c9 c l<=1) (s:beq (land (sub pz δ) (g3 L)) (g3 L)=true) (r:beq (land (sub (sub pz δ) c) (g3 L)) (g3 L)=true):beq (land (sub pz c) (g3 L)) (g3 L)=true:=by
 have d:=m9 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=c9 (pz - δ) l :=
  (v4 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using s)
 have g:=m9 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=c9 (pz - δ - c) l :=
  (v4 L (pz - δ - c) g.1).mp (by simpa[h9,beq_eq] using r)
 have f:=m9 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((v4 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Jq {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,c9 g l<=1) (i:e < 64^L/\∀ l < L,c9 e l<=1) (j:f < 64^L/\∀ l < L,c9 f l<=1) (h:d < 64^L/\∀ l < L,c9 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,c9 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[h7,h9,v6,w9];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma T7 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e8 M d c w):w.nc < 64^c.length/\∀ l < c.length,c9 w.nc l<=1:=by
 have h:=o9 f;have i:o4 c.length < 64^c.length:=fR c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Bl,Ak c.length l g];have hcl:=(h.2 l g).1
 interval_cases c9 w.c l<;>decide
lemma Jg {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e8 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (b9 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):b9 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[h7,h9,w7,ar,aq,ax] at f;rw[<- f];cases c:(b9 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=false:=by
    by_contra h1;have m:a.s0.testBit r=true:=by cases t:a.s0.testBit r<;>simp_all
    have g:(b9 i).testBit r=true:=by
     rw[g7,m7,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=false:=by
    by_contra h1;have m:b.s0.testBit r=true:=by cases t:b.s0.testBit r<;>simp_all
    have g:(b9 i).testBit r=true:=by
     rw[g7,m7,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,h9,h7,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma gG {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   h9,h7,w7,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma gH {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   h9,h7,w7,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma S3 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f4 d e c):w ∈ g:=by rw[f];unfold f4 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Q6 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e8 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:b3 false (f0 guard isOr a b::k::f4 h i g)=2^c.length - 1):b9 q=2^c.length - 1:=by
 rw[g7];have ha:e8 M c e a:=j a (f ▸ by simp)
 have hb:e8 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,m7];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(b3 false (f0 guard isOr a b::k::f4 h i g)).testBit r=true:=by
    rw[o,aw];simp[p]
   rw[m7,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases gG ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,S3 f s,d⟩
 . simp only[p,decide_false,BH];intro w y;change ¬ w.s0.testBit r=true;rw[n3 (j w y)];simp[p]
lemma dP (m:W J) (r:ℕ):(d8 m).testBit r=true<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction m with
 | nil=>simp only[d8,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[d8,ar,aq,ae,ag,Bj,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BF o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Io {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e8 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f4 j l c) (y:k8 ((2^d.length - 1)^^^d8 ws) w=false):k5 (2^d.length - 1) (f0 o q a b::g::f4 j l c)=false:=by
 set p:=2^d.length - 1;have ha:e8 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e8 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=S3 a1 v;have t:e8 M d s w:=e2 w c3
 have i:(a::b::f4 j l c).map J.tt |>.Nodup:=by
  have hp:AV (a::b::f4 j l c) ws:=by
   rw[a1];unfold f4;have h1:AV (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BO
   have h2:AV (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- aN];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(bb.mp i).1 (h0 ▸ ay.mpr ⟨w,cc _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(bb.mp (bb.mp i).2).1 (h0 ▸ ay.mpr ⟨w,v,rfl⟩);have b0:(f4 j l c).map J.tt |>.Nodup:=(bb.mp (bb.mp i).2).2;set f:=f0 o q a b::g::f4 j l c
 have b2:∀ r,w.s1.testBit r=true->(d8 ws).testBit r=false->(d8 f).testBit r=false:=by
  intro r b1 e3;by_contra htrue;have ht:(d8 f).testBit r=true:=by cases h:(d8 f).testBit r<;>simp_all
  rw[dP] at ht;have z:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu l0=>F9 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f0 o q a b).s1.testBit r=false:=by
   cases h:(f0 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases gH ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=false:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f0 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (S3 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (S3 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:k8 (p^^^d8 f) w=false:=by
  unfold k8 at y ⊢;simp only[BP] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=true->w.s1.testBit r=true) ->
    beq (land (p^^^d8 ws) e) 0=false->beq (land (p^^^d8 f) e) 0=false:=by
   intro e o1 h4;have m1:land (p^^^d8 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^d8 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d8 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,h9,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n4 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=true:=by simp[p,p0]
     have h0':((p^^^d8 f)&&&e).testBit r=false:=by rw[<- h9,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(d8 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[D9]
 have d3:f.all (k8 (p^^^d8 f))=false:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma G5 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f4 d e c:=by
 rw[f] at j;unfold f4;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Iz {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma fB {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f4 p s m,P w=true:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,G5 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,G5 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BX] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=true:=by rw[<- Iz f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=true:=by rw[<- Iz f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BM,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma eZ {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f4 p q l,P w=true:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,G5 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,G5 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,G5 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Kx {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=false:=by
 rw[e.hs1,e.hlo,e.hhi,ax,u7,u6];have f:¬ r < c.length:=by omega
 simp[f]
lemma dH {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e8 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:k8 ((2^c.length - 1)^^^d8 d) u1=false) (d2:k8 ((2^c.length - 1)^^^d8 d) u2=false):∀ p q,(∀ a ∈ p,a ∈ d)->t8 d1 (2^c.length - 1) a2 (b9 d) ls pz f v d p q=false:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,k8 (e^^^d8 d) u=false ->
   ∃ r,e.testBit r=true/\(b9 d).testBit r=false/\∀ a ∈ d,a≠u->a.s1.testBit r=false:=by
  intro u hu hv;unfold k8 at hv;simp only[BP] at hv
  have h4:∃ r,(land (e^^^d8 d) u.a0).testBit r=true:=by
   by_contra k;push Not at k
   have hz:land (e^^^d8 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^d8 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[h9,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=true/\u.s0.testBit r=false:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=true->u.s1.testBit r=true:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=true:=by
   have h3:r < c.length:=by by_contra n;rw[Kx j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=true;rw[aw];exact decide_eq_true h3
  have z:(d8 d).testBit r=false:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(d8 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=false:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (F9 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g7,m7];cases h:d.any (fun w=>(e6 false w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e6,g.2])
    . have b1:=b2 a ha;rw[e6,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (b9 d) a.s1) e=false:=fun a ha=>y7 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[h7,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[h7,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (t8 _ _ _ _ _ _ _ _ _ b0 (a::q)) true
   (AA false _ (beq (lor (b9 d) a.s1) e))=false
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma gO {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e8 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=c9 pz l) (z2:succ sz=i):((k4 M (2^a2.length - 1) (g3 o.length) true i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=true\/t8 M (2^a2.length - 1) (g3 o.length) (b9 p) ls pz true d1 p p []=true)->I1 M (2^a2.length - 1) (g3 o.length) (shiftRight (g3 o.length) 5) (b9 p) (d8 p) ls pz d1 q p (f3 (fun _=>false) (f2 p))=true:=by
 let d:=g3 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f2 p).map J.tt).Nodup:=((G9 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f2 p,e8 M a2 o w:=fun w hw=>x1 w ((G9 p).subset hw);have t2:ble (sub sz 1) i=true:=H5 (by omega);have g6:ble sz i=true:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=true:=ble_eq.mpr (by omega);have v2:beq sz i=false:=y7 (by omega);have v1:beq (succ sz) i=true:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=false:=y7 (by omega)
 have v:∀ {j a b f g e w},f2 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f4 f g e->k8 (m^^^d8 (f2 p)) w=false ->
   ¬ (k5 m (f0 d j a b::a::f4 f g e)=true\/k5 m (f0 d j a b::b::f4 f g e)=true):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Io hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Io hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f2 p=f.reverse++a::(g.reverse++b::e) ->
   ((k5 m (f0 d j a b::a::f4 f g e)=true \/
    k5 m (f0 d j a b::b::f4 f g e)=true)->c a b=true) ->
   (l5 M m d true i sz ls pz p a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=true ->
   i6 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if j then p7 M m d (shiftRight d 5) pz (beq (b9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (lor a.tt b.tt)
    else p5 m d (shiftRight d 5) pz (beq (b9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (land a.tt b.tt))=true:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f2 p:=r ▸ by simp
  have h0:b ∈ f2 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,c9 a.c l<=1:=⟨(o9 a0).1,fun l hl=>((o9 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,c9 b.c l<=1:=⟨(o9 z).1,fun l hl=>((o9 z).2 l hl).1⟩;have hδ_and:=Jq ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (T7 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (T7 a0);have hδ_or:=Jq ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (T7 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (T7 a0)
  have s0:∀ kw:J,F8 m (f0 d j a b).s0 (f0 d j a b).s1 (f0 d j a b).a0 kw f g (f3 b0 e)=k5 m (f0 d j a b::kw::l7 f g e):=fun kw=>by
   rw[Ix,o3,<- Q1]
  have r0:b3 false (AA (f0 d j a b::b::a::l7 f g e) (f0 d j a b::a::b::l7 f g e) f.isEmpty)=lor (b9 (f2 p)) (f0 d j a b).s0:=by
   rw[Iy,<- r]
  obtain ⟨m1,e3,hf⟩:=Q5 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f0,ad,↓reduceIte] at s0 r0;unfold l5 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g6,s1,v2,v1,t3,ah,ai,aj,al,an,ao,j6,ap,n5,n6,ae] at h;refine ⟨m1,?_⟩;simp only[p5,p7,ad,↓reduceIte];apply g2 e3;rw[g0,g0,g0,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- j6] at hb;apply g2 hb;(first | unfold M1 | unfold M4);apply g2 hf;(first | unfold j1 | unfold j3);simp only[y6,o3];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=true:=e2 (inl (by rw[<- Q1];simpa[f0] using e4));have n:ck a=true:=by first | exact Q2 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact Q2 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g2 (by simp[w0,n]);simp only[<- j6] at hb;apply g2 hb;(first | unfold E1 | unfold E3);apply g2 m0;simp only[<- j6] at l0;apply g2 l0;rw[<- s0 a] at e4;apply g2 e4;apply g2 hf;(first | unfold j1 | unfold j3);simp only[y6,o3];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=true:=e2 (inr (by rw[<- Q1];simpa[f0] using e4));have k:ck b=true:=by first | exact Q2 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact Q2 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g2 (by simp[w0,k]);simp only[<- j6] at hb;apply g2 hb;(first | unfold E1 | unfold E3);apply g2 l2;simp only[<- j6] at l0;apply g2 l0;rw[<- s0 b] at e4;apply g2 e4;apply g2 hf;(first | unfold j1 | unfold j3);simp only[y6,o3];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Jg false hwf' k0 h0 (beq_eq.mp k1);rw[D5] at y;apply g2 (beq_eq.mpr y);unfold Bg;apply g2 l3;rw[D5,y] at k1;apply g2 k1)
     | (have y:=Jg true hwf' k0 h0 (beq_eq.mp k1);rw[D5] at y;apply g2 (beq_eq.mpr y);unfold Bk;apply g2 l3;rw[D5,y] at k1;apply g2 k1)
     apply g2 hf;(first | unfold j1 | unfold j3);simp only[y6,o3];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:t9),
   (∀ j a b f g e,f2 p=f.reverse++a::(g.reverse++b::e) ->
    (k5 m (f0 d j a b::a::f4 f g e)=true\/k5 m (f0 d j a b::b::f4 f g e)=true)->c a b=true) ->
   (∀ a b k2 e1 f g e tt,p5 m d (shiftRight d 5) pz (beq (b9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=true->fA a (b0 a) b (b0 b) k2 e1 f g e tt=true) ->
   (∀ a b k2 e1 f g e tt,p7 M m d (shiftRight d 5) pz (beq (b9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=true->fO a (b0 a) b (b0 b) k2 e1 f g e tt=true) ->
   (k4 M m d true i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=true->x6 ls fA fO (f3 b0 (f2 p))=true:=fun b0 c fA fO e2 x u t=>by
  rw[R5]
  exact F7 M m d true i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 false c a b f g e r (e2 false a b f g e r) (by simpa only[e6,j6] using h);exact ⟨hp,by simpa only[j5] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 true c a b f g e r (e2 true a b f g e r) (by simpa only[e6,j6] using h);exact ⟨hp,by simpa only[j5] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change I1 M m d (shiftRight d 5) (b9 p) (d8 p) ls pz d1 q p (f3 (fun _=>false) (f2 p))=true;unfold I1;cases c2:beq (b9 p) m
 . rw[Kc,o3,Kk,show xor m (d8 p)=m^^^d8 (f2 p) from by rw[Bh];rfl]
   cases hf:(f2 p).filter (fun w=>!k8 (m^^^d8 (f2 p)) w) with
   | nil =>
    rw[g0,ae];rcases d3 with t | hu
    . left;unfold Ca;rw[T3];exact a1 ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,H0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,H3];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g0,ae];rcases d3 with t | hu
     . left;unfold Cb
       exact a1 (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (G5 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,H0,D2];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,H3,D3];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:t8 M m d (b9 p) ls pz true d1 p p []=false:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact dH x1 ((G9 p).subset z0.1) ((G9 p).subset y2.1) o0
       (by rw[<- Bh];simpa using z0.2) (by rw[<- Bh];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(k4 M m d true i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=true :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Cc
      exact a1 (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=fB hnd' r (fun w=>!k8 (m^^^d8 (f2 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,H0,D2];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,H3,D3];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Ba
      exact a1 (fun _=>false) (fun _ _=>false) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=eZ hnd' r (fun w=>!k8 (m^^^d8 (f2 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,D2];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,D3];exact id) t
 . rw[g0,ae];rcases d3 with t | hu
   . left;rw[T3];exact a1 ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma gN {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e8 M i t w):(k4 M (2^i.length - 1) guard true c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=true->N5 M (2^i.length - 1) guard (shiftRight guard 5) (b9 r) ls pz k r (f3 (fun _=>false) (f2 r))=true:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f2 r,e8 M i t w:=fun w hw=>d3 w ((G9 r).subset hw);have a2:ble (sub c 1) c=true:=H5 (le_refl _);have a1:ble c c=true:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=false:=A8 (by omega)
 have b1:beq c c=true:=beq_eq.mpr rfl;have b0:beq (succ c) c=false:=y7 (by omega);intro v;unfold N5;cases c1:beq (b9 r) l
 . rw[R5];refine F7 M l guard true c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=Q5 h;simp only[ad,↓reduceIte] at j p hf;unfold l5 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n5,n6,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Ax | unfold Bb);simp only[j5];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- j6] at hb o;rw[<- g0] at o;apply g2 hb;apply g2 p;apply g2 o;first
      | (have z:=Q0 l (f0 guard false a b) e f (f3 (fun _=>false) d);simp only[o3,<- B4,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=Q0 l (f0 guard true a b) e f (f3 (fun _=>false) d);simp only[o3,<- B4,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g2 q;apply g2 hf;(first | unfold j1 | unfold j3);simp only[y6,o3];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:b9 (f2 r)=l:=by
       first
       | exact Q6 hwf' b2 (inl rfl) (isOr:=false) (guard:=guard) (by rw[<- H2 false (List.Perm.cons _ (List.Perm.cons a (A3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact Q6 hwf' b2 (inl rfl) (isOr:=true) (guard:=guard) (by rw[<- H2 false (List.Perm.cons _ (List.Perm.cons a (A3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[D5] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:b9 (f2 r)=l:=by
       first
       | exact Q6 hwf' b2 (inr rfl) (isOr:=false) (guard:=guard) (by rw[<- H2 false (List.Perm.cons _ (List.Perm.cons b (A3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact Q6 hwf' b2 (inr rfl) (isOr:=true) (guard:=guard) (by rw[<- H2 false (List.Perm.cons _ (List.Perm.cons b (A3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[D5] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[E4];unfold Bw;refine F7 M l guard true c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=Q5 h;simp only[ad,↓reduceIte] at j p hf;unfold l5 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n5,n6,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g2 p;rw[g0,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- j6] at hb o;rw[<- g0] at o;apply g2 hb;apply g2 o;first
      | (have z:=Q8 l (f0 guard false a b) e f (e5 d);simp only[j5,<- B4,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=Q8 l (f0 guard true a b) e f (e5 d);simp only[j5,<- B4,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g2 q;apply g2 hf;(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn
    . right;rw[g0,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(B3 (f0 guard false a b) a e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(B3 (f0 guard true a b) a e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g2 g;apply g2 d1;apply g2 hf;(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn
    . right;rw[g0,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(B3 (f0 guard false a b) b e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(B3 (f0 guard true a b) b e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g2 g;apply g2 c3;apply g2 hf;(first | unfold j1 | unfold j3);simp only[r8,j5];exact hn)
lemma gP (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(k4 e g d true c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=true->N6 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e5 (f2 i))=true:=by
 unfold N6
 exact F7 e g d true c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(P9 e g d c m p o k i q false a b j l f).mpr (by simpa only[e6,j6] using h);exact ⟨hp,by simpa only[E2,j0,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(P9 e g d c m p o k i q true a b j l f).mpr (by simpa only[e6,j6] using h);exact ⟨hp,by simpa only[E2,j0,↓reduceIte] using hd⟩)
lemma gF {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g4) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e8 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=c9 c.pz l) (a1:c.ws.length<=k+4):(w4 target c.ws||(q0 M (2^pairs.length - 1) (g3 lanes.length) (k+2) (nb,c)).any (fun q=>k9 M target g (2^pairs.length - 1) (g3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->k9 M target g (2^pairs.length - 1) (g3 lanes.length) (k+3) nb c.ls c.pz c.ws=true:=by
 have r:ble (h5 c.ws) (succ (succ (k+2)))=true:=by rw[x9];exact ble_eq.mpr a1
 cases nb
 . unfold k9 q0;simp only[ad,↓reduceIte,ai,al,R4];unfold T6;simp only[i0,M8,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (b3 false c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h5 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,E4,g7,v]
         have b2:h5 c.ws<=succ (k+2):=by
          rw[x9] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact eE M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) (h5 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,U0,g7,v];rw[beq_eq.mp o] at d;exact Jc M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold k9 q0;simp only[↓reduceIte,ah,an,R4];unfold U1;simp only[i0,M8,U0,E4,Kj,Jr,g7,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h5 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h5 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[x9] at a0;cases m:beq (h5 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[x9,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h5 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[x9,beq_eq.mpr t] at j;cases j
           have b1:succ (h5 c.ws) < succ (k+2):=by rw[x9];omega
           rcases d with y | z
           . left;exact gP M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) (h5 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g7];exact Ao (g3 lanes.length) (succ (k+2)) (h5 c.ws) c.ls c.pz true _ c.ws i (by rw[x9];omega) (ble_eq.mpr (by rw[x9];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h5 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g7];apply gO (succ (k+2)) (h5 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Ao (g3 lanes.length) (succ (k+2)) (h5 c.ws) c.ls c.pz true _ c.ws i (by rw[x9];omega) (ble_eq.mpr (by rw[x9];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h5 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g7];exact gN (g3 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:false=ble (succ (h5 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h5 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g7];exact Ao (g3 lanes.length) (succ (k+2)) (h5 c.ws) c.ls c.pz false _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (b3 false c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Jc M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma iG {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e8 M q f w) (z2:p4 m0 f (k+3) nb.toNat pz t) (xd:m8 (f6 M) (g5 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g4) (nb':aa),(if !nb||beq t.length (k+4) then b3 false t=2^q.length - 1/\nb'=false/\c ∈ k4 M (2^q.length - 1) (g3 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ k4 M (2^q.length - 1) (g3 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ w6 M (2^q.length - 1) (g3 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w)/\p4 m0 f (k+2) nb'.toNat c.pz c.ws/\m8 (f6 M) (g5 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o2 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=Q7 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g3 f.length;have x4:∀ l < f.length,32<=c9 pz l:=(v4 f.length pz z2.1).mp (G4 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:i3 (f6 M) (g5 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=true->g.length=k+3)->(chkS=true->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ u9 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold u9;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[An hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[G2 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),b3 d (nw::x::r)=y->beq (lor (e6 d nw|||b3 d r) (e6 d x)) y=true:=by
   intro d nw x r hc;rw[beq_eq,h7,<- hc,o5,o5];apply au;intro i;simp only[ar];cases (e6 d nw).testBit i<;>cases (b3 d r).testBit i<;>cases (e6 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o2 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->m8 (f6 M) (g5 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b3 d g=y) ->
      ∃ c ∈ k4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\m8 (f6 M) (g5 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o2 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BO;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BO (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w3 M z t=true:=Kh b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:i6 ls a.tt b.tt z=true:=kA ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
     let nw:J:=f0 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e8 M q f nw:=by
      have yh:shiftRight gd 5=o4 f.length:=fD f.length;cases e<;>(simp only[nw,f0,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact kC d2 p0 | exact kR d2 p0)
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- zz]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>zn (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr
     let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W J:=match s,k1 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,false=>d1 | true,false=>d1 - a.c | false,true=>d1 - b.c | true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (zz ▸ by simp[he])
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
     have zj:=dU (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (fC z2 xr) x4 s k1;have a2:p4 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=G4 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[v4 f.length d1 e2];intro l hl;have zr:=(v4 f.length b0 a2.1).mp c1 l hl;have e4:=o9 d2;have w0:=o9 p0
      have xw:∀ j < f.length,31<=c9 d1 j:=fun j hj=>by
       have hq:c9 d1 j+c9 nw.c j=c9 pz j+c9 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((o9 e3).2 j hj).1;omega
      have hsub_le:c9 b0 l<=c9 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(m9 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(m9 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=m9 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=m9 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:b3 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (b3 d l0)) (b3 d l1)) (b3 d a1)=b3 d r:=by simp[r,A0,bg]
     have xz:⟨z,b0,g⟩ ∈ t1 M y gd d (k+3) t.length ls pz t a b (e6 d a) (e6 d b) (lor (lor 0 (b3 d l0)) (b3 d l1)) r a1 e:=by
      unfold t1;have hpor':i6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[h9,h7,<- o0] using xp
      have hfr':(if e then n8 M z t else n7 z t)=true:=by cases e<;>simp only[↓reduceIte,ad];exact dZ xt;exact eH xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=iD (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f0] using h1
      have zl:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (b3 d l0)) (b3 d l1)) (b3 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e6 d nw|||b3 d r:=by
       rw[k2,h7,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e6 d nw|||b3 d r) (e6 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||z6 y (b3 d r) nw.s0 nw.a0 x.s0 x.a0) then u9 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have g6:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||z6 y (b3 d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact fW hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g6,yf,Bool.or_true,CB,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g6:beq (e6 d nw|||b3 d r) y=true:=by simpa[beq_eq,o5] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (b3 d r) nw.s0) y||beq (lor (b3 d r) nw.a0) y))=true:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact fV hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,g6,yg,CB,↓reduceIte]
        exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      . exact inl (inr (zp b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (zp a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CB,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
     have zt:⟨z,b0,g⟩ ∈ k4 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ k4 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply eJ l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f4 (l0.reverse++[]) l1.reverse a1=r from by simp[f4,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->m8 (f6 M) (g5 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b3 d g=y) ->
      ∃ c ∈ k4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\m8 (f6 M) (g5 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=jG xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (iY M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=true
    . have xi:b3 false t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Ar hp zf ya;simp at hnb0
       . exact G2 hp zi zf ya yc (beq_eq.mp zb)
      have h4:m8 (f6 M) (g5 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact eC k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Ar hp a0 (e1 ▸ o2 h4));exact ⟨c,false,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=false:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>L1 hp a0 (e1 ▸ l3));exact ⟨c,true,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:m8 (f6 M) (g5 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o2 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w3 M z t=true:=Kh b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:E6 ls a.tt z=true:=jC ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BF xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BO
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e8 M q f nw:=by subst z1;exact kD (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=eA (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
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
     have c1:b0&&&gd=gd:=G4 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[v4 f.length (pz - a.c) e2];intro l hl;have zr:=(v4 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=o9 d2;have xa:=m9 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:b3 false g=y:=Ar hp a0 (e1 ▸ x1);have k2:lor (lor 0 (b3 false l0)) (b3 false a1)=b3 false r:=by simp[r,A0]
     have yk:⟨z,b0,g⟩ ∈ H4 M y gd (k+3) t.length ls pz t a (lor 0 (b3 false l0)) r a1:=by
      unfold H4
      simp only[show E6 ls a.tt (xor M a.tt)=true from by simpa[w7,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,
       show w3 M (xor M a.tt) t=true from by simpa[w7,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (b3 false l0)) (b3 false a1)) a.a0=e6 false nw|||b3 false r from by rw[k2,h7,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e6 false nw|||b3 false r) y=true from by simpa[beq_eq,o5] using zk]
      . right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have g6:beq (lor (e6 false nw|||b3 false r) a.s0) y=true:=n false nw a r zk;simp only[r2,y1,g6,CB,↓reduceIte,BX];rfl
     have xg:⟨z,b0,g⟩ ∈ w6 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ w6 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=gB l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=false:=y7 (by omega);exact ⟨⟨z,b0,g⟩,false,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Jw {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true/\M.testBit pq.2=true/\target.testBit pq.2=false) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e8 M pairs lanes w)->p4 avM_fn lanes k r.toNat pz i->m8 (f6 M) (g5 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->k9 M target (M^^^target) (2^pairs.length - 1) (g3 lanes.length) k r ls pz i=true:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=Q7 e d;cases r<;>simp[k9,x5,Ku,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold k9 x5;simp only[ad,↓reduceIte];exact As e (o2 d) f
   . unfold k9 x5;simp only[↓reduceIte];exact As e (o2 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold k9 x5;simp only[ad,↓reduceIte];exact Js e (fun w hw=>(o w hw).sub) c1 b2 (o2 d) f
    . unfold k9 x5;simp only[↓reduceIte];exact Js e (fun w hw=>(o w hw).sub) c1 b2 (o2 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p6 (o2 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=c9 pz l :=
     (v4 lanes.length pz m.1).mp (G4 a0 e o m (o2 d) f)
    apply gF (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Ku,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=iG hp a0 e o m d f hg;unfold q0;simp only[x9];by_cases v:(!r||beq i.length (k+4))=true
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (b3 false i) (2^pairs.length - 1)=true:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih false c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih true c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih false c.ls c.pz a2 c.ws b0 t h g y⟩
def A6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*A6 tt rest
def A7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*A7 tt rest
lemma eR (e:ℕ) (c:W (ℕ×ℕ)):M7 (A6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[A6],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold A6;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*A6 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,h9] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*A6 e d)/64 =
       A6 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma eS (e:ℕ) (c:W (ℕ×ℕ)):M7 (A7 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[A7],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold A7;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*A7 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,h9] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*A7 e d)/64 =
       A7 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma M3 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e8 M f c w) (h:g.length<=63):f9 g < 64^c.length/\∀ l < c.length,c9 (f9 g) l=h8 g l/\h8 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f9,h8,T2],by simp[h8]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e8 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=o9 m
  have j:=Am c.length w.c (f9 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change c9 (w.c+f9 d) l=c9 w.c l+h8 d l /\
   c9 w.c l+h8 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i4:ℕ:=36
def b6:ℕ:=68719476735
def h6:ℕ:=39125847426
lemma jB:b6=2^i4 - 1:=by decide +kernel
lemma B7 (r:ℕ):b6.testBit r=decide (r < i4):=by rw[jB,aw]
def Lb:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def kX (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def B1:W (W aa):=Lb.map kX
def a4:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def J8 (M:ℕ):ac ℕ:=(a4.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ k7 (f6 M) (g5 M) (h6&&&M) k 1 (J8 M)
def H9 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t6 e w.tt)&&beq w.hi (t5 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (A6 w.tt d)&&beq w.b (A7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o4 d.length) w.c)
def J9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t6 e w
 let hi:=t5 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=A6 w d
 let b:=A7 w d
 let c:=lor a b
 let nc:=xor (o4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v7:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v7 xs d else v7 xs (x::d)
lemma T1 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:H9 M d c w=true):e8 M d c w:=by
 unfold H9 at h;simp only[ag,ce,beq_eq,h9,h7,w7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact eR w.tt c
 . rw[p];exact eS w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g9 (J:W (W aa)) (i:ℕ):ℕ:=y0 (J.map fun w=>w.getD i false)
lemma gW (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by simp only[cq,BZ];cases J[r]?<;>simp
lemma x0 (J:W (W aa)) (i r:ℕ):(g9 J i).testBit r=(J.getD r []).getD i false:=by rw[g9,Bm,gW]
lemma Bv {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Bu {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BJ h]
lemma gY {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i false=w.getD i false:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma gX {w:W aa} {g:Gate}:(step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by simp[step]
lemma Kr (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BZ];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Cf {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):g9 (J.map (fun w=>step w g)) i=g9 J i:=by
 apply au;intro r;rw[x0,x0,Kr];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[gY (by rw[c _ (Bv h)];exact d)]
 . simp only[h,↓reduceIte];rw[Bu (cs h)]
lemma iI {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):g9 J i=0:=by
 apply au;intro r;rw[x0,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Bv h)];exact d)
 . rw[Bu (cs h)];rfl
lemma jJ {J:W (W aa)} (hN:J.length=i4) (i r:ℕ) (hr:i4<=r):(g9 J i).testBit r=false:=by rw[x0,Bu (by omega)];rfl
lemma Kz {x:ℕ} (c:∀ r,i4<=r->x.testBit r=false):x&&&b6=x:=by apply au;intro r;rw[aq,B7];by_cases h:r < i4<;>simp[h];exact c r (cs h)
lemma Ld {x:ℕ} (c:∀ r,i4<=r->x.testBit r=false):x|||b6=b6:=by apply au;intro r;rw[ar,B7];by_cases h:r < i4<;>simp[h];exact c r (cs h)
def Ci (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma A9 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=i4) (g:Gate) (z:ℕ) (c:∀ r,(r < i4->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false))/\(i4<=r->z.testBit r=false)):g9 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[x0,Kr];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=gX (w:=J.getD r []) (g:=g);rw[d _ (Bv h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Lf:GateOp->aa
 | GateOp.not=>true
 | _=>false
def x8 (gs:W Gate):ℕ:=(gs.filter fun g=>Lf g.op).length
lemma dS (C:Circuit):x8 C.gates=PEqualNP.NotBracket.notCount C:=by unfold x8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma iK {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=i4) (av:ac ℕ) (c:∀ i,i9 b6 av (g9 J i)) (g:Gate) (hg:Ci g):∃ z,(i9 b6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f6 b6 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g5 b6 a))/\g9 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=jJ o;have s:∀ r,i4<=r->b6.testBit r=false:=fun r f=>by rw[B7];simp;omega
 have hmk':∀ r,r < i4->b6.testBit r=true:=fun r f=>by rw[B7];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨b6,inl (inr (inl rfl)),A9 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),A9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b6,inl (inr (inl rfl)),A9 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨g9 J i,inl (c i),A9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],m i r⟩
  . refine ⟨g9 J i,inl (c i),A9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],m i r⟩
  . refine ⟨b6^^^g9 J i,?_,A9 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^g9 J i=0
        . exact inl (inl e)
        . by_cases d:b6^^^g9 J i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,g9 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨g9 J i&&&g9 J j,?_,A9 t o _ _ ?_⟩
    . by_cases e:g9 J i&&&g9 J j=0
      . exact inl (inl e)
      . by_cases d:g9 J i&&&g9 J j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Kz (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Kz (m i)];exact c i
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨g9 J i|||g9 J j,?_,A9 t o _ _ ?_⟩
    . by_cases e:g9 J i|||g9 J j=0
      . exact inl (inl e)
      . by_cases d:g9 J i|||g9 J j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Ld (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Ld (m i)] at d;exact absurd rfl d
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨b6^^^g9 J i,?_,A9 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^g9 J i=0
        . exact inl (inl e)
        . by_cases d:b6^^^g9 J i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,g9 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def N1 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma iS (c:W Gate):∀ J,N1 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[N1]
 | cons g c d=>intro J;show N1 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma iT (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Ci g)
  (m:tgt≠0) (l:tgt≠b6) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=i4 ->
   (∀ i,i9 b6 av (g9 J i))->∀ o,g9 (N1 gs J) o=tgt ->
   k7 (f6 b6) (g5 b6) tgt gs.length (x8 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=iK hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i4:=by simp[hN]
  have e:x8 gs<=x8 (g::gs):=by
   unfold x8;rw[BM];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,i9 b6 av (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Cf hl g hi];exact d i
    exact inl (D4 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,i9 b6 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Cf hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     D4 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,i9 b6 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Cf hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:x8 (g::gs)=x8 gs+1:=by
     unfold x8;rw[BM,ite_eq_left (by simp[Lf,j])];simp
    have h:x8 (g::gs) - 1=x8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma kS:B1.length=i4:=by decide +kernel
lemma Le:∀ w ∈ B1,w.length=12:=by decide +kernel
lemma Jz:h6≠0/\h6≠b6/\h6&&&b6=h6:=by decide +kernel
lemma jM:(AH 12).all (fun i=>let x:=g9 B1 i
 beq x 0||beq x b6||(a4.map (fun u=>land u b6)).contains x)=true:=by decide +kernel
def S7 (i j w:Nat):Nat:=P7 (CD 2 i) fun pi=>P7 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q4A (i j w:Nat):S7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold S7;rw[Cn,Cn,U8,U8];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma fI (i j w k:Nat):(S7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q4A];by_cases e:i=j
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
def m4:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S7 i j (m4 xs w)
def Bd:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bd xs)
lemma K9 (c:W (Nat×Nat)) (w k:Nat):(m4 c w).testBit k=w.testBit (Bd c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (fI i j _ k).trans (e _)
lemma fF (c:W (Nat×Nat)):Function.Injective (m4 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Bd c).surjective k;simpa only[K9] using congrArg (fun z:Nat=>z.testBit j) d
lemma fE (c:W (Nat×Nat)) (a b:Nat):m4 c (a&&&b)=m4 c a&&&m4 c b:=by apply au;intro j;simp only[K9,aq]
lemma fS (c:W (Nat×Nat)) (a b:Nat):m4 c (a|||b)=m4 c a|||m4 c b:=by apply au;intro j;simp only[K9,ar]
lemma fG (c:W (Nat×Nat)) (a b:Nat):m4 c (a^^^b)=m4 c a^^^m4 c b:=by apply au;intro j;simp only[K9,ax]
lemma eT (c:W (Nat×Nat)):m4 c 0=0:=by apply au;intro j;simp[K9]
lemma Je (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):k7 (f6 m) (g5 m) g k nu s->k7 (f6 (m4 i m)) (g5 (m4 i m)) (m4 i g) k nu (s.image (m4 i)):=by
 let f:=m4 i;have t:Function.Injective f:=fF i;have z0:f 0=0:=eT i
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
      . exact bd.mpr (inl (fE i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (fS i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (fG i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def l8 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (f6 M) (g5 M) (h6&&&M) k 1 (l8 M A)
def C1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::C1 xs (am/2) else C1 xs (am/2)
def B (am:ℕ):W ℕ:=C1 a4 am
lemma eW {M k:ℕ} (h:c5 M k):U M a4 k:=h
lemma Jt {M k:ℕ} (h:U M a4 k):c5 M k:=h
lemma iV {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):l8 M A ⊆ l8 M d:=by intro x c;simp only[l8,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Jf {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (G7 d (iV h))
lemma eL {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=true) (e:U M c k):U M A k :=
 Jf (fun a d=>bp.mp (bo.mp h a d)) e
lemma S6 (L:W ℕ):∀ (d a:ℕ),a ∈ C1 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[C1] at c
 | cons x xs e =>
  intro d a c;simp only[C1] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma dT (c:ℕ) {M k:ℕ} (h:c5 M k):U M (B c) k :=
 Jf (fun a d=>S6 a4 c a d) h
def a5 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ m8 (f6 M) (g5 M) (h6&&&M) 1 0 zs S
lemma Ag {M K:ℕ} {A:W ℕ} (h:a5 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=fM g;exact h e S d i (fun _ f=>nomatch f) c
lemma gE (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=true) (h1:a5 M s K e) (z:a5 M A K (w::e)):a5 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[l8,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def N4 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def k6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v0 M d (AH i4)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v7 raw []).map (J9 e f)
def A5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v0 M d (AH i4)
 beq (land M b6) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g3 e.length) &&
 beq j (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (H9 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d9 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v0 M d (AH i4)
 beq (land M b6) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g3 e.length) &&
 beq i (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m3 (M d f g:ℕ):aa :=
 let e:=v0 M d (AH i4)
 beq (land M b6) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c6 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g3 d.length) &&
 beq f (l6 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c8 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:m3 M c d j=true) (i:c6 M f g K e=true):d9 M c d j f g K e=true:=by unfold d9;unfold m3 at h;unfold c6 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma fY (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):A5 M c f i g h K e d A=(d9 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (H9 M (v0 M c (AH i4)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Kn:∀ (d c:W ℕ) (y:ℕ),y ∈ v7 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[v7]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=true
  . have g:x ∈ c:=bp.mp e;rw[v7,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[v7,ite_eq_right e,f,aF,aF];tauto
lemma fZ:∀ (d c:W ℕ),c.Nodup->(v7 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[v7];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=true
  . rw[v7,ite_eq_left e];exact f c h
  . rw[v7,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma kV (c d:W (ℕ×ℕ)) (w:ℕ):(J9 c d w).tt=w:=rfl
lemma iO (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (J9 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,kV]
lemma Kv (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(k6 M c d A).map J.tt=v7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 iO _ _ _
lemma iJ {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=false) (f:beq y M=false):H9 M c d (J9 c d y)=true:=by unfold H9 J9;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Ks {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ k6 M c d A):∃ x ∈ A,w=J9 (v0 M c (AH i4)) d (land x M)/\beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[k6,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Kn _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Bc {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:d9 M c e i f g K d=true):A5 M c e i f g K d (k6 M c d A) A=true:=by
 rw[fY,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Kv];exact fZ _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Ks l;exact iJ (by rw[h9,h9,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((k6 M c d A).map J.tt).contains (land x M))=true
   rw[Kv];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Kn _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Ks l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=iW d c
lemma eV {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:a5 M A K c):a5 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma dJ {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a5 M A K d:=by intro zs S e f _ c;exact h (G7 (S8 (Ja (o2 c)) e (le_refl 1)) f)
lemma Km {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:A5 M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>N4 M k0 l&&z5 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ m8 (f6 M) (g5 M) c 1 0 zs (l.map J.tt).toFinset):a5 M A K k0:=by
 unfold A5 at h2
 simp only[ag,ce,beq_eq,ble_eq,h9,w7,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v0 M c (AH i4)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Bf M c (AH i4)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (c&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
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
 have i:∀ w ∈ l,e8 M g d w:=fun w hw =>
  T1 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[l8,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':m8 (f6 M) (g5 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o2 hpor'
 have h3:l.length<=K+1:=by
  have:=p6 htr';rw[bv b0,bx] at this;omega
 have t2:=R0 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=M3 i (by omega)
 have b1:=m9 d.length (l6 K d) (f9 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p4 (fun M'=>l8 M' A) d K 1 (o - f9 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,l8 (d.getD f (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bw.mp hw).1;obtain ⟨u,b2,p2⟩:=ay.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bi,bj M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have g6:(o - f9 l)&&&m=m:=by
  rw[l2];exact G4 (avM_fn:=fun M'=>l8 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=L1 v i htr';rw[hl,x7] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < i4,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < i4
      . by_cases a0:M.testBit b=true
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,B7] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     have w0:∃ b < i4,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply au;intro b;by_cases h4:b < i4
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,B7] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Av,M2,BL,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:z5 k1 m o K l=true:=by
  unfold z5;simp only[zi,ai,aj,ag,ble_eq,beq_eq,h9];refine ⟨⟨⟨h3,g6⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact L1 v i htr'
    . simp only[ah];exact G2 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact An v b0 i htr' t h
    . rfl
 have k2:N4 M k0 l=true:=by
  simp only[N4,bo,h9,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>N4 M k0 l&&z5 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma eD {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:A5 M c b1 e1 m g K d e A=true) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:z5 e1 m g K e=true->!k9 M c b1 e1 m K true 0 (sub g (f9 e)) e=true):a5 M A K A:=by
 unfold A5 at h4
 simp only[ag,ce,beq_eq,ble_eq,h9,w7,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g6:c≠M:=fun he=>by simp[he] at m1
 let r:=v0 M c (AH i4)
 have o:∀ pq ∈ r,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Bf M c (AH i4)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (c&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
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
 have j:∀ w ∈ e,e8 M r d w:=fun w hw=>T1 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[l8,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':m8 (f6 M) (g5 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o2 hpor'
 have k0:e.length<=K+1:=by
  have:=p6 htr';rw[bv k,bx] at this;omega
 have r1:=R0 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=M3 j (by omega)
 have b0:=m9 d.length (l6 K d) (f9 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p4 (fun v2=>l8 v2 A) d K 1 (g - f9 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,l8 (d.getD i (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bi,bj M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - f9 e)&&&m=m:=by
  rw[d1];exact G4 (avM_fn:=fun v2=>l8 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=L1 o j htr';rw[hl,x7] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < i4,M.testBit b=true/\c.testBit b=true:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < i4
      . by_cases a1:M.testBit b=true
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=false:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,B7] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < i4,M.testBit b=true/\c.testBit b=false:=by
      by_contra zb;push Not at zb;apply g6;apply au;intro b;by_cases k1:b < i4
      . by_cases a1:M.testBit b=true
        . have x3:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=false:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,B7] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Av,M2,BL,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:z5 e1 m g K e=true:=by
  unfold z5;simp only[zd,ai,aj,ag,ble_eq,beq_eq,h9];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact L1 o j htr'
    . simp only[ah];exact G2 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact An o k j htr' y h
    . rfl
 have h1:=Jw (avM_fn:=fun v2=>l8 v2 A) t2 g6 o t K true 0
  (g - f9 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !k9 M c b1 e1 m K true 0 (g - f9 e) e=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma u0 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d9 M c e i f g K d=true) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (f9 (k6 M c d A)),k6 M c d A⟩]:W g4).all (fun s=>!k9 M c e i f K true s.ls s.pz s.ws)=true):a5 M A K A :=
 eD (Bc j) l (fun _=>by simpa using h)
lemma eG {K m:ℕ} (d:a4.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (h:a5 b6 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ m8 (f6 b6) (g5 b6) h6 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&b6=x/\x≠0/\x≠b6:=by
  have f:=bo.mp d x (S6 a4 m x e);simpa[ag,h9,and_assoc] using f
 have j:h6&&&b6=h6:=Jz.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma a8 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=true) (d:U M c k):U M A k:=eL h d
lemma b8 (c:ℕ) {M k:ℕ} (h:c5 M k):U M (B c) k:=dT c h
lemma b5 {M k:ℕ} (h:c5 M k):U M a4 k:=h
lemma d4 {M k:ℕ} (h:U M a4 k):c5 M k:=h
lemma d7 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=true) (g:a5 M d K c) (f:a5 M A K (w::c)):a5 M A K c:=gE w e g f
lemma d6 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:a5 M A K c):a5 M A K d:=eV e h
lemma n9 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a5 M A K c:=dJ c h
lemma m2 {M K:ℕ} {A:W ℕ} (h:a5 M A K []):U M A K:=Ag h
lemma O {a b:aa} (h:(a&&b)=true):a=true:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=true):b=true:=(ag a b ▸ h).2
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def U5 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Iu {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ U5 M A<->x ∈ l8 M A:=by
 simp only[U5,l8,bw,ay,be,az,
  ag,ce,h9]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m4 xs M) M'&&beq (m4 xs (land h6 M)) (land h6 M')&&(U5 M A).all (fun x=>(U5 M' A').contains (m4 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=true) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,h9,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Je e M (h6&&&M) k 1 (l8 M A) l;rw[o,m] at hb';apply h;apply G7 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Iu.mp (d x (Iu.mpr j))
lemma Az:∀ (c:W ℕ) (m:ℕ),c.Nodup->(C1 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold C1
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (S6 c (m/2) x d),Az c (m/2) e.2⟩
  . exact Az c (m/2) e.2
def i2 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub b6) M_sub&&!beq (land h6 M_sub) 0&&!beq (land h6 M_sub) M_sub&&ble K ((A.filter (fun u=>g8 M_sub u)).length+K_sub)
lemma i7 {M_sub K_sub K m:ℕ} (s:a4.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (c3:a4.Nodup) (c:i2 M_sub K_sub K (B m)=true) (hL:U M_sub (B m) K_sub):a5 b6 (B m) K (B m):=by
 unfold i2 at c;simp only[ag,ce,beq_eq,ble_eq,h9] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:h6&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:h6&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:h6&&&b6=h6:=Jz.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&b6=x/\x≠0/\x≠b6:=by
  have hp:=bo.mp s x (S6 a4 m x hx);simpa[ag,h9,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[l8,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o2 l
 have g:∀ t ∈ (B m).toFinset,i9 M_sub (l8 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Iv j c2 c1 zs 1 (B m).toFinset (l8 M_sub (B m)) b2 g;have v:(B m).Nodup:=Az a4 m c3
 have f:((B m).toFinset.filter (fun w=>g8 M_sub w=true)) =
   ((B m).filter (fun w=>g8 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>g8 M_sub w=true)).card =
   ((B m).filter (fun w=>g8 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (S8 d1 d (le_refl 1))
def H1 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g4
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g4) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g4) [] [⟨0,pz,l⟩]
      (AA
       (AA true (k5 e l) (beq len K))
       (beq (b3 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g4) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g4)
       (AA (motive:=fun _=>W g4) []
        (H1 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g4) []
       (P7 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g4) []
         (P7 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g4) []
           (H1 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def v9 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g4:=H1 h e K g M d (I0 true d) 0 f 0 []
lemma iH (d c:W J):f9 (d++c)=f9 d+f9 c:=by
 induction d with
 | nil=>simp[f9]
 | cons w e ih=>change w.c+f9 (e++c)=(w.c+f9 e)+f9 c;omega
lemma Ah {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e8 M c e w) (r:ℕ) (j:c.length<=r):(b3 d g).testBit r=false:=by
 rw[m7];simp only[BH];intro w h;have i:=Kx (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=true);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=true);rw[i];decide
lemma Jd {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e8 M c e w) (h:b3 false g=2^c.length - 1):b3 true g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=true:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m7,bt] at o;obtain ⟨w,j,d⟩:=o;rw[m7,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=true at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Ah f r i,aw];simp[l]
lemma Ir {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e8 M c d w) (g:∀ w ∈ f,e8 M c d w) (e:b3 true (l++p)=2^c.length - 1):lor (b3 true l) (b3 true f)=2^c.length - 1:=by
 apply au;intro r;change ((b3 true l)|||(b3 true f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=true:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,A0,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[m7,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(b3 true f).testBit r=true:=by
      rw[m7,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Ah h r j,Ah g r j,aw];simp[q]
lemma eP {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e8 M l c w) (s:∀ w ∈ q,e8 M l c w) (v:(p++q).length<=K+1) (hg:(l6 K c - f9 (p++q))&&&g3 c.length=g3 c.length):(l6 K c - f9 p)&&&g3 c.length=g3 c.length:=by
 have y:=R0 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e8 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=M3 o (by omega);have i:=M3 m (by simp at v;omega)
 have h:=m9 c.length (l6 K c) (f9 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=m9 c.length (l6 K c) (f9 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[v4 c.length _ h.1] at hg;rw[v4 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:h8 p e<=h8 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[cd,h8];exact Nat.add_le_add_left ih _
 omega
lemma Is {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e8 M d lanes w)->N4 M c3 (c.reverse++l2)=true->z5 (2^d.length - 1) (g3 lanes.length) (l6 K lanes) K (c.reverse++l2)=true->(⟨0,l6 K lanes - f9 (c.reverse++l2),c.reverse++l2⟩:g4) ∈ H1 (2^d.length - 1) (g3 lanes.length) K c3 M s (I0 true s) c.length (l6 K lanes - f9 c.reverse) (b3 true c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold z5 at v;simp only[ag,ce,ble_eq,beq_eq,h9] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=true:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:b3 true c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jd t l
  unfold H1
  have h0:(!c.isEmpty&&beq (b3 true c.reverse) (2^d.length - 1))=true:=by
   simp[c1,l1]
  have e4:AA
    (AA true (k5 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (b3 false c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=true:=by
   cases h1:c.length.beq (K+1)
   . simp only[i0];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,l6 K lanes - f9 c.reverse,c.reverse⟩:g4) ∈
   AA (motive:=fun _=>W g4) [] [⟨0,l6 K lanes - f9 c.reverse,c.reverse⟩]
    (AA
     (AA true (k5 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (b3 false c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e8 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e8 M d lanes w:=t w (BK _ (List.mem_cons_self));have i:∀ x ∈ s,e8 M d lanes x:=fun x hx=>t x (BK _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e8 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BK _ (z.subset hl))
  have h:=v;unfold z5 at h;simp only[ag,ce,ble_eq,beq_eq,h9] at h
  have m:b3 true (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jd k1 l
  rw[iF true (w::s)];unfold H1;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=false:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (b3 true c.reverse) (b3 true s)=2^d.length - 1 :=
    Ir hsub' g i m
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
   have y:ble (succ c.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,bc] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:f9 (w::c).reverse=f9 c.reverse+w.c:=by
    rw[ba,iH];change f9 c.reverse+(w.c+0)=_;omega
   have e2:sub (l6 K lanes - f9 c.reverse) w.c =
     l6 K lanes - f9 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e8 M d lanes x:=fun x hx=>by
    rw[ba,bk,BX] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e8 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(l6 K lanes - f9 (w::c).reverse)&&&g3 lanes.length =
     g3 lanes.length:=by
    apply eP o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (b3 true c.reverse) w.s1=b3 true (w::c).reverse:=by
    rw[ba,A0];change (b3 true c.reverse)|||w.s1=(b3 true c.reverse)|||(w.s1|||0);simp
   have j:lor (b3 true (w::c).reverse) (b3 true s)=2^d.length - 1:=by
    apply Ir hsub' o i;rw[q];exact m
   simp only[y,i0,↓reduceIte,Cn,e2,h9,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e8 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma fT {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:A5 M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(v9 c2 j f K k2 M m).all (fun s=>!k9 M d a2 c2 j K true s.ls s.pz s.ws)=true):a5 M A K k2:=by
 have m1:=b2;unfold A5 at b2
 simp only[ag,ce,beq_eq,ble_eq,h9,w7,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v0 M d (AH i4)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Bf M d (AH i4)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f6 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=h6&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e8 M a1 c w:=fun w hw=>T1 (x w hw);apply Km m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - f9 l,l⟩:g4) ∈ v9 c2 j f K k2 M m:=by
  unfold v9;rw[d3,r,t]
  have h1:=Is p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[f9,b3] using h1
 have c3:∀ w ∈ l,e8 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o2 d2
 have p1:l.length<=K+1:=by
  have:=p6 htr';rw[bv e1,bx] at this;omega
 have o0:=R0 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=M3 c3 (by omega)
 have z:=m9 c.length (l6 K c) (f9 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p4 (fun t2=>l8 t2 A) c K 1 (f - f9 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g6:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,l8 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g6.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Jw (avM_fn:=fun t2=>l8 t2 A) s0 r2 h3 o K true 0
  (f - f9 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - f9 l,l⟩ c1;change !k9 M d a2 c2 j K true 0 (f - f9 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:d9 M c f i e g K d=true) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(v9 i e g K j M (k6 M c d A)).all (fun s=>!k9 M c f i e K true s.ls s.pz s.ws)=true):a5 M A K j :=
 fT (Bc l) m h
lemma e0 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d9 M c f i e g K d=true) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(v9 i e g K [] M (k6 M c d A)).all (fun s=>!k9 M c f i e K true s.ls s.pz s.ws)=true):U M A K :=
 Ag (d5 j l h)
lemma v5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:d9 M c f i e g K d=true) (m:∀ p ∈ d,c5 p.1 (p.2 - 1)) (h:(v9 i e g K [] M (k6 M c d a4)).all (fun s=>!k9 M c f i e K true s.ls s.pz s.ws)=true):c5 M K :=
 Jt (e0 j (fun p l=>eW (m p l)) h)
abbrev t4 (cell target ngoal m60 guard k:ℕ) (s:g4):aa :=
 !k9 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Ch (cell target ngoal m60 guard k:ℕ) (q:aa×g4):aa :=
 !k9 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (v9 M60 GD BI K req M (k6 M T L A)).all (t4 M T NG M60 GD K)
lemma hP {K v t:ℕ} {g:W ℕ} (b0:d9 b6 h6 t v 0 0 K []=true) (y:a4.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (a2:(v9 v 0 0 K [] b6 (k6 b6 h6 [] a4)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=true) (a1:∀ m ∈ g,a5 b6 (B m) K (B m)):c5 b6 K:=by
 have c:=Bc (A:=a4) b0;have a0:=c;unfold A5 at c
 simp only[ag,ce,beq_eq,ble_eq,h9,w7,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v0 b6 h6 (AH i4)
 have i:∀ w ∈ k6 b6 h6 [] a4,e8 b6 r [] w :=
  fun w hw=>T1 (k w hw)
 apply Jt;apply Ag;apply Km a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (k6 b6 h6 [] a4):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - f9 l,l⟩:g4) ∈
   v9 v 0 0 K [] b6 (k6 b6 h6 [] a4):=by
  unfold v9
  have h1:=Is (lanes:=[]) b1 (fun _ h=>by cases h)
   (k6 b6 h6 [] a4) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g3,l6] using z)
  rw[q];simpa[f9,b3,g3,l6] using h1
 have h:=bo.mp a2 ⟨0,0 - f9 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact eG y (a1 m hm) zs hz hp
abbrev da:=[(45801799722,8)]
abbrev db:=[(255591360,9)]
abbrev dc:=B 3839
abbrev dd:=B 3071
abbrev de:=B 3583
abbrev df:=B 3967
abbrev dg:=B 2047
abbrev dh:=B 4091
abbrev di:=B 4079
abbrev dj:=B 4093
abbrev dk:=B 4031
abbrev dl:=B 4087
abbrev dm:=B 4063
abbrev dn:=B 3581
abbrev dp:=B 3567
abbrev dq:=B 4094
abbrev dr:=B 3807
abbrev ds:=B 3823
abbrev dt:=B 3575
abbrev du:=B 3963
abbrev dv:=B 3067
abbrev dw:=B 3965
abbrev dx:=B 3837
abbrev dy:=B 3069
abbrev dz:=B 3966
abbrev ea:=B 3831
abbrev eb:=B 3835
abbrev ec:=B 2043
abbrev ed:=B 4023
abbrev ee:=B 3551
abbrev ef:=B 4029
abbrev eg:=B 3582
abbrev eh:=B 3039
abbrev ei:=B 2045
abbrev ej:=B 4027
abbrev ek:=B 3070
abbrev el:=B 3951
abbrev em:=B 3579
abbrev en:=B 3063
abbrev eo:=B 2015
abbrev ep:=B 3935
abbrev er:=B 3838
abbrev es:=B 3055
abbrev et:=B 2046
abbrev eu:=B 4030
abbrev ev:=B 4015
abbrev ew:=B 3999
abbrev ex:=B 2039
abbrev ey:=B 2031
abbrev ez:=B 3959
abbrev fa:=1056964608
abbrev fb:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fc:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev fd:=16515072
abbrev fe:=67645734912
abbrev ff:=4363141380
abbrev fg:=1090785345
abbrev fh:=8726282760
abbrev fi:=0x7ffffffffffffffffffffffff
abbrev fj:=34905131040
abbrev fk:=0x7fffffffffffffff
abbrev fl:=258048
abbrev fm:=17452565520
abbrev fo:=528349120
abbrev fp:=2181570690
abbrev fq:=0xfffffffffffffffffffffffff
abbrev fr:=32715696000
abbrev fs:=0x7ffffffffffffffffffffff
abbrev ft:=46903590955
abbrev fu:=0xfffffffffffffff
abbrev fv:=64356093691
abbrev fw:=59992965175
abbrev fx:=0xffffffffffffffffffffffffffffffffff
abbrev fy:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fz:=255591375
abbrev ga:=51266911168
abbrev gb:=0xffffffffffffffff
abbrev gc:=55629843699
abbrev gf:=24702185495
abbrev gg:=0xffffffffffffffffffffffffffffffffffff
abbrev gh:=32715696030
abbrev gi:=0x7ffffffff
abbrev gj:=39125847426
abbrev gk:=0x20820820820
abbrev gl:=59070447095
abbrev gm:=0x820820820
abbrev gn:=63250108090
abbrev gp:=255652800
abbrev gq:=0x20820820
abbrev gr:=67612438400
abbrev gu:=64356331579
abbrev gv:=460064475
abbrev gw:=59070447040
abbrev gx:=0x20820820820820
abbrev gy:=67628437376
abbrev gz:=65431392000
abbrev ia:=55629840435
abbrev ib:=45801802410
abbrev ic:=45801802368
abbrev ie:=57811402805
abbrev ig:=29593629309
abbrev ii:=0x3ffffffffffffffffffffffffffff
abbrev ij:=37590141120
abbrev ik:=511305600
abbrev il:=28353603200
abbrev im:=0x820820820820820820
abbrev ip:=0x20820820820820820820820820820820
abbrev iq:=0x20820
abbrev ir:=61069295616
abbrev it:=21474919680
abbrev iu:=54774414579
abbrev iv:=22554169344
abbrev iw:=704645802
abbrev ix:=460175040
abbrev iy:=66537656128
abbrev iz:=61069069824
abbrev ja:=55629843648
abbrev jb:=25087967255
abbrev jc:=0xfffffffff
abbrev jd:=0x76265668a6d06044613553893035df50748115e0862e0
abbrev je:=0x820820820820
abbrev jf:=57996435510
abbrev jg:=51266718656
abbrev jh:=323749056
abbrev ji:=7518027783
abbrev jj:=0xffffffff
abbrev jk:=255591360
abbrev jl:=51539807232
abbrev jm:=38857345408
abbrev jn:=32212379550
abbrev jo:=32212379520
abbrev jp:=732695275
abbrev jq:=436209306
abbrev jr:=187433664
abbrev js:=0x7fffffffffffff
abbrev jt:=65431146240
abbrev ju:=63250345600
abbrev jv:=58902183990
abbrev jw:=54774411315
abbrev jx:=0x24a69a699a6964aaaa69a69a69a6aa6aa69a69a69a69a658a28e38e38e39249259659659659249279e79e79e7a28a28a28a28a28a28
abbrev jy:=0xfffff
abbrev jz:=57996438966
abbrev kc:=56922427392
abbrev kd:=56707203072
abbrev ke:=55848419328
abbrev kf:=52626197568
abbrev kg:=46903593664
abbrev kh:=32715573120
abbrev ki:=23622410262
abbrev kj:=21810462720
abbrev kk:=357912576
abbrev kl:=511305630
abbrev km:=503441280
abbrev kn:=50163878784
abbrev ko:=45801799680
abbrev kp:=34762656898
abbrev kq:=32715694110
abbrev kr:=29593436793
abbrev ks:=28353496704
abbrev kt:=22548664320
abbrev ku:=16361717775
abbrev kv:=0x820820820820820820820820820820
abbrev kx:=1039654720
abbrev ky:=834931776
abbrev kz:=67612184510
abbrev la:=61069299200
abbrev lc:=57811402752
abbrev ld:=53448281152
abbrev lf:=49085153280
abbrev lg:=47983017984
abbrev lh:=41886157248
abbrev li:=38991560706
abbrev lj:=38656085378
abbrev lk:=28353496730
abbrev ll:=21001404469
abbrev lm:=20724842515
abbrev ln:=15267324800
abbrev lp:=15032386446
abbrev lq:=12409565760
abbrev lr:=5326080
abbrev lu:=0x20820820820820820820820820
abbrev lv:=436209280
abbrev lw:=426086400
abbrev lx:=374865942
abbrev ly:=202637698
abbrev lz:=0x820820820820820
abbrev ma:=63250108032
abbrev mb:=56706990080
abbrev md:=52613550080
abbrev me:=50175937454
abbrev mf:=50175937408
abbrev mg:=44711280640
abbrev mh:=40812150822
abbrev mi:=39738146816
abbrev mj:=23991418902
abbrev ml:=20414361717
abbrev mm:=0x820820820820820820820820
abbrev mn:=704643114
abbrev mo:=425985600
abbrev mq:=391906752
abbrev mr:=301991058
abbrev ms:=100663686
abbrev mt:=52953677
abbrev mu:=9177315
abbrev mv:=6125015
abbrev mw:=5059776
abbrev mx:=9817030656
abbrev my:=4296343554
abbrev mz:=698613760
abbrev nd:=65446874880
abbrev nf:=63250341946
abbrev ng:=59993190455
abbrev nh:=58902187392
abbrev ni:=58888252854
abbrev nj:=58888028214
abbrev nl:=57811619840
abbrev nm:=56922213696
abbrev nn:=55848422656
abbrev np:=53687296050
abbrev nq:=51266715695
abbrev nr:=50164067200
abbrev ns:=49085337600
abbrev nt:=460064448
abbrev nv:=44722028544
abbrev nx:=436315776
abbrev ny:=43631247360
abbrev nz:=43620761640
abbrev oa:=39124536576
abbrev ob:=37590282275
abbrev oc:=34762394754
abbrev od:=32715573150
abbrev oe:=30534649600
abbrev og:=30064887552
abbrev oh:=27950899712
abbrev oi:=255590415
abbrev oj:=23991510400
abbrev ok:=23622410240
abbrev ol:=234881934
abbrev oo:=187432971
abbrev oq:=153354249
abbrev os:=4981971
abbrev ot:=0xffffffffffff
abbrev ou:=939757112
abbrev ov:=7516192775
abbrev ow:=494143296
abbrev ox:=4764796288
abbrev oy:=471139712
abbrev oz:=391905303
abbrev pa:=238551936
abbrev pb:=184550080
abbrev pc:=119304640
abbrev pd:=119275968
abbrev pe:=0x3ffff
abbrev pf:=65447116800
abbrev pg:=65431388160
abbrev ph:=62174760960
abbrev pk:=55616474355
abbrev pl:=54525952000
abbrev pm:=51552387072
abbrev pn:=51539804208
abbrev po:=47994372096
abbrev pp:=45801971754
abbrev pr:=45097156650
abbrev ps:=42540466215
abbrev pt:=39124536704
abbrev pu:=37581109440
abbrev pv:=35442266112
abbrev pw:=34762719234
abbrev px:=34628439170
abbrev py:=29593612345
abbrev ra:=28487901696
abbrev rb:=21001404529
abbrev rc:=20405841941
abbrev rd:=0x820820
abbrev re:=0x20820820820820820
abbrev rf:=5058579
abbrev rg:=766958400
abbrev rh:=436314138
abbrev ri:=402916482
abbrev rj:=251659215
abbrev rk:=234939264
abbrev rl:=234881920
abbrev rm:=57209408
abbrev rn:=0x1fffffffffffffffffffffffffffffffffffffffffffffff
abbrev ro:=61083749888
abbrev rp:=56720621568
abbrev rq:=55616474304
abbrev rr:=53687296000
abbrev rs:=47982837760
abbrev rt:=45812809770
abbrev ru:=45801799722
abbrev rv:=44722028585
abbrev rx:=41886154791
abbrev ry:=39125519744
abbrev rz:=37590141155
abbrev sc:=37077649536
abbrev sd:=37077647394
abbrev se:=34494218242
abbrev sf:=32212256670
abbrev sg:=30534647808
abbrev sh:=28502917632
abbrev si:=28487713336
abbrev sj:=27950899740
abbrev sk:=26306855424
abbrev sn:=26306675200
abbrev so:=24702186944
abbrev sp:=24696157655
abbrev sq:=23991420310
abbrev sr:=22900899840
abbrev ss:=15267266574
abbrev su:=14180155392
abbrev sv:=12409372713
abbrev sw:=0x4c04815825441d219329425665871a6dc35e31f4203e2
abbrev sx:=822086769
abbrev sy:=57147993
abbrev s2:=511182720
abbrev s3:=443025050
abbrev s4:=340869120
abbrev s5:=318768339
abbrev s6:=221565760
abbrev s7:=202637696
abbrev s8:=13045760
abbrev s9:=119275527
abbrev ta:=0x7808c18437c52c75d3759
abbrev tb:=0x4811823037851d43557d711859929a41b89d2e0461
abbrev tc:=0x3fffffffffffff
abbrev td:=0x8650768a80b0cc54d24e6d08510526567d715e762
abbrev te:=0x8650738980b0523557d711859929a41b89d15e461
abbrev tf:=0x8638968a80b0521d43556567d711841b89d15e461
abbrev tg:=7518056896
abbrev th:=5592384
abbrev ti:=4764796290
abbrev tj:=0x4408c17425c438680768850a78d60e490893714
abbrev tk:=0x3406424c341211371459539871b3de11f7205a1
abbrev tm:=0xcc24e6d08510521d46567d711829a89d15e2e0
abbrev tn:=0x8680738968a0cc84d6d00527d3855656118899
abbrev tp:=68719472703
abbrev tq:=66521915200
abbrev tr:=64356335355
abbrev ts:=62277267072
abbrev tu:=62174531136
abbrev tv:=61069066240
abbrev tw:=60129771520
abbrev tx:=58902408576
abbrev ty:=56706990132
abbrev tz:=54774411264
abbrev ua:=53435436096
abbrev ub:=53435432960
abbrev uc:=52344916992
abbrev ud:=50163875886
abbrev ue:=46903769835
abbrev uf:=43620764160
abbrev ug:=40358903808
abbrev uh:=39738146853
abbrev ui:=38656085376
abbrev uj:=37580966115
abbrev uk:=30064772892
abbrev ul:=30064772864
abbrev um:=28353601536
abbrev uo:=27917395584
abbrev uq:=25081939415
abbrev ur:=23997186048
abbrev ut:=22554084672
abbrev uu:=20414361664
abbrev uv:=19629343872
abbrev uw:=18258068544
abbrev ux:=13581555
abbrev uy:=11998593035
abbrev uz:=0x9e79e79e79e79e79e79e79e79e79e79228a2
abbrev va:=0x820820820820820820820820820820820820
abbrev vb:=0x4df5205615a2
abbrev vc:=0x2c75d3759
abbrev vd:=0x10359571b8a1
abbrev ve:=855641331
abbrev vf:=7989120
abbrev vg:=771754926
abbrev vh:=704645760
abbrev vi:=671091240
abbrev vj:=587204835
abbrev vk:=511303710
abbrev vl:=511303680
abbrev vm:=460173339
abbrev vn:=452986587
abbrev vo:=402719872
abbrev vp:=402654338
abbrev vq:=3933135
abbrev vr:=391999488
abbrev vs:=357826581
abbrev vt:=238551950
abbrev vu:=238551054
abbrev vv:=221564928
abbrev vw:=184549387
abbrev vx:=1006882560
abbrev vy:=0x238e28a39679e78e69a58a59e59e59e6
abbrev vz:=74898
abbrev wc:=1864128
abbrev wd:=1835463
abbrev we:=0x9a69268a69218a58a5965965965963
abbrev wf:=0x8a29e79e78a79e79e79e79e78a58a7
abbrev wg:=0x50738968a80b54d6d085159989d5df
abbrev wh:=0x48118230350738935511859929a41b
abbrev wi:=0x44c8d2814896758
abbrev wj:=954207744
abbrev wk:=805309488
abbrev wl:=766774080
abbrev wm:=443025024
abbrev wn:=436315802
abbrev wo:=374956032
abbrev wp:=357827904
abbrev wq:=357826560
abbrev wr:=323747859
abbrev wt:=323747840
abbrev wu:=221512512
abbrev wv:=187478720
abbrev ww:=187432960
abbrev wx:=170394240
abbrev wy:=167813130
abbrev wz:=100688256
abbrev xb:=67612184448
abbrev xc:=65514491904
abbrev xd:=64440241920
abbrev xe:=63265312442
abbrev xf:=62292471482
abbrev xg:=62159588928
abbrev xh:=58888252800
abbrev xi:=56707206400
abbrev xj:=54774205683
abbrev xk:=54761045235
abbrev xl:=53687299200
abbrev xm:=53687091250
abbrev xn:=52626398272
abbrev xo:=52626194432
abbrev xp:=52344913968
abbrev xq:=51266718703
abbrev xr:=51266715648
abbrev xt:=49404185472
abbrev xu:=48330362880
abbrev xv:=47994552320
abbrev xw:=46892321472
abbrev xx:=45097159338
abbrev xy:=44034162688
abbrev xz:=42540468672
abbrev ya:=42530245056
abbrev yc:=41886157287
abbrev yd:=41449684992
abbrev ye:=41439881600
abbrev yf:=41439723558
abbrev yg:=40812153216
abbrev yh:=39738298368
abbrev yi:=39125781760
abbrev yj:=39124471170
abbrev yk:=39124471040
abbrev yl:=38991560704
abbrev ym:=38857083264
abbrev yn:=38721816960
abbrev yo:=38656081920
abbrev yp:=38656016384
abbrev yq:=38655823104
abbrev yr:=36507363456
abbrev yu:=34762394624
abbrev yv:=34493958274
abbrev yw:=33294250015
abbrev yx:=31632656192
abbrev yy:=31625170944
abbrev yz:=28487713340
abbrev za:=28487713280
abbrev zb:=27950883328
abbrev zd:=27950842396
abbrev ze:=27917345308
abbrev zf:=27411874368
abbrev zg:=26321355264
abbrev zi:=24696157632
abbrev zj:=23991508992
abbrev zk:=23622411648
abbrev zm:=23622320150
abbrev zn:=22906404864
abbrev zo:=22554084693
abbrev zp:=22548579669
abbrev zq:=20719862976
abbrev zr:=17192599552
abbrev zu:=16361718720
abbrev zv:=15267267456
abbrev zw:=12409373248
abbrev zx:=11318854144
abbrev zy:=11307844136
abbrev zz:=0xfffffffffffffffffffffffffff
abbrev F2:=0x1ca4d67e2
abbrev L0:=0x259658e39659249679248e38e3
abbrev L4:=0x238e59658a3865965924924924
abbrev St:=7456512
abbrev aa0:=7188480
abbrev aa1:=5857280
abbrev aa2:=5591040
abbrev aa3:=5058560
abbrev aa4:=0x228a2
abbrev aa5:=7518056448
abbrev aa6:=7518028224
abbrev aa7:=7516193223
abbrev aa8:=53015104
abbrev aa9:=4764730754
abbrev ab0:=4295034242
abbrev ab1:=3222012096
abbrev ab2:=14646775
abbrev ab3:=13048896
abbrev ab4:=12848192
abbrev ab5:=11274987
abbrev ab6:=1022607360
abbrev ab7:=1022365440
abbrev ab8:=0xffffffffffffffffffffffff
abbrev ab9:=0x9658e39659249279238e38e5
abbrev ac0:=0x8629249229249249249a69a2
abbrev ac1:=0x8420a69c
abbrev ac2:=0x60c64d710751
abbrev ac3:=0x2c744d5d3759
abbrev ac4:=0xc45566dc862
abbrev ac5:=973319866
abbrev ac6:=937168375
abbrev ac7:=903089472
abbrev ac8:=783813550
abbrev ac9:=738200320
abbrev ad0:=698616384
abbrev ad1:=698613801
abbrev ad2:=687868480
abbrev ad3:=511182750
abbrev ad4:=503441310
abbrev ad5:=494262080
abbrev ad6:=470877568
abbrev ad7:=443131520
abbrev ad8:=436207642
abbrev ad9:=419432025
abbrev ae0:=402982016
abbrev ae1:=392000960
abbrev ae2:=391999511
abbrev ae3:=391906775
abbrev ae4:=323749075
abbrev ae5:=268438528
abbrev ae6:=238609280
abbrev ae7:=221511693
abbrev ae8:=218157888
abbrev ae9:=167772810
abbrev af0:=134479872
abbrev af1:=117469632
abbrev af2:=0xfffffffffffffffffffff
abbrev af3:=0x9e8a228a39659238e3923
abbrev af4:=0x820820820820820820820
abbrev af5:=0x6066c768864970a3cd553
abbrev af6:=0x28718959949b5dd89f7a1
abbrev af7:=9177280
abbrev af8:=7722816
abbrev af9:=6923930
abbrev ag0:=5857302
abbrev ag1:=4981952
abbrev ag2:=3670030
abbrev ag3:=1573254
abbrev ag4:=0x269a59a59658a38e38e6
abbrev ag5:=0x20820820820820820820
abbrev ag6:=0x7ffffffffffffffffff
abbrev ag7:=0x465369461675749c7a2
lemma i5:a4.all (fun x=>(Nat.land x b6==x)&&(x != 0)&&(x != b6))=true:=by decide +kernel
lemma i8:a4.Nodup:=by decide +kernel
abbrev dE:List (ℕ×ℕ):=[]
abbrev dF:List (ℕ×ℕ):=[]
abbrev bV:List (ℕ×ℕ):=[]
abbrev bW:=[(mn,5),(vh,5),(ae9,5)]
abbrev bX:List (ℕ×ℕ):=[]
abbrev bY:=[(ag3,5),(ag2,5),(11537152,4)]
abbrev bZ:List (ℕ×ℕ):=[]
abbrev cA:List (ℕ×ℕ):=[]
abbrev cB:=[(uf,4)]
abbrev cC:=[(lv,5),(402751512,4),(167813760,5),(wy,5),(ae9,5),(jq,7)]
abbrev cD:=[(aa3,5)]
abbrev cE:=[(aa2,5)]
abbrev cF:List (ℕ×ℕ):=[]
abbrev cG:=[(wk,4)]
abbrev cH:=[(kj,5)]
abbrev cI:=[(ms,5),(s9,8),(lx,8),(ve,8),(654313959,8),(6030807,9),(654311463,6),(385875991,6),(14155830,6),(vj,5),(5768598,6),(51118083,5),(mr,5)]
abbrev cJ:=[(51552193536,4),(jl,5),(lr,5),(it,5)]
abbrev cK:List (ℕ×ℕ):=[]
abbrev Lz:=[(zn,6),(mb,5),(mi,5)]
abbrev Ma:=[(289670208,4)]
abbrev Mb:=[(wu,6),(wp,5)]
abbrev Mc:List (ℕ×ℕ):=[]
abbrev Md:=[(7633633728,4)]
abbrev Me:=[(po,6),(kn,8),(pa,6),(yd,4),(xt,6)]
abbrev Mf:=[(kn,9),(pd,6),(ug,6),(jk,9),(lf,9),(xz,9)]
abbrev Mg:=[(mz,5),(mx,5)]
abbrev Mh:=[(kt,5)]
abbrev Mi:List (ℕ×ℕ):=[]
abbrev Mj:=[(mu,6)]
abbrev Mk:=[(ad0,8),(vh,5),(681576960,5),(jr,8),(wx,5),(ad2,5),(pb,5),(iw,7),(ab5,7)]
abbrev Ml:List (ℕ×ℕ):=[]
abbrev Mm:=[(wr,6)]
abbrev Mn:=[(iv,7),(ke,7),(13844480,5),(s8,5),(md,5),(kt,5)]
abbrev Mo:=[(ji,7),(mj,7),(lm,7),(ov,5),(oz,9),(zm,5)]
abbrev Mp:=[(kq,10)]
abbrev Mq:=[(nx,6)]
abbrev Mr:=[(lr,5),(s4,5),(nx,6),(vl,8),(vf,8),(km,8)]
abbrev Ms:=[(fr,10)]
abbrev Mt:=db
abbrev Mu:=[(jn,10)]
abbrev Mv:List (ℕ×ℕ):=[]
abbrev Mw:List (ℕ×ℕ):=[]
abbrev Mx:=[(rk,5),(15267323904,4),(15032443776,4)]
abbrev My:=[(vf,7),(6923904,4),(ad7,7)]
abbrev Mz:=[(ks,5)]
abbrev Na:=[(ks,5)]
abbrev Nb:=[(rl,5),(lv,5),(vl,6),(vf,7),(477218560,6),(3728256,4)]
abbrev Nc:=[(ks,5),(nx,6)]
abbrev Nd:=[(kh,6),(it,5),(kj,5),(il,7),(km,8)]
abbrev Nf:=[(kh,8)]
abbrev Ng:=[(uo,4),(il,7),(jo,7)]
abbrev Nh:=[(ks,5),(um,4),(kj,5),(it,5),(il,7)]
abbrev Ni:=[(kh,8)]
abbrev Nj:=[(km,8)]
abbrev Nk:=[(oe,6),(ks,5),(zj,5),(og,5),(rk,5),(oj,6)]
abbrev Nl:=[(mo,6),(jh,6),(wm,5),(6555200,5),(wt,5)]
abbrev Nm:=[(nt,8),(mw,6),(lw,6),(nx,6)]
abbrev Nn:=[(lw,6),(mw,6),(ik,9),(th,7),(kk,7),(nt,8),(km,8),(ix,9)]
abbrev No:=[(ki,8)]
abbrev Np:=[(it,5),(ki,6),(vz,5)]
abbrev Nq:=[(kj,5),(369188886,6),(rh,6),(mj,6),(ki,6)]
abbrev Nr:List (ℕ×ℕ):=[]
abbrev Ns:=[(jq,6),(27917289114,4),(ks,5)]
abbrev Nt:=[(km,8),(vz,5),(jn,9),(kq,9),(il,7),(lk,7),(rh,6),(mr,5),(kj,5)]
abbrev Nu:=[(jl,5),(lr,5),(ke,7)]
abbrev Nv:=[(iz,7)]
abbrev Nw:=[(lv,5),(zm,5),(6442451334,5),(ms,5),(ss,7),(ol,7),(sq,8),(lk,8),(ad8,5),(369098774,5)]
abbrev Nx:=[(ad3,10),(ad4,10)]
abbrev Ny:List (ℕ×ℕ):=[]
abbrev Nz:=[(og,6)]
abbrev Oa:=[(108186,6),(og,6),(lp,6),(jo,8),(124830,8),(sf,8)]
abbrev Ob:=[(gp,10)]
abbrev Oc:=[(pd,6),(wu,6),(pa,6)]
abbrev Od:=[(kk,6),(th,6),(wc,5),(vv,5),(jk,8),(s2,8),(ow,8),(mq,8)]
abbrev Oe:=[(uk,4),(lp,5),(rl,5),(ol,6),(ss,6),(lk,7),(sf,7)]
abbrev Of:=[(wq,5),(mb,5),(53448278065,7)]
abbrev Og:=[(vf,7),(lw,6),(ad5,9),(gp,9),(ik,9),(wv,7)]
abbrev Oh:=[(af8,7),(gp,9),(lv,5),(rl,5),(ik,9),(lw,6),(mo,6)]
abbrev Oi:=[(ix,10)]
abbrev Oj:=[(ae1,9),(rk,5),(km,6),(pc,7),(af1,4),(lr,5),(ae8,4),(ik,9),(s4,5),(s6,7),(ad5,9)]
abbrev Ok:=[(jh,6)]
abbrev Ol:=[(pc,7),(s6,7)]
abbrev Om:List (ℕ×ℕ):=[]
abbrev On:=[(kk,6),(th,6),(mw,6),(lw,6),(jh,6),(mo,6),(vv,5),(wc,5),(rk,5),(ik,9),(ow,7),(gp,8),(wm,5),(wo,5),(St,5),(af8,7),(vr,7)]
abbrev Oo:=da
abbrev Op:=[(mn,5),(ny,5),(mz,5),(mg,5),(ko,5),(oq,5),(vw,5),(mx,5),(ww,5),(170393610,5),(nz,5),(10905190410,5)]
abbrev Oq:=[(oo,8)]
abbrev Os:=da
abbrev Ot:=[(mz,5),(mg,5),(ko,5),(vw,5),(ww,5),(mn,5),(rv,7),(rt,7),(uy,7)]
abbrev Ou:=[(pg,9)]
abbrev Ov:=[(iz,7),(ir,6),(kd,7),(vx,8),(oe,8)]
abbrev Ow:=[(s4,5)]
abbrev Ox:=[(kd,7)]
abbrev Oy:=[(kd,7)]
abbrev Oz:=[(vx,8),(jl,5),(it,5),(jt,8),(la,8),(uc,5)]
abbrev Pa:=[(iw,7),(vh,5),(ac9,5),(rl,5),(vi,5)]
abbrev Pb:=[(la,9)]
abbrev Pc:=[(iz,6),(ir,6),(kj,5),(jl,5),(vx,8),(kd,7)]
abbrev Pd:=[(kl,11),(gh,11),(kx,11),(fo,11),(ia,10),(gz,10)]
abbrev Pe:=[(ww,5),(jr,8),(mw,7),(mo,7),(lw,7),(153391680,6),(ad7,7)]
abbrev Pf:=[(ic,8)]
abbrev Pg:=[(24702185472,9)]
abbrev Ph:=[(rf,8)]
abbrev Pi:=[(rf,8)]
abbrev Pj:=[(ki,8)]
abbrev Pk:=[(iv,7),(aa2,5),(aa1,5),(kt,5),(aa3,5),(ok,5),(20406153235,7)]
abbrev Pl:=[(54525955250,9)]
abbrev Pm:=[(973082298,9)]
abbrev Pn:=da
abbrev Po:=[(54525952050,8)]
abbrev Pp:=[(ic,6),(jq,7),(iw,6),(mr,5),(pr,5),(mn,5),(ad8,5)]
abbrev Pq:=[(gz,10)]
abbrev Pr:=[(gz,10)]
abbrev Ps:=[(ib,9),(fo,11),(gh,11),(kl,11),(kx,11),(ia,10),(iz,7),(jp,10),(ft,10),(fz,10),(766774125,9),(ie,9),(65431392060,11),(65447120640,11),(jv,9),(vk,9)]
abbrev Pt:=[(vg,9)]
abbrev Pu:=[(so,10)]
abbrev Pv:=[(ms,5),(wd,7),(5506368,5),(mq,8),(374867350,8)]
abbrev Pw:=[(56922430784,10)]
abbrev Px:=[(iv,6),(lh,8),(kc,8),(nm,8),(it,5),(zi,8),(ok,5)]
abbrev Py:=[(il,7),(jl,5),(ir,6),(uc,5),(939757056,6)]
abbrev Pz:=[(lh,8),(ut,6),(ok,5),(kc,8),(nm,8),(lr,5),(aa1,5),(it,5),(so,9)]
abbrev Qa:=[(iz,6),(47982840576,5)]
abbrev Qb:=[(ab7,8),(po,6),(jt,7),(30072112896,4),(rp,6),(xd,6)]
abbrev Qc:List (ℕ×ℕ):=[]
abbrev Qd:=[(rp,6)]
abbrev Qe:=[(kn,8),(nd,9),(s2,8),(yg,5),(nh,8)]
abbrev Qf:=[(kn,9)]
abbrev Qg:=[(mf,10)]
abbrev Qh:=[(wz,4),(yr,4),(sc,4)]
abbrev Qi:=[(54525955200,6),(oj,8),(xl,6),(zk,6),(sc,4),(yr,4),(wz,4),(uv,4),(ye,7)]
abbrev Qj:=[(nd,10)]
abbrev Qk:=[(mb,5),(rs,5),(ul,4)]
abbrev Ql:=[(kh,8),(rs,5),(mb,5),(kn,8),(ul,4),(15032386432,4),(23991418880,4),(jt,8)]
abbrev Qm:=[(xb,10)]
abbrev Qn:=[(ab7,8),(nh,8),(po,6),(kn,8),(s2,8),(rp,6),(xt,6)]
abbrev Qo:=[(me,11),(gh,11),(kx,11),(tx,11),(yc,10)]
abbrev Qp:=[(wc,5),(rk,5),(vv,5),(pc,7),(ae6,7),(jk,8),(s6,7)]
abbrev Qq:=[(rx,8),(lc,8),(zn,6),(rp,6),(ug,6),(nj,8),(oz,8),(ps,9),(jv,9),(jb,9),(ie,9)]
abbrev Qr:=[(wl,8),(jt,7),(su,6),(yx,9),(lf,8),(ow,8),(lc,8),(nm,8),(nd,9)]
abbrev Qs:=[(zv,6),(su,6),(jk,8),(aa6,6)]
abbrev Qt:=[(wl,8),(su,6),(kn,8),(jk,8),(lh,8),(lf,8),(zu,9),(mf,9)]
abbrev Qu:=db
abbrev Qv:=db
abbrev Qw:=db
abbrev Qx:=[(vt,9)]
abbrev Qy:=[(oi,8),(pa,6),(pd,6),(wu,6),(ag3,5),(ms,5),(jk,8)]
abbrev Qz:=[(fo,11),(kl,11),(me,11),(gc,11),(ni,11),(jz,11),(mv,10)]
abbrev Ra:=[(jz,11),(ni,11),(me,11),(gc,11),(tx,11),(kx,11),(ou,8)]
abbrev Rb:=da
abbrev Rc:=da
abbrev Rd:=[(iw,7),(ic,7)]
abbrev Re:=[(ky,7),(kf,7),(ij,7),(rq,8),(uw,5),(562300992,5),(ag1,5),(af7,5),(jh,7),(ld,9),(51118272,5),(ab1,5)]
abbrev Rf:=[(kx,11),(kl,11),(gc,11),(rz,8),(mv,10),(gn,10),(tx,11),(me,11),(iu,11),(jz,11),(ni,11),(ux,9)]
abbrev Rg:=[(iv,7),(ji,7),(rf,8),(ag0,8),(ki,8)]
abbrev Rh:=[(xj,11)]
abbrev Ri:=[(869010675,11)]
abbrev Rj:=[(ja,11)]
abbrev Rk:=[(ky,8),(mu,8),(jh,8),(os,8),(kf,8),(ij,8),(ia,10)]
abbrev Rl:=[(ja,11)]
abbrev Rm:=[(ld,9),(ag1,5),(ab4,5),(af7,5),(jh,7),(kf,7),(ij,7),(ky,7),(mu,7),(os,7),(rz,9),(rq,7),(54760836339,7),(ve,7),(ae4,9),(ia,10)]
abbrev Rn:=[(ia,10),(jw,10)]
abbrev Ro:=[(ia,10),(ft,10)]
abbrev Rp:=[(ld,9),(ft,10)]
abbrev Rq:=[(ib,9),(ia,10)]
abbrev Rr:=[(gn,10)]
abbrev Rs:=[(gc,11),(xe,11)]
abbrev Rt:=[(ld,9)]
abbrev Ru:=[(ft,10)]
abbrev Rv:=[(ft,10)]
abbrev Rw:=[(ia,10)]
abbrev Rx:=[(ia,10)]
abbrev Ry:=[(os,7)]
abbrev Rz:=[(7079643,8),(jh,7)]
abbrev Sa:=[(mo,6),(jr,6),(oo,6),(lv,5),(s3,7),(vw,5)]
abbrev Sb:=[(os,6),(jq,6),(wr,6),(nt,8)]
abbrev Sc:=[(jh,7)]
abbrev Sd:=[(jq,7)]
abbrev Se:=[(s3,8)]
abbrev Sf:=[(jq,7)]
abbrev Sg:=[(mo,6),(jq,6),(os,6),(jh,6),(vn,7)]
abbrev Sh:=[(lx,7),(ji,7),(mh,7)]
abbrev Si:=[(jb,9),(jv,9)]
abbrev Sj:=[(ps,9),(jb,9)]
abbrev Sk:=[(ie,9)]
abbrev Sl:=[(rx,8)]
abbrev Sm:=[(ie,9)]
abbrev Sn:=[(jv,9)]
abbrev So:=[(lx,6),(ji,6),(yf,6),(ty,5),(uh,5),(vs,5),(ie,8)]
abbrev Sp:=[(jr,6),(pa,6),(rj,7),(vq,7),(pd,6)]
abbrev Sq:=[(ic,7)]
abbrev Sr:=[(vt,8),(119275975,8)]
abbrev Ss:=[(rj,8)]
abbrev Su:=[(oi,8)]
abbrev Sv:=[(vq,8)]
abbrev Sw:=[(wd,6),(s9,6),(vu,6),(ol,6),(ae7,5)]
abbrev Sx:=[(pk,8),(iw,6),(jq,6),(mo,6),(mu,6),(os,6),(ic,6),(iz,6),(ij,6),(gv,9),(kf,6),(tu,9),(gc,10),(xg,7),(uj,5),(gn,9),(xx,5),(lk,7),(ua,5),(s5,5)]
abbrev Sy:=[(ng,12),(kx,11),(kl,11),(ft,10),(5059795,9),(xn,9),(nt,9),(ld,9),(jp,10),(kg,10)]
abbrev Sz:=[(mz,5)]
abbrev Ta:=[(mi,5)]
abbrev Tb:=[(31146233856,7),(xu,7),(61218459648,7)]
abbrev Tc:=[(mw,6),(rf,8),(np,8),(13312050,6),(vz,5),(ob,7),(37590284515,9),(tz,7)]
abbrev Td:=[(iu,12)]
abbrev Te:=[(jf,11)]
abbrev Tf:=[(jz,12)]
abbrev Tg:=[(ux,11)]
abbrev Th:=[(ab2,12)]
abbrev Ti:=[(iu,12)]
abbrev Tj:=[(gw,12)]
abbrev Tk:=[(ab3,6),(vz,5),(1864135,7),(lr,5),(13578291,7),(5324820,5),(tg,7),(jw,10),(iv,7),(th,6),(mw,6),(mv,9),(jl,5),(pn,5),(it,5),(ke,7),(kc,9),(jf,10),(gf,10),(sp,9),(xk,9)]
abbrev Tl:=[(ku,9),(lc,9),(jg,11),(fr,10),(gw,11),(gy,11),(yy,8)]
abbrev Tm:=[(gf,11)]
abbrev Tn:=[(64340865083,12)]
abbrev To:=[(ph,11)]
abbrev Tp:=[(nf,11)]
abbrev Tq:=[(md,5),(pm,5),(52626395136,8),(np,8),(ft,10),(pp,7),(13578291,7),(44722196480,7),(ob,7),(ir,7)]
abbrev Tr:=[(ft,10),(ia,10),(jw,10),(ir,8),(52357496832,5),(ub,5),(xo,5),(pv,5),(35995779072,5),(mg,5),(xy,5),(pr,5),(36507361314,5),(sd,5),(ko,5),(ny,5),(md,5),(pm,5),(xm,5),(pn,5),(rr,5),(nz,5),(xp,5),(pl,5)]
abbrev Ts:=[(xo,5),(ia,10),(ir,7),(ft,10),(pr,5),(xm,5),(md,5),(rr,5),(mg,5),(ub,5),(ko,5),(pl,5),(xy,5),(jw,10),(37580963875,5),(37590138880,5),(tv,5),(tw,5),(ph,10),(nf,10)]
abbrev Tt:=[(gu,13)]
abbrev Tu:=[(241338,7),(iw,7),(rh,6)]
abbrev Tv:=[(ic,7)]
abbrev Tw:=[(ju,9),(ts,7),(ir,6),(fr,9),(nr,9)]
abbrev Tx:=[(ma,9)]
abbrev Ty:=[(ic,8)]
abbrev Tz:=[(ir,7),(xv,7),(ab6,7),(kd,6),(ke,7)]
abbrev Ua:=[(ju,10)]
abbrev Ub:=[(ic,7),(jt,7),(ir,6),(fr,9),(lv,5),(ac9,5),(ts,7),(oe,6)]
abbrev Uc:=[(ib,9),(wv,7),(ft,10),(kg,10),(iw,7),(ic,7),(698784320,7),(pp,7),(jp,10)]
abbrev Ud:=[(kl,11),(jf,10),(gh,11),(kx,11),(fo,11),(kg,10),(pf,9),(ju,9),(gr,11),(ue,12),(67662508095,12),(ir,6),(rh,6),(wv,7)]
abbrev Ue:=[(nq,11),(nl,10),(rx,8),(gh,11),(fo,11),(fz,10),(fw,11),(jg,11),(iy,11),(gw,11),(gy,11),(ku,9)]
abbrev Uf:=[(ft,10),(ad4,10),(fo,11),(oz,9),(nj,9),(ud,9),(oi,9),(gf,10),(jf,10)]
abbrev Ug:=[(gh,11),(kl,11),(fo,11),(kx,11),(ia,10),(jw,10),(kd,7),(kc,9),(mv,10),(gf,10),(pk,9),(sp,9),(gr,11),(tq,11),(ja,9),(ix,9),(ju,9)]
abbrev Uh:=[(yx,9)]
abbrev Ui:=[(tu,9)]
abbrev Uj:=[(kh,8),(nj,8)]
abbrev Uk:=[(gn,9)]
abbrev Ul:=[(ic,7),(gp,9)]
abbrev Um:=[(lf,8)]
abbrev Un:=[(xr,9),(gp,9)]
abbrev Uo:=[(rg,9),(ns,9)]
abbrev Up:=[(ij,7),(gp,9)]
abbrev Uq:=[(ij,7)]
abbrev Ur:=[(vz,5)]
abbrev Us:=[(62277267130,9),(53700403250,7),(60144455168,7),(af9,7)]
abbrev Ut:=[(51266908160,10)]
abbrev Uu:=[(gp,9)]
abbrev Uv:=[(ic,6),(lg,5),(yh,5),(ij,6),(45097331328,4),(pu,4),(rk,5),(rg,8),(ln,7),(tg,7),(pc,7),(xv,7)]
abbrev Uw:=[(mj,6),(zp,4),(aa7,5),(s5,5),(zq,4),(sq,7)]
abbrev Lj:=[(lh,7),(ns,8),(ij,6),(rg,8),(gp,8),(nr,8)]
abbrev Lk:=[(vu,6),(mh,6),(mw,6),(jh,6),(ky,6),(ij,6),(kf,6),(yf,6),(lx,6),(ke,6),(ir,6),(ic,6),(af8,7),(57797726208,7),(xg,7),(1864135,7),(5592405,7),(vq,7),(rj,7),(iy,10),(ni,10),(57811623232,10),(ae2,9),(gv,9),(tu,9),(58888249398,9),(fz,9),(gn,9),(mv,9),(gc,10),(iu,10),(nq,10),(ga,11),(66588503998,11),(kx,11),(kl,11),(gh,11),(fo,11),(ng,12),(fv,12),(nl,9),(uj,5),(uh,5),(47982837804,5),(yh,5),(22548665664,5),(xx,5),(738200364,5),(738380544,5),(og,5),(zp,4),(wm,5),(sx,4),(117440967,5),(886259712,5),(ty,5),(5506389,5),(60129775104,5),(wc,5),(lp,5),(pu,4),(uk,4),(fw,10),(ik,9),(uq,8),(nr,8),(lg,5),(ua,5),(ks,5),(wo,5),(kz,10)]
lemma b4:(((((((((((V (Z 0x71229411765e1e0063) mr mi dd dl)&&(V (Z ac1) ms mr dc dd))&&((V (Z 0x681642207) ms ms df dc)&&(V (Z 0x7807838120957d805b) ov oq dc dl)))&&((V (Z 0x30040138289f) kt ov dc dc)&&(V (Z 0x3cc44e85e8e0) tw kt dg dc)))&&((V (Z 0x34f7e1) rr tw dg dg)&&(V (Z 0x64d710751) pl rr dg dg)))&&(((((V (Z 0x6dc862) ko pl dg dg)&&(V (Z 0x7d98db85d) ko ko de dg))&&((V (Z 0x61979f) mg ko de de)&&(V (Z 0x7585de5614a3) mz mg de de)))&&((V (Z 0x2d2255197758) ad2 mz de de)&&(V (Z 0x1cb65d) pb ad2 de de)))&&((V (Z 0x60470c9) vw pb de de)&&(V (Z 0x140758) mn vw de de))))&&(((((V (Z 0x58c5ce4902922d4196) ab4 aa2 dk dd)&&(V (Z 0x74670a6cb8d2896857) tv ab4 dg dk))&&((V (Z 0x1db2dc19d4e15e24a3) af7 tv dk dg)&&(V (Z 0x2466d2653757) vh af7 de dk)))&&((V (Z 0x18928b4d949b59d) ag1 vh dk de)&&(V (Z 0x64604a6d22530d6) ae9 ag1 di dk)))&&((dp.all (fun a=>de.contains a))&&(dp.all (fun a=>di.contains a)))))&&(((((V (Z 0x6816436055074c948b09969b01d) s9 iw dz dp)&&(V (Z 0x8c18437c52c7759) ic iw dp dp))&&((V (Z 0x70764968b11905b09d59f4e1523) lx ic dz dp)&&(V (Z 0x4d951a) ag3 ms dc dc)))&&((V (Z 0xc055e4df520) ag2 ov dc dc)&&(V (Z 0x89829a7de1e0662) uv sr dw dr)))&&((V (Z 0x2ca7d98dc762) sc uv dw dw)&&(V (Z 0x50720b55925d5df223) 11537152 sc ea dw))))&&((((((((ea.all (fun a=>dc.contains a))&&(V (Z 0x4013823433c57076886496cb8938147d5857) 32715694080 12061614 dr ea))&&((V (Z 0x30d61979f) yy 32715694080 dr dr)&&(V (Z 0x34f19821a1db29c7e1) zi yy dr dr)))&&((V (Z 0x8864077087cc64e85e3df6e0262) il zi dp dr)&&(V (Z 0x6c774970a3cd44f7592db0df161122) ou il ei dp)))&&((V (Z 0x14374970a6cb44f) ou ou dp ei)&&(V (Z 0x318460518970b60f71075105b1dc65d) ve ou dz dp)))&&(((((V (Z 0x318460508920a68b60f69075105b1dc65d) 654313959 ou dz dp)&&(V (Z 0x8d2814896758) mb wq dd dd))&&((V (Z 0x81c39d423) kj mb dm dd)&&(V (Z 0x24e6d029a1e0662) lv kj df dm)))&&((V (Z 0x6c764970a) lv lv de df)&&(V (Z 0x20a69c35f3a2) wz uv dw dw)))&&((V (Z 0x6c77080cd10e3d941a) 402751512 wz dp dw)&&(V (Z 0x6433453dd) wy mn di de))))&&(((((V (Z 0x1c1243) 167813760 wy di di)&&(V (Z 0x88970b8db) iz iz di dg))&&((V (Z 0x1cb65d0e1122063) jq iz di di)&&(V (Z 0x8c18438842c744d759) la wn dp dp)))&&((V (Z 0x8920a50b10f21059105b1dc4dd0211a24a3) 6030807 la dz dp)&&(V (Z 0x5954d771b65d) wt mz dd de)))&&((V (Z 0x31835941c) aa3 wt dd dd)&&(V (Z 0x8c14d00f050692753615656) 654311463 aa0 df dd))))&&(((((V (Z 0x10c08e00f050712694615656) 385875991 7720960 df dd)&&(V (Z 0x8c14d10f0505125d35955d6) 14155830 aa0 df dd))&&((V (Z 0x6001846056461ca04b75805c) vj sx dz ei)&&(V (Z 0x401382287893814) it ag3 dc dc)))&&((V (Z 0x5205a2) lr it dc dc)&&(V (Z 0x28858e510) lr lr dd dc)))&&((V (Z 0x68870a814896) kj lr dd dd)&&(V (Z 0x8e10f05021a29b1dc5205a14e2) 5768598 sg df dd)))))&&((((((((V (Z 0x48160378555985d) mx mn di de)&&(V (Z 0x1e0e1) oq mx di di))&&((V (Z 0x6006434d505b) 51118083 oq dq di)&&(V (Z 0x20a69c) rl lv de de)))&&((V (Z 0x70728810971a05b) mr rl dq de)&&(dz.all (fun a=>df.contains a))))&&((dz.all (fun a=>dq.contains a))&&(V (Z 0x3004013824443452872ca5935d679889981a8dc7dd) gw ac6 dv dz)))&&(((((V (Z td) me gw dp dv)&&(i2 me 11 14 dp))&&((V (Z 0x5c45852ca8dc89d) 51552193536 wk dy ei)&&(V (Z 0x2c874e7108d4896) uc lr dd dd)))&&((V (Z 0x41c45d) jl uc dd dd)&&(V (Z 0x20b391823) it jl dd dd)))&&((dy.all (fun a=>dd.contains a))&&(V (Z 0x68a80b24e6d08511d46567d7762) kn nn ds dy))))&&(((((V (Z 0x20a4cd54f51069c) pa nx dc dd)&&(V (Z 0x7d3814855) zv pa dc dc))&&((V (Z 0x1894d951a49b7a1) aa6 zv dc dc)&&(V (Z 0x61e65f6a0) pd aa6 dc dc)))&&((V (Z 0x28759379889981a) ut pd dc dc)&&(V (Z 0x7868088ca5d661e6a0762) ug ut dc dc)))&&((V (Z 0x60668870a) zn ut dc dc)&&(V (Z 0x35941c) vz mr dd dd))))&&(((((V (Z 0x6c184468780a74d8d0) rs vz dm dd)&&(V (Z 0x71b8a1) mb rs dm dm))&&((V (Z 0x51a49b5dd7a1) mi rs dm dm)&&(dr.all (fun a=>dc.contains a))))&&((dr.all (fun a=>dm.contains a))&&(V (Z 0x5d655779881a8dc85d8626e3) lf lc ds dr)))&&((V (Z 0x4d765d19e2202611e3) jk lf ds ds)&&(V (Z 0x6d269475755885e) po ug dc dc)))))&&((((((((V (Z 0x81485579761d4a3) su po dc dc)&&(V (Z 0x19e220261) wu su dc dc))&&((V (Z 0x18928b49b59d621723) 289670208 uf a4 a4)&&(V (Z 0x60668864970a4d51db) mq ow dc dc)))&&((V (Z 0x2ca5d67987d981a8dc) lh mq dc dc)&&(V (Z 0x2466d265369475785e) kn lh dc dc)))&&((V (Z 0x55355625921a1dc85f862) 15036056448 ur dc dc)&&(V (Z 0x8c78087c97536946555df6a0761) yd 15036056448 dc dc)))&&(((((V (Z 0x61369465619921a1dc79f7a2) 7633633728 ur dc dc)&&(V (Z 0x24628755859951a5dd85e89f) xd ya dc dc))&&((V (Z F2) xt xd dc dc)&&(V (Z 0x18965369461575749b7a1) xz mf dc dc)))&&((ds.all (fun a=>dc.contains a))&&(i2 jg 11 14 ds)))&&((V (Z 0x780843) mx oq dl dl)&&(dt.all (fun a=>de.contains a)))))&&(((((dt.all (fun a=>dl.contains a))&&(V (Z 0x4d765d19e2611e3) jr nv dt dt))&&((V (Z 0x5c64875492d25d3758759) ad0 jr dn dt)&&(V (Z 0x6066c7649) pb pb df de)))&&((V (Z 0x4c6649558) wx pb dj df)&&(V (Z vc) 681576960 wx dj dj)))&&((V (Z 0x1cb4d765d) jr ad0 dn dn)&&(V (Z 0x78c88e810) kt kt dd dc))))&&(((((V (Z 0x10c08e05071269465689e7e2) mj iv df dd)&&(V (Z 0x44d951a49c7a2) ji mj df df))&&((V (Z 0x7c04c2812) ji ji dq df)&&(V (Z 0x4811821d411e59f2a0) os ji dk dq)))&&((V (Z 0x1442ca5d6) mu os dk dk)&&(V (Z 0xc02466d2653757) iw mu de dk)))&&((V (Z 0x31841c45d) ab3 ky a4 a4)&&(V (Z 0x1ca00c0501514d6) mu ab3 a4 a4)))))=true:=by decide +kernel
abbrev q4D:=E (H (G b4))
abbrev q4G:=H b4
abbrev q4I:=O (G (H (E b4)))
abbrev q4J:=N (F (E q4G))
abbrev q4U:=E b4
abbrev oY:=F b4
abbrev pH:=G b4
abbrev pS:=O (E (F q4G))
abbrev pV:=G q4G
abbrev pW:=O (H (E q4G))
abbrev pX:=F q4U
abbrev qA:=N q4D
abbrev rF:=O q4D
abbrev rN:=H q4G
abbrev rO:=G q4U
abbrev rP:=E q4U
abbrev sQ:=G oY
abbrev sR:=N (H pV)
abbrev tC:=F q4G
abbrev tD:=H q4U
abbrev tG:=G pH
abbrev tH:=F pH
abbrev tI:=E pH
abbrev tJ:=F oY
abbrev tL:=H oY
abbrev tM:=E oY
abbrev uY:=E q4G
abbrev vC:=O (H pX)
abbrev vD:=N (E pX)
abbrev vR:=H pH
abbrev vY:=O (E pV)
lemma b7:(((((((((((dn.all (fun a=>de.contains a))&&(dn.all (fun a=>dj.contains a)))&&((V (Z ta) kg jp dn dn)&&(V (Z 0x6066c764970b5535970180d905b11d31e3df361423) vm kg el dn)))&&((i2 vm 10 14 el)&&(V (Z 0x8650738980b0523557d711859941b89d15e461) jf kg eb dn)))&&((V (Z 0x6427c434574e8d00d36d48563d7720) nf jf ey eb)&&(i2 nf 10 14 ey)))&&(((((V (Z 0x4c04815431d2193255658) jr oo de de)&&(V (Z 0x5466c7613) jr jr dj de))&&((V (Z 0x10670758905265365501801905b) wr jr dd dj)&&(V (Z 0x60070164459389f) lm lm df dd)))&&((V (Z 0x7808017c2) ov ov df dc)&&(V (Z 0x44c8d28148965de) ke iv dd dd)))&&((V (Z 0x5d331845941c) s8 wt dd dd)&&(V (Z 0x38c512) 13844480 s8 dd dd))))&&(((((V (Z 0x44c8d2896797) md s8 dd dd)&&(V (Z 0xcc24e6d08510521d46567d715e2e0762) ib kc di dd))&&((V (Z 0x6c184568708980b7dd) ud ib df di)&&(V (Z 0x561d4df5205614a3) oi ud df df)))&&((V (Z 0x10359571b) oz oi df df)&&(V (Z 0x34c7de) ok kt dc dc)))&&((V (Z 0x88d7ce81011f0600a2) zm ok df dc)&&(V (Z sw) ix jb dk df))))&&(((((V (Z tn) kq ix dq dk)&&(ek.all (fun a=>dq.contains a)))&&((V (Z 0x21a29c) it kj dm dm)&&(V (Z 0x2882ca88e8d08e0462) jl it dh dm)))&&((V (Z 0x1cb351122063) vz jl dh dh)&&(V (Z 0x50158420738d) lr vz dh dh)))&&((V (Z 0x68870a) s4 lr dh dh)&&(V (Z 0x10308400558950a48b88f81079151b21c19d) zo ou dy dp))))&&((((((((V (Z 0x4c064234458670840a51269439655e6e03e2) vl zo dv dy)&&(V (Z 0x5402423c458628840a5124143964de1e0362) vf zo dv dy))&&((dv.all (fun a=>dh.contains a))&&(dv.all (fun a=>dd.contains a))))&&((V (Z 0x2887cd88e84f8107d381485589671a) fr ik dr dv)&&(V (Z 0x2887cd88e84f81071a) fr fr dv dr)))&&((V (Z 0x7c604704834984c0cd0ce8120930540d589811929a41b) jn gp dy ds)&&(V (Z 0x4c05015c57c68078cb512093) mh mu a4 a4)))&&(((((V (Z 0x57d38147974a3) ji mh a4 a4)&&(V (Z 0x61e65f6a0) s9 ji a4 a4))&&((V (Z 0x100712653694598) lx s9 a4 a4)&&(V (Z 0xc45566dc) vu lx a4 a4)))&&((V (Z 0x1023534143d571a) rh vu a4 a4)&&(V (Z 0x8c184388444d759) ir rh a4 a4)))&&((V (Z 0x31161d5615a24a3) lw ir a4 a4)&&(V (Z 0x1cb3514d7) mw ab3 a4 a4))))&&(((((V (Z 0x18e78f6112da8db2a08a1723) ua lg a4 a4)&&(V (Z 0x1cb65d01e122063) s5 ua a4 a4))&&((V (Z 0x8406c12448867077d8) ks s5 a4 a4)&&(V (Z 0x80738968a89941b361) zj ks a4 a4)))&&((V (Z 0x3cd25921a29c55f5205a2) St zj a4 a4)&&(V (Z 0x68864970a34f4d5) wo St a4 a4)))&&((V (Z 0xd60e490113714099) vs wo a4 a4)&&(V (Z 0xc45566dc) ae7 vs a4 a4))))&&(((((V (Z 0x3003823c3) vv ae7 a4 a4)&&(V (Z 0x34f4d519821a1db) wc vv a4 a4))&&((V (Z 0x2463cc6d2653694) rk wc a4 a4)&&(V (Z 0x60c64d751) 38168168640 pu a4 a4)))&&((V (Z 0x2c775901e15f063) vj 38168168640 a4 a4)&&(V (Z 0x1802812456067076cb1190dd) ad9 vj a4 a4)))&&((V (Z 0x3003c338420a69c) ae8 ad9 a4 a4)&&(V (Z 0x60668864934f1db) af1 ae8 a4 a4)))))&&((((((((V (Z 0x4c648750834c7d879981a) aa5 af1 a4 a4)&&(V (Z 0x84c7cd88e6d26537143de420) um aa5 a4 a4))&&((V (Z 0x7cd84f81069c3a2) 15267323904 um a4 a4)&&(V (Z 0x34c3cd1d22532147de85f) 15032443776 aa5 a4 a4)))&&((V (Z 0x80738984d89929a41b) jo ln de dh)&&(V (Z vb) vf jo de de)))&&((V (Z 0x3cd2591db29c85f) uo um a4 a4)&&(V (Z 0x4df5615a2) 6923904 uo a4 a4)))&&(((((V (Z 0x2887cd88e84f71a420) il ln dm dh)&&(V (Z 0x48754950a78d84f81061969c01f0e10a2) 14180155405 il dq dm))&&((V (Z 0x4c05825431d229425565871a35e4203e1) ad7 14180155405 dl dq)&&(V (Z 0x20a7cd84f81069c3a2) ln il a4 a4)))&&((V (Z 0x40770858964e4cf51b4df520561) vl ln a4 a4)&&(V (Z 0x80738968a89941b361) oj kh a4 a4)))&&((V (Z 0x6c768870a3cd25985f) oe oj a4 a4)&&(V (Z 0x5205615a2) 477218560 oe a4 a4))))&&(((((V (Z 0x20a4cd54f510396) 3728256 6923904 a4 a4)&&(de.all (fun a=>a==fd||dt.contains a)))&&(([fd].all (fun r=>(fd::[]).contains r))&&(V (Z 0x40770858964e4cf6d4) ik ik dl de)))&&((V (Z 0x40770888964e7cf7d36d485589681b) fr ik de dl)&&(V (Z 0x80738968a84d6d0899) fr fr dh de)))&&((V (Z 0x80738968a84d6d0899) fr fr di dd)&&(V (Z 0x40770888964e7cf81b) fr fr dj dd))))&&(((((V (Z 0x2884cd58e54f51071a) s2 km dc dd)&&(V (Z 0x7d3814855896) kh s2 dc dc))&&((ee.all (fun a=>dm.contains a))&&(ee.all (fun a=>de.contains a))))&&((dm.all (fun a=>a==fh||ee.contains a))&&([4032,fl,fa,ff,fh].all (fun r=>(fh::[4032,fl,fa,ff]).contains r))))&&((dm.all (fun a=>a==ff||dr.contains a))&&([4032,fl,fa,ff].all (fun r=>(ff::[4032,fl,fa]).contains r))))))&&((((((((V (Z 0x814855896) og St a4 a4)&&(a4.all (fun a=>a==fm||dd.contains a)))&&(([4032,fl,fa,fe,ff,fm].all (fun r=>(fm::[4032,fl,fa,fe,ff]).contains r))&&(a4.all (fun a=>a==ff||dc.contains a))))&&(([4032,fl,fa,fe,ff].all (fun r=>(ff::[4032,fl,fa,fe]).contains r))&&(a4.all (fun a=>a==fe||dm.contains a))))&&(([4032,fl,fa,fe].all (fun r=>(fe::[4032,fl,fa]).contains r))&&(a4.all (fun a=>a==4032||dj.contains a))))&&((((([4032,fl,fa].all (fun r=>(4032::[fl,fa]).contains r))&&(a4.all (fun a=>a==fa||di.contains a)))&&(([fl,fa].all (fun r=>(fa::[fl]).contains r))&&(a4.all (fun a=>a==fl||dh.contains a))))&&(([fl].all (fun r=>(fl::[]).contains r))&&(V (Z vb) ik fr a4 a4)))&&((V (Z 0x20a1cb69c65d0e10a2063) ol iz df dg)&&(V (Z 0x40138230370768860959951a49b) kk ol dd df))))&&(((((V (Z 0x19821a29c) th kk dd dd)&&(V (Z 0x18c24f290) mo lw a4 a4))&&((V (Z 0x1cb4d765d) jh ky a4 a4)&&(V (Z 0x4df5615a2) wm ks a4 a4)))&&((V (Z 0x24628755859949b) 6555200 pb dd df)&&(V (Z 0x8680738968a0cc84d6d00527d3814855656118899) gh fo di dd)))&&((es.all (fun a=>di.contains a))&&(V (Z 0x860471098127d389539835941b) ki jr eh dt))))&&(((((V (Z 0x808127d389639835941c) ki wr dd dd)&&(V (Z 0x8338f69b) 369188886 rh a4 a4))&&((V (Z 0x7d3814896) mj lx a4 a4)&&(V (Z 0x24628720b0cc10d09185e89f823) uk pu a4 a4)))&&((V (Z 0x7c28438841c8060) 27917289114 uk a4 a4)&&(dd.all (fun a=>a==fe||eh.contains a))))&&(([63,4032,fl,fa,fe].all (fun r=>(fe::[63,4032,fl,fa]).contains r))&&(dd.all (fun a=>a==fa||es.contains a))))))=true:=by decide +kernel
abbrev q4E:=E b7
abbrev q4N:=G (G (G b7))
abbrev q4Y:=H b7
abbrev q50:=F b7
abbrev pD:=G b7
abbrev pE:=G q4E
abbrev pF:=F q4E
abbrev qK:=O (H pF)
abbrev qQ:=H q4E
abbrev qR:=E q4E
abbrev qW:=N (F pE)
abbrev qY:=G q50
abbrev qZ:=H q4Y
abbrev rG:=E q4Y
abbrev rH:=N (G pF)
abbrev rQ:=O q4N
abbrev rR:=F q50
abbrev rS:=H q50
abbrev rT:=E q50
abbrev rU:=G q4Y
abbrev rV:=F q4Y
abbrev sS:=E pD
abbrev tP:=F pD
abbrev tR:=H pD
abbrev vF:=N (F pF)
abbrev vG:=N (E pE)
abbrev vH:=N (H pE)
abbrev vI:=N (G pE)
abbrev vJ:=O (E qQ)
abbrev vS:=G pD
abbrev vT:=N q4N
abbrev vZ:=N (G qZ)
abbrev wA:=O (E pE)
abbrev wD:=N (H qR)
lemma a9:((((((((((([63,4032,fl,fa].all (fun r=>(fa::[63,4032,fl]).contains r))&&(dd.all (fun a=>a==4032||dy.contains a)))&&(([63,4032,fl].all (fun r=>(4032::[63,fl]).contains r))&&(dd.all (fun a=>a==fl||dv.contains a))))&&(([63,fl].all (fun r=>(fl::[63]).contains r))&&(dd.all (fun a=>a==63||ek.contains a))))&&(([63].all (fun r=>(63::[]).contains r))&&(V (Z 0x48118230360450738968a54d6d05994df5205615a2) fo gh di dd)))&&(((((V (Z af5) fo fo dj di)&&(V (Z 0x7d981a) 6442451334 ms df df))&&((V (Z 0xc46dc862) ss mj df df)&&(V (Z 0x1ca1cb08e0501118147d68976a0662723) sq nn df dd)))&&((V (Z 0x1cb8558967d765d0e1122063) lk ro df dg)&&(V (Z 0x65d0e1122063) ad8 tv df dg)))&&((V (Z 0x64670a68b052116097) 369098774 ab4 df dk)&&(V (Z vb) ad3 od df df))))&&(((((V (Z 0x1022883534143d539671a) ad4 ad3 df df)&&(V (Z 0x48118230360450738968a54d6d0656) fo kl dl df))&&((V (Z 0x10228835f4203e1) 108186 lp dn dn)&&(V (Z 0x4013823c328789f) og lp dn dn)))&&((V (Z 0x20738d09f0600e1122) 124830 jo dn dn)&&(V (Z 0x28710d08e0cf05089f) sf jo dn dn)))&&((V (Z 0x48118230360450738968a54d6d04df520561662) gp jn eb dn)&&(dx.all (fun a=>dj.contains a)))))&&(((((ds.all (fun a=>di.contains a))&&(ea.all (fun a=>dl.contains a)))&&((V (Z ac1) ol jq a4 a4)&&(V (Z 0x31894d951a49b) wd ol a4 a4)))&&((V (Z 0x300401382287593) th wd a4 a4)&&(V (Z 0x60668870a) kk th a4 a4)))&&((dc.all (fun a=>a==fd||ea.contains a))&&([4032,fl,fd,fa].all (fun r=>(fd::[4032,fl,fa]).contains r)))))&&((((((((dc.all (fun a=>a==fa||ds.contains a))&&([4032,fl,fa].all (fun r=>(fa::[4032,fl]).contains r)))&&((dc.all (fun a=>a==4032||dx.contains a))&&([4032,fl].all (fun r=>(4032::[fl]).contains r))))&&((dc.all (fun a=>a==fl||eb.contains a))&&(V (Z 0x8420a7987d981c) aa7 s5 a4 a4)))&&((V (Z 0xc024685e) lp aa7 a4 a4)&&(V (Z 0x7d3814855) ss vu a4 a4)))&&(((((V (Z 0x28710d08e0cf05089f) sf jo de de)&&(V (Z 0x48118230360450738968a59941b4df5203615a2) ae1 od dh de))&&((V (Z 0x6066c768870a3cd553259) ad5 ae1 dh dh)&&(V (Z ac4) uy lm de dd)))&&((V (Z 0x1408d27d38557585de) rt uy de de)&&(V (Z 0x4815435c501361979f) rv rt de de)))&&((V (Z vd) 53448278065 rv dd de)&&(V (Z 0x3003823c43455564d76dc65d19e2202621e3) gp ie de dd))))&&(((((V (Z 0x1801c124331e35f3e1) wv uy de de)&&(em.all (fun a=>de.contains a)))&&((em.all (fun a=>dh.contains a))&&(V (Z 0x6c124470761f0211a2) vn lk a4 a4)))&&((V (Z ac1) rj vn a4 a4)&&(V (Z 0xc02465584d951a49b) vq rj a4 a4)))&&((V (Z 0x300401382343606707688649593595) vr vq a4 a4)&&(V (Z 0x3cd55319825921a29c) af8 vr a4 a4))))&&(((((de.all (fun a=>a==fa||dp.contains a))&&(de.all (fun a=>a==4032||dn.contains a)))&&((de.all (fun a=>a==fl||em.contains a))&&(V (Z af5) fo fo df de)))&&((V (Z 0x28871a35f4203e13a2) km kh a4 a4)&&(V (Z 0x18930f4d951a49b7a1) tg ln dh dh)))&&((V (Z 0x61e65f6a0) pc tg dh dh)&&(V (Z 0x6066c76883cd55361e25f6a0) s6 tg dh dh)))))&&((((((((V (Z 0x6066c768870a553259) ow mq a4 a4)&&([4032,fl,fd,fa,fg,fp,ff,fh,fm].all (fun r=>(fl::[4032,fd,fa,fg,fp,ff,fh,fm]).contains r)))&&((a4.all (fun a=>a==fg||dk.contains a))&&([4032,fd,fa,fg,fp,ff,fh,fm].all (fun r=>(fg::[4032,fd,fa,fp,ff,fh,fm]).contains r))))&&((a4.all (fun a=>a==fh||de.contains a))&&([4032,fd,fa,fp,ff,fh,fm].all (fun r=>(fh::[4032,fd,fa,fp,ff,fm]).contains r))))&&((a4.all (fun a=>a==fp||df.contains a))&&([4032,fd,fa,fp,ff,fm].all (fun r=>(fp::[4032,fd,fa,ff,fm]).contains r))))&&((((([4032,fd,fa,ff,fm].all (fun r=>(fm::[4032,fd,fa,ff]).contains r))&&([4032,fd,fa,ff].all (fun r=>(ff::[4032,fd,fa]).contains r)))&&((a4.all (fun a=>a==fd||dl.contains a))&&([4032,fd,fa].all (fun r=>(fd::[4032,fa]).contains r))))&&(([4032,fa].all (fun r=>(fa::[4032]).contains r))&&([4032].all (fun r=>(4032::[]).contains r))))&&((V (Z ac3) kx fo a4 a4)&&(V (Z 0x8638968a80b0cc6d08510521d43556567d711889d) gh kx a4 a4))))&&(((((V (Z vb) kl gh a4 a4)&&(V (Z 0x520d51576587de) ru nv eg dt))&&((V (Z 0x8d28557585de) ny mx di di)&&(V (Z 0x4d765d) ww mz de de)))&&((V (Z 0x4c0543052658) 170393610 oq di di)&&(V (Z 0x5d58db85d) ny ny dm di)))&&((V (Z 0xd5157) nz ny dm dm)&&(V (Z 0x1438db85d) nz nz di dm))))&&(((((V (Z 0x2c124314d24f759) vi wy di di)&&(V (Z 0x8437c51cb65d) 10905191040 vi di di))&&((V (Z 0x470c9) 10905190410 10905191040 di di)&&(V (Z 0x60470c9) oo jr dt dt)))&&((V (Z 0x1408d27d3855758) ru oo ee dt)&&(de.all (fun a=>a==fe||ee.contains a))))&&(([63,fd,fa,fe].all (fun r=>(fe::[63,fd,fa]).contains r))&&([63,fd,fa].all (fun r=>(fd::[63,fa]).contains r))))))&&(((((((([63,fa].all (fun r=>(fa::[63]).contains r))&&(de.all (fun a=>a==63||eg.contains a)))&&((V (Z vd) ia ft dd de)&&(V (Z 0x8c144374480738968a84d6d0899) pg wn dv dp)))&&((V (Z wi) kd kk dd dd)&&(V (Z 0x2c744d759) vx km dd dd)))&&((V (Z 0x40770888964e7cf81b) oj km dj dd)&&(V (Z 0x6c768870a3cd25985f) oe oj di dj)))&&(((((es.all (fun a=>dd.contains a))&&(V (Z 0x68a70b5105913a2523) s4 jl dc dd))&&((V (Z wi) kd kk ds ds)&&(V (Z 0x68a80b24e6d085189d) jt xi dy ds)))&&((V (Z 0x24e6d085129a89d2e0) la pg dy ds)&&(V (Z 0x2c7759) ac9 rl de de)))&&((V (Z 0x471496537557d98db) sd wx dq dj)&&(V (Z 0x2c12452590dd0df6e3) vi sd dj dq))))&&(((((V (Z 0x8c18828437c52c728875971a) ma vg dn dn)&&(V (Z 0x40788970b4598db3df) la ma eh dn))&&((V (Z 0x8c18438842c7759) iz jq a4 a4)&&(V (Z 0x18e49029435e1e04e2) mw iv dl dd)))&&((V (Z 0x6066c770a3cd553) lw mw dl dl)&&(V (Z 0x18c24f290) mo lw dl dl)))&&((V (Z 0x60c60d18f4906d2193255256) 153391680 aa0 dl dd)&&(V (Z 0x4c648754950a7cc78d84f8100520130d509665869c) ku ix eg dt))))&&(((((V (Z 0x7804811826038d25d32d475589859929a71b7de5df1e05a1) ja ku ev eg)&&(i2 ja 10 14 ev))&&((V (Z 0x7c03434c58d245589811941b59d321) jw ft dh de)&&(V (Z ac2) ia jw di dh)))&&((V (Z 0x4c648758950b35831941b39d7de8a1823) 24702185472 xw dv dp)&&(V (Z 0x41235545711805b15d89e7e1) np nv du dt)))&&((V (Z 0x85391823) ki np du du)&&(V (Z 0x4df5205a2) ag0 ki du du)))))=true:=by decide +kernel
abbrev q4F:=F a9
abbrev q4H:=H a9
abbrev q4K:=N (G (H q4F))
abbrev q4L:=G a9
abbrev q4S:=E a9
abbrev pM:=F q4H
abbrev pO:=G q4F
abbrev pP:=G q4H
abbrev pT:=G q4L
abbrev pY:=N (E (H q4L))
abbrev qD:=E q4F
abbrev qL:=F q4S
abbrev qS:=E q4L
abbrev qT:=E q4H
abbrev rA:=H q4F
abbrev rB:=G q4S
abbrev rI:=O (F pM)
abbrev rW:=F q4L
abbrev rX:=F q4F
abbrev rY:=H q4H
abbrev rZ:=H q4S
abbrev sA:=E q4S
abbrev sT:=O (E pT)
abbrev sU:=N (H pM)
abbrev sV:=O (F pP)
abbrev sX:=O (G qL)
abbrev tE:=H q4L
abbrev tV:=F pO
abbrev vK:=O (F rA)
abbrev vL:=O (G qD)
abbrev vM:=O (E pP)
abbrev vN:=O (H pP)
abbrev vU:=G pO
abbrev wC:=N (F pT)
abbrev wE:=O (E qS)
abbrev wF:=O (H pM)
abbrev wG:=N (F pM)
abbrev wI:=N (H qT)
lemma c4:(((((((((((V (Z 0x230e494) rf ag0 du du)&&(V (Z 0x300401344593) rf rf ek du))&&((V (Z 0x10359531835941b) rf oo en dt)&&(V (Z 0x38c512) aa1 aa3 dd dd)))&&((V (Z 0x38c8127d3896) ok aa3 dd dd)&&(V (Z 0x31835941c) 20406153235 lm dd dd)))&&(([63,fl,fd,fe].all (fun r=>(fe::[63,fl,fd]).contains r))&&(dd.all (fun a=>a==fd||en.contains a))))&&((((([63,fl,fd].all (fun r=>(fd::[63,fl]).contains r))&&([63,fl].all (fun r=>(63::[fl]).contains r)))&&((V (Z 0x30040138234459389f) gf gf df dd)&&(V (Z 0x4811826040cc54d24e6d01d465615e5df2e0762) jp gf dl df)))&&((V (Z 0x7402c15c36464c96d2) jp jp de dl)&&(V (Z 0x5c02c17434c6649615) jp jp di de)))&&((V (Z 0xc460c64d6d0751556862) ft jw di dh)&&(V (Z 0x8d22d475615789829a11d7de1e0662063) 54525955250 lc dw dr))))&&(((((V (Z 0x10970b14f71075105b1dc65d0e1122063) 973082298 la dz dp)&&(V (Z 0x6d26557570d805b15d85e7e1) ru nv el dt))&&((V (Z 0x8d27d589715805b11d11e661723) 54525952050 nv ep dt)&&(V (Z 0x7808c17c52c75d3) ij mu a4 a4)))&&((V (Z 0x2466d265375785e) ic ij a4 a4)&&(V (Z 0x10228871a) jq ol df df)))&&((V (Z 0x2c775915f0e1063) iw ic a4 a4)&&(V (Z 0x1ca1cb050111662723) mr jl df dd))))&&(((((V (Z 0x8c17c28431538d4855) pr ag2 df dc)&&(V (Z 0x6c16427437536d4155) mn ag2 df dc))&&((df.all (fun a=>a==fe||ep.contains a))&&([63,4032,fa,fe].all (fun r=>(fe::[63,4032,fa]).contains r))))&&((df.all (fun a=>a==fa||el.contains a))&&([63,4032,fa].all (fun r=>(fa::[63,4032]).contains r))))&&((df.all (fun a=>a==63||dz.contains a))&&([63,4032].all (fun r=>(63::[4032]).contains r)))))&&((((((((df.all (fun a=>a==4032||dw.contains a))&&(V (Z 0x40130338434528718920a20b59949b51c4dd39f0210a2423) mv gn dd df))&&((V (Z 0x48118260450768a0cc54d24e6d0656) fz mv di dd)&&(V (Z 0x1420032c818964d74e60f7108e07a1) pk jn dd dd)))&&((V (Z 0x48160478508650768a80b59989d5df) ie pk di dd)&&(V (Z 0xc45566dc19e2202622e3) 766774125 ie di di)))&&((V (Z 0x8638968a80b0cc6d085111889d15e) 65431392060 tq di dd)&&(V (Z wg) 65447120640 gr di dd)))&&(((((V (Z 0x6424c37c414d74e5cf8d051b81c5a1) jv kq dm dd)&&(V (Z 0x1445d67d981a8dc89d) jv jv di dm))&&((V (Z 0x6466c760968a7cc84d78f8100520d30150960d801905b51c) ku ix dc dd)&&(V (Z tk) vk ku di dc)))&&((i2 kg 10 14 dn)&&(V (Z 0x48118230378550738980b3557d759929a41b89d) so ac8 eb dn)))&&((V (Z 0xc08e0504d619821a1dc) wd kk dx ds)&&(V (Z 0x59719e2202a3) 5506368 mi dj dm))))&&(((((V (Z 0x8650768a052656118) 374867350 mq dj dc)&&(dx.all (fun a=>dc.contains a)))&&((V (Z 0x1442ca5d67987d981a8dc) yc ae3 dx dx)&&(V (Z 0x30040138244528759389f) 56922430784 yc dx dx)))&&((V (Z 0x40138244559389f) ke mh a4 a4)&&(V (Z 0x3118148967974a3) iv ke a4 a4)))&&((V (Z 0x4c648758950a05201311509665871b69c) oz nt dc dd)&&(V (Z 0x1408d27d3814896758) nj oz dc dc))))&&(((((V (Z 0x44d951a49c5dd7a2) rx nj dc dc)&&(V (Z 0x30040138244559389f) kc rx dc dc))&&((V (Z 0x28759389f) nm lh dc dc)&&(V (Z 0x34c4de5205a2) aa1 kt dc dc)))&&((V (Z 0x2c744d759) 939757056 nx dd dd)&&(V (Z 0x18920a20b7cd78f8108914d949b51c59d3213a2823) so ju dc dd)))&&((dc.all (fun a=>a==fe||dr.contains a))&&([4032,fl,fe].all (fun r=>(fe::[4032,fl]).contains r))))))&&((((((((V (Z td) me gw dj dc)&&(V (Z vc) ab7 s2 dc dc))&&((V (Z 0x2462ca6d269475685881a8dc) 47982840576 wp a4 a4)&&(V (Z 0x55359785981a89d25f2202a3) 30072112896 yd dc dc)))&&((V (Z 0x59571b8a1) rp po dc dc)&&(V (Z 0x50780a68b7d66578dc) nh nh dj dc)))&&((V (Z 0x4078897cf39981b21c) zk nx dj dd)&&(V (Z 0x2c844e8e0) xl zk dj dj)))&&(((((V (Z 0x64d710751) 54525955200 xl dj dj)&&(V (Z 0x35945d) yr sc dw dw))&&((dw.all (fun a=>dj.contains a))&&(V (Z 0x50768a80b54d24e6d085159989d5df) nd xh ea dw)))&&((V (Z 0x25821a29c85e) ul sr dr dr)&&(V (Z 0x1ca7e2) 15032386432 ul dr dr)))&&((V (Z 0x6587de) 23991418880 sr dr dr)&&([4032,fd,fa,fe].all (fun r=>(fe::[4032,fd,fa]).contains r)))))&&(((((V (Z 0x50738968a80b3556567d741b89d461) tx gy dj dc)&&(V (Z vc) wl jk dc dc))&&((V (Z 0x7868088498cb) lf wl dc dc)&&(V (Z 0x59571b8a1) lc lf dc dc)))&&((V (Z 0x4c648758950a7cc78d88f81005201311509665871b69c) jb ix dc dd)&&(V (Z 0x1408d27d38148967585de) jv jb dc dc)))&&((V (Z ag7) ps jv dc dc)&&(V (Z 0x20a4cd54f51069c4df5613a2) ae6 il dc dd))))&&(((((V (Z 0x18930f65369461549b) pc ae6 dc dc)&&(V (Z 0x6066c76883cd553259) s6 pc dc dc))&&((V (Z 0x7868c780888900c14d08e10f5d359575971b) ie gp dc dc)&&(V (Z ac4) nq fw dc dc)))&&((V (Z tb) iu nq dj dc)&&(V (Z ac2) gc iu dj dj)))&&((V (Z 0x6066c768870b55359779885981a89d25f2a3) yx xz dc dc)&&(V (Z tf) ni iy dj dc)))))&&((((((((V (Z te) jz jg dj dc)&&(V (Z 0x2466d2653694615) jk jk ea ds))&&((V (Z 0x4c6487508549658) jk jk dx ea)&&(V (Z 0x6c124254568750b4dd) vt vg er dn)))&&((V (Z 0xc45566dc) oi oz dc dc)&&(dc.all (fun a=>a==63||er.contains a))))&&(([63,4032,fd,fa].all (fun r=>(63::[4032,fd,fa]).contains r))&&(V (Z wh) mv fz dj dc)))&&(((((dw.all (fun a=>df.contains a))&&(ei.all (fun a=>dj.contains a)))&&((V (Z te) jz jg dy ds)&&(i2 jz 11 14 dy)))&&((V (Z 0x8c18437c52c7759) ic iw de de)&&(V (Z af6) kf ic dk de)))&&((V (Z F2) ij kf dk dk)&&(V (Z 0x28b59761e65f723) jh ij dk dk))))&&(((((V (Z vc) ky jh dk dk)&&(V (Z 0x2c818964d74e60f7108e07a1) rq jo ef dn))&&((V (Z 0x5cc8d0796) pv s8 dm dd)&&(V (Z 0x78c89159719e2a3) uw pv dj dm)))&&((V (Z 0x2ca5d661e762) 562300992 uw dj dj)&&([63,fa,fe].all (fun r=>(63::[fa,fe]).contains r))))&&(([fa,fe].all (fun r=>(fe::[fa]).contains r))&&([fa].all (fun r=>(fa::[]).contains r)))))&&(((((V (Z 0x70160374528718959949b5dd89f7a1) ld ib dk de)&&(V (Z F2) ab1 uw dj dj))&&((V (Z 0x61e65f) 51118272 ab1 dj dj)&&(ef.all (fun a=>dk.contains a))))&&((ef.all (fun a=>dj.contains a))&&(i2 ja 10 14 ef)))&&((V (Z 0x4811827831d47d51585d92da8db) rz oi dj dc)&&(V (Z tj) nl mv dc dj)))))=true:=by decide +kernel
abbrev q4M:=O (F (F (H c4)))
abbrev q4O:=E c4
abbrev q4V:=F c4
abbrev q4Z:=G c4
abbrev pG:=H c4
abbrev pR:=E q4O
abbrev qM:=H q4V
abbrev qN:=F q4O
abbrev qU:=E q4Z
abbrev qX:=N (F pR)
abbrev rK:=E q4V
abbrev sB:=G q4Z
abbrev sC:=F q4Z
abbrev sD:=H q4Z
abbrev sE:=G q4V
abbrev sF:=F q4V
abbrev sG:=G q4O
abbrev sH:=H q4O
abbrev sY:=N (G qM)
abbrev tB:=N (G qN)
abbrev tY:=G pG
abbrev uA:=H pG
abbrev uB:=E pG
abbrev vO:=F pG
abbrev vQ:=O (H pR)
abbrev wK:=N (H qU)
lemma d0:(((((((((((V (Z tm) gn nl dj dc)&&(V (Z tn) kq ix di dd))&&((V (Z 0x4814c25c358430d30e44f1991da2db29c01f4a01615a2) ux kq dj di)&&(i2 ix 10 14 dt)))&&((V (Z 0x2466d265369461575785e) jg jg ea ds)&&(i2 jg 11 14 ea)))&&((V (Z tk) vk ku ez eg)&&(i2 vk 10 14 ez)))&&(((((V (Z 0x30040138259389f) iv ji dh dq)&&(du.all (fun a=>dh.contains a)))&&((du.all (fun a=>df.contains a))&&(V (Z 0x8408c188278454c5cd58e4906d27537146163de45f6e0562) ph gf ex du)))&&((i2 ph 10 14 ex)&&(V (Z 0x1020040c54cd58e4905514943163d765f7206226e3) vm jf en eb)))&&((i2 vm 10 14 en)&&(V (Z 0x4811823031d435511859929a41b15e5df2e0461) ux ku ej eg))))&&(((((V (Z 0x7808c17c48852c72ca78c88d8d07d15d35d6) xj ux eu ej)&&(V (Z 0x2c72ca5d35d601815905c11d01e11f162063) 869010675 ja ef ef))&&((V (Z 0x70160374528718959949b5dd) ky iw ed dp)&&(V (Z 0x31894d949b5dd) mu iw ed dp)))&&((V (Z 0x18928b4d949b59d4df621723) jh ic ed dp)&&(V (Z 0x310518928b4d949b59d) os iw ed dp)))&&((V (Z af6) kf ic ed dp)&&(V (Z 0x1894d949b5dd7a1) ij ic ed dp))))&&(((((V (Z 0x1435d57987d98db85d) ft ft dg de)&&(V (Z vd) ia ft dg dg))&&((V (Z 0x1408d27d3896797758) ia ia dk dg)&&(ed.all (fun a=>dk.contains a))))&&((V (Z 0x5867078894cc64d7cf7106137955d87598db2dc) ja ix ew dt)&&(V (Z 0x31894d949b5dd7a1) rz ib dk de)))&&((V (Z 0x2c844e8e0) ts jo de de)&&(V (Z 0x18964d60f7107517a1) rq ts dk de))))&&((((((((V (Z 0x2c744d5df5205615a2) 15978240 jo de de)&&(V (Z 0x1c834e0540d5116157) 241338 15978240 de de))&&((V (Z 0x31441892ca7cd78f8d0891) 54760836339 241338 dk de)&&(V (Z 0x318964d60f710751) ve 241338 dk de)))&&((V (Z 0x1cb4d765d01e122063) ae4 ld dk dk)&&(dk.all (fun a=>a==fe||ew.contains a))))&&(([63,4032,fd,fa,fe].all (fun r=>(fe::[63,4032,fd,fa]).contains r))&&(dk.all (fun a=>a==fd||ed.contains a))))&&((((([63,4032,fd,fa].all (fun r=>(fd::[63,4032,fa]).contains r))&&(dk.all (fun a=>a==fa||ev.contains a)))&&((dk.all (fun a=>a==4032||ef.contains a))&&([63,4032].all (fun r=>(4032::[63]).contains r))))&&((dk.all (fun a=>a==63||eu.contains a))&&(i2 gc 11 14 ed)))&&((V (Z 0x31835941c45d) jw ia dg dg)&&(V (Z jd) fv ng dm dg))))&&(((((V (Z 0x7408c15c36d2853799) ft ft dl de)&&(V (Z 0x4c04815435c56587de) ft ft dq dl))&&((V (Z vd) ia ft dq dq)&&(V (Z 0x4811823031d435511859929a41b) 5059795 oi dl df)))&&((V (Z 0x7808c18842c744d5d3) xn 5059795 dl dl)&&(V (Z 0x60c710751) ld xn dl dl)))&&((V (Z 0x6006c164374555385f) ft ft df de)&&(V (Z ac3) rg gp a4 a4))))&&(((((V (Z 0x7868088498cb) ns rg a4 a4)&&(V (Z 0x60c18e00f7917122941158976581da05b7dd7de2e0161) pk ns a4 a4))&&((V (Z 0x10528b597) os mu a4 a4)&&(V (Z 0xcc54d24e6d00521d465611829a) s3 vr a4 a4)))&&((V (Z 0x60c64d710) jh mw dl dl)&&([fd,fa,fg,fp,fh,fm].all (fun r=>(fp::[fd,fa,fg,fh,fm]).contains r))))&&(([fd,fa,fg,fh,fm].all (fun r=>(fa::[fd,fg,fh,fm]).contains r))&&([fd,fg,fh,fm].all (fun r=>(fd::[fg,fh,fm]).contains r))))))&&(((((((([fg,fh,fm].all (fun r=>(fm::[fg,fh]).contains r))&&([fg,fh].all (fun r=>(fh::[fg]).contains r)))&&(([fg].all (fun r=>(fg::[]).contains r))&&(V (Z 0x28759389f) kf ij a4 a4)))&&((V (Z 0x7808c18438842c75d3759) tu gv a4 a4)&&(V (Z 0x10071265369459e65f6a0) lx ji dq dq)))&&((V (Z 0x1408d27d38145de) mh ji dq dq)&&(V (Z ag7) ps jv dl di)))&&(((((V (Z 0x1001057126536946178987d981a79d59e723) jb ps di dl)&&(V (Z 0x10071265369461689e) jb jb dl di))&&((V (Z 0x1445d679881a8dc89d) ie ie dg dd)&&(V (Z 0x10071269461675789e) ie ie dk dd)))&&((V (Z 0x653694757) yf mh a4 a4)&&(V (Z 0x1408d2814896758) ty vs a4 a4)))&&((V (Z 0x1445d679881a8dc) uh vs a4 a4)&&(V (Z 0xc08e10f15159571b8a1) ie ns a4 a4))))&&((((([63,fd,fa,fe,fg,ff,fj].all (fun r=>(fe::[63,fd,fa,fg,ff,fj]).contains r))&&([63,fd,fa,fg,ff,fj].all (fun r=>(fg::[63,fd,fa,ff,fj]).contains r)))&&(([63,fd,fa,ff,fj].all (fun r=>(ff::[63,fd,fa,fj]).contains r))&&(a4.all (fun a=>a==fj||dg.contains a))))&&(([63,fd,fa,fj].all (fun r=>(fj::[63,fd,fa]).contains r))&&(a4.all (fun a=>a==63||dq.contains a))))&&((V (Z ac4) nq fw a4 a4)&&(V (Z tb) iu nq a4 a4))))&&(((((V (Z ac2) gc iu a4 a4)&&(V (Z 0x7808c18438842c7759) xg vn a4 a4))&&((V (Z 0x1442ca7987d98dc) uj s5 a4 a4)&&(V (Z 0x64e4cf1d051b21c520561262) pa sg dj dd)))&&((V (Z 0x4ce64f1d051a51b21c4a06211a2) pd sg dj dd)&&(V (Z 0x50708920a68b4d905b51c4dd55f0e10a2063) vt ma dq de)))&&((V (Z 0x68708920a50b05b69c4dd61f0211a24a3) 119275975 ma dq de)&&(V (Z 0x8920a68b01519661705b1dc65d0e10a2063) rj ro di dg)))))&&((((((((V (Z 0x8920a50b0d50960d705b1dc4dd0211a24a3) vq ro dl dg)&&([63,4032,fd,fa,ff].all (fun r=>(fd::[63,4032,fa,ff]).contains r)))&&(([63,4032,fa,ff].all (fun r=>(ff::[63,4032,fa]).contains r))&&(V (Z wh) mv fz a4 a4)))&&((V (Z tj) nl mv a4 a4)&&(V (Z tm) gn nl a4 a4)))&&((V (Z 0xc024685e) xx uj a4 a4)&&([63,4032,fd,fa,fe,fg,fp,fh,fm,fj].all (fun r=>(fj::[63,4032,fd,fa,fe,fg,fp,fh,fm]).contains r))))&&((((([63,4032,fd,fa,fe,fg,fp,fh,fm].all (fun r=>(fm::[63,4032,fd,fa,fe,fg,fp,fh]).contains r))&&([63,4032,fd,fa,fe,fg,fp,fh].all (fun r=>(fh::[63,4032,fd,fa,fe,fg,fp]).contains r)))&&(([63,4032,fd,fa,fe,fg,fp].all (fun r=>(fp::[63,4032,fd,fa,fe,fg]).contains r))&&([63,4032,fd,fa,fe,fg].all (fun r=>(fg::[63,4032,fd,fa,fe]).contains r))))&&(([63,4032,fd,fa,fe].all (fun r=>(4032::[63,fd,fa,fe]).contains r))&&([63,fd,fa,fe].all (fun r=>(fa::[63,fd,fe]).contains r))))&&(([63,fd,fe].all (fun r=>(fd::[63,fe]).contains r))&&([63,fe].all (fun r=>(63::[fe]).contains r)))))&&((((([fe].all (fun r=>(fe::[]).contains r))&&(V (Z 0x1d418224e2e029a48154d5df59930346141b78589d118) ng fv a4 a4))&&((V (Z 0x5406c1244586707613) nt ae4 dl dk)&&(V (Z ta) kg jp dl dl)))&&((V (Z 0x5804c35c541235545711805b45d) 13312050 ad1 du dt)&&(V (Z 0x1445d67987d98dc31e35f462) ob lm df df)))&&((V (Z 0x88080184378558650754948b4123933d5317) 31146233856 ab5 dl dj)&&(V (Z 0x8804015857cc4d18d2) tz ob dh df))))&&(((((V (Z 0x58c54d4905d13d389e85f) 61218459648 tz dl dh)&&(V (Z 0xc18e00f4907910521d43554d67d715e2e01617e2) 37590284515 xc du dt))&&((V (Z 0x7808c18847c52c744d5d3) iu iu ec du)&&(V (Z 0x48130318408650738920a09859941b21c) 5592405 vn a4 a4)))&&((V (Z 0x3003823441ca0504d6) 1864135 5592405 a4 a4)&&(V (Z 0x34c44d05215311601715e01f122063) 13578291 tz dh dh)))&&((V (Z 0x51259539841b09e121) 5324820 mx dh di)&&(V (Z 0x30f7a1) md tw dg dg)))))=true:=by decide +kernel
abbrev q4W:=G d0
abbrev q4X:=H d0
abbrev pA:=F d0
abbrev pB:=E d0
abbrev qO:=H q4X
abbrev qV:=F q4W
abbrev rL:=E q4W
abbrev sI:=G q4W
abbrev sJ:=H q4W
abbrev sK:=G q4X
abbrev sL:=F q4X
abbrev sM:=E q4X
abbrev uC:=G pA
abbrev uD:=F pA
abbrev uE:=H pA
abbrev uF:=E pA
abbrev uH:=G pB
abbrev uI:=H pB
abbrev uJ:=F pB
abbrev uL:=E pB
abbrev wN:=N (G qV)
abbrev wO:=N (H qO)
abbrev wP:=N (F qO)
lemma c0:(((((((((((V (Z 0x14c8d011e) pn md dh dg)&&(V (Z 0x814896) it lr dh dh))&&((V (Z 0x44c8d28148965de) ke iv dh dh)&&(V (Z 0x48130378550738980b59941b89d5df461) kc ib dh de)))&&((V (Z 0x14044c8d27d38148965de) jf gf df df)&&(V (Z 0x4018825857ce4d18d4) jf jf dh df)))&&((V (Z 0x53117d38148967974a3) gf jf dh dh)&&(V (Z 0x1823047850521d43567d731829a41c89d2e0462) xk ie dh dd)))&&(((((V (Z 0x8520b391823) sp xk dh dh)&&(dh.all (fun a=>a==fm||dv.contains a)))&&(([fg,fp,ff,fm,fj].all (fun r=>(fm::[fg,fp,ff,fj]).contains r))&&(dh.all (fun a=>a==fp||du.contains a))))&&(([fg,fp,ff,fj].all (fun r=>(fp::[fg,ff,fj]).contains r))&&(dh.all (fun a=>a==fg||ej.contains a))))&&(([fg,ff,fj].all (fun r=>(fg::[ff,fj]).contains r))&&(dh.all (fun a=>a==ff||eb.contains a)))))&&((((([ff,fj].all (fun r=>(ff::[fj]).contains r))&&(dh.all (fun a=>a==fj||ec.contains a)))&&(([fj].all (fun r=>(fj::[]).contains r))&&(V (Z jd) xq gl de dh)))&&((i2 xq 12 14 ee)&&(V (Z 0x8408c18827837c478c14d7ce84f8d06d275371461565685e45f8e0162) 64340865083 yw et du)))&&((V (Z 0x5845c5) pm pn dh dh)&&(V (Z 0x8c178288444d30e5d3494) 52626395136 ag0 ec du))))&&(((((V (Z 0x8c18847c544d) np np ec du)&&(V (Z 0x3533d5457) pp rt de de))&&((V (Z 0x14344f7d98db85d) pp pp dg de)&&(V (Z 0x3004433c55d57988db85d) 44722196480 rv dg de)))&&((V (Z 0x7808c17c544d5d3) ob ob dg df)&&(V (Z 0x84c88e8d06d27147563de8e0462) ir iv dg dd)))&&((ec.all (fun a=>dg.contains a))&&(ec.all (fun a=>dh.contains a)))))&&((((((((V (Z 0x4014433c57077496cb8998db85d) ir iw eo dp)&&(V (Z 0x58c5d141289e) pm pv dm dm))&&((V (Z 0x710751) 52357496832 pm dm dm)&&(V (Z 0x61979f) ub pl dg dg)))&&((V (Z 0x78c8d08915d6) xo s8 dg dd)&&(V (Z 0x60c751) 35995779072 pv dm dm)))&&((V (Z 0x61979f) mg ko dg dg)&&(V (Z 0x5d57988db85d) xy mz dg de)))&&(((((V (Z 0x1437d98db85d) pr mn dg de)&&(V (Z 0x14c8d00527d6357) 36507361314 s8 dm dd))&&((V (Z 0x64374505b7e1) sd nz dm dm)&&(V (Z 0x10d05015189f) xm rr dg dg)))&&((V (Z 0x10c15171275789e) xp pv dm dm)&&(V (Z 0x41c45d) pn xp dm dm)))&&((eo.all (fun a=>dg.contains a))&&(eo.all (fun a=>dm.contains a)))))&&(((((V (Z 0x1805c15d7e2) 37580963875 ub dg dg)&&(V (Z 0x4d949c5dd7a2) 37590138880 pl dg dg))&&((V (Z 0xc010214484c7cd88e8d06d26537147563de8e0462) nf gf dg dd)&&(V (Z 0x4815435845c530d61979f) ph nf dg dg)))&&((dg.all (fun a=>a==fe||eo.contains a))&&([63,fl,fd,fa,fe].all (fun r=>(fe::[63,fl,fd,fa]).contains r))))&&((dg.all (fun a=>a==fl||ec.contains a))&&([63,fl,fd,fa].all (fun r=>(fl::[63,fd,fa]).contains r)))))&&(((((dg.all (fun a=>a==fa||ey.contains a))&&([63,fd,fa].all (fun r=>(fa::[63,fd]).contains r)))&&((dg.all (fun a=>a==fd||ex.contains a))&&([63,fd].all (fun r=>(fd::[63]).contains r))))&&((dg.all (fun a=>a==63||et.contains a))&&(V (Z jd) tr tp dm dg)))&&((i2 tr 13 14 ep)&&(ep.all (fun a=>dm.contains a))))))&&((((((((i2 gu 12 14 eo)&&(i2 tr 13 14 eh))&&((eh.all (fun a=>dm.contains a))&&(i2 ja 10 14 ew)))&&((i2 tr 13 14 dm)&&(V (Z ta) kg jp de de)))&&((V (Z 0x8c18438847c52c744d759) ju ac5 de de)&&(V (Z wg) pf ju dh de)))&&(((((V (Z 0x68874970a6cb44f5d5) ab6 15978240 dg de)&&(V (Z 0x74e5cf8d06d485681c) xv ab6 dh dg))&&((V (Z wi) kd kk a4 a4)&&(V (Z 0x88e7cf8d08518d43558567d729a1db2dc25d2e06612621e3) ju pf ee ec)))&&((V (Z 0x3003c344519e2612e3) 698784320 rv de de)&&(V (Z 0x48130378508650738980b54d8517d711859941b89d) 67662508095 ue dh de)))&&((i2 jf 10 14 eb)&&(i2 gf 10 14 du))))&&(((((i2 iu 11 14 ec)&&(i2 gw 11 14 dv))&&((i2 ab2 11 14 ej)&&(i2 gl 12 14 dh)))&&((i2 ku 10 14 eg)&&(V (Z 0x48160478508650768a80b6567d789d) fw gc dq dk)))&&((i2 fw 11 14 er)&&(er.all (fun a=>dq.contains a)))))&&(((((i2 fw 11 14 dz)&&(i2 fw 11 14 et))&&((et.all (fun a=>dq.contains a))&&(i2 fw 11 14 ek)))&&((i2 xj 10 14 eu)&&(i2 fw 11 14 dq)))&&((i2 xq 12 14 de)&&(V (Z 0x10371b8a1) nj ud df df)))))&&((((((((i2 tp 13 14 dg)&&(V (Z 0x10359531835941b45d8a1) jw ft dd de))&&((V (Z 0x318930f7a1) sp jn dd dd)&&(V (Z sw) ix jb di di)))&&((V (Z 0x5c68c77492ca4cc7cd64f8d07936155d65d889971b2dc) ja ix dd di)&&(i2 gc 11 14 dk)))&&((V (Z 0x44c44d8d2793814896758759) 57797726208 vr a4 a4)&&([ff].all (fun r=>(ff::[]).contains r))))&&(((((V (Z tf) ni iy a4 a4)&&(V (Z 0x48118230360478550738968a80b59941b89d5df461) 57811623232 kz a4 a4))&&((V (Z 0x34040130338464670760968a41239335509639809941b51c) ae2 gv a4 a4)&&(V (Z 0x14044c8d27d3814896758) 58888249398 ae2 a4 a4)))&&((V (Z 0x6066c76886493cd553) gp gp df de)&&(V (Z ac3) rg gp dg df)))&&((V (Z 0x7868c780884944d5d3759) ns gp dg df)&&(V (Z 0x2463cc6d2653694615) gp gp dk de))))&&(((((V (Z 0x2ca78c7cd8d05d6) ij mw dl dl)&&(V (Z 0x1422c844e8e0) 62277267130 jn dd dd))&&((V (Z 0x10359535941b45d8a1) 53700403250 rt dd de)&&(V (Z 0x8c18438842c744d5d3) 60144455168 af9 dd dd)))&&((V (Z 0x48130378460550738980a68b5cd44f8d07515d57d665765f7617626e3) 51266908160 xf dm dd)&&(V (Z 0x300382445) yh uh a4 a4)))&&((V (Z 0x2ca7cd84f8d0462) 45097331328 uo a4 a4)&&(V (Z vc) ac7 mq a4 a4))))&&(((((V (Z 0x2ca5d679881a8dc89d) nm ac7 a4 a4)&&(V (Z F2) lh nm a4 a4))&&((V (Z 0x7807c388460664970a1db) zq ad9 a4 a4)&&(V (Z 0x28701811905c89f) 20401095891 zq a4 a4)))&&((V (Z 0x78080188420709f) zp 20401095891 a4 a4)&&(V (Z 0x8668a80b0521d46567d711889d) sq ac7 a4 a4)))&&((V (Z 0x3c06c124284438668780a4587592da8dc35e75f2e0762) nr uq a4 a4)&&([fl,fd,fe,fg,fp,ff,fh,fj].all (fun r=>(fl::[fd,fe,fg,fp,ff,fh,fj]).contains r))))))=true:=by decide +kernel
abbrev q4C:=E (F (F c0))
abbrev q4R:=G c0
abbrev oZ:=E c0
abbrev pC:=H c0
abbrev pI:=F c0
abbrev pN:=E (E q4R)
abbrev pZ:=O q4C
abbrev rD:=N q4C
abbrev sN:=G q4R
abbrev sO:=H q4R
abbrev sP:=F q4R
abbrev tA:=G oZ
abbrev uM:=G pI
abbrev uN:=H pI
abbrev uO:=E pI
abbrev uQ:=O pN
abbrev uR:=G pC
abbrev uS:=F pC
abbrev uT:=H pC
abbrev uU:=F oZ
abbrev uV:=H oZ
abbrev uW:=E oZ
abbrev uX:=E pC
abbrev vB:=E q4R
abbrev vX:=F pI
lemma n2:((((((([fd,fe,fg,fp,ff,fh,fj].all (fun r=>(fp::[fd,fe,fg,ff,fh,fj]).contains r))&&([fd,fe,fg,ff,fh,fj].all (fun r=>(fe::[fd,fg,ff,fh,fj]).contains r)))&&([fd,fg,ff,fh,fj].all (fun r=>(fd::[fg,ff,fh,fj]).contains r)))&&(([fg,ff,fh,fj].all (fun r=>(fg::[ff,fh,fj]).contains r))&&([ff,fh,fj].all (fun r=>(fj::[ff,fh]).contains r))))&&(((([ff,fh].all (fun r=>(ff::[fh]).contains r))&&([fh].all (fun r=>(fh::[]).contains r)))&&(V (Z jd) 66588503998 ga a4 a4))&&((V (Z 0x8e0cf151) 47982837804 lg a4 a4)&&(V (Z 0x18230478529a41c89d2203a2223) 22548665664 ty a4 a4))))&&((((V (Z 0x58e54f5d171a2a02612e3) wj lg a4 a4)&&(V (Z 0xd5116157) 939527736 wj a4 a4))&&(V (Z ac1) 738200364 939527736 a4 a4))&&((V (Z 0x2202612e3) 738380544 lg a4 a4)&&(V (Z 0x2c84cd5ce54f7d38d4855) 45108169344 3728256 a4 a4))))&&((((V (Z 0x2c718928b15301511775f621723) sx 45108169344 a4 a4)&&(V (Z 0x8920a68b01519661705b1dc65d) 117440967 wj a4 a4))&&(V (Z 0x74e44f5d171a41b59d7205a1523) 886259712 lg a4 a4))&&((V (Z 0x50808950a58e10f510494015196) 5506389 St a4 a4)&&(V (Z 0x88940b8558963d78db41c45d) 60129775104 wj a4 a4))))=true:=by decide +kernel
abbrev wR:=F n2
abbrev wS:=G n2
abbrev wU:=H n2
abbrev wV:=E n2
lemma j7:((((((((d9 mi yp 1082130432 255 0 0 4 dE)&&(d9 oq af0 18874377 255 0 0 4 dF))&&((d9 aa2 1376256 4214784 511 0 0 4 bV)&&(d9 iw 134219906 570425896 jy iq aa4 7 bW)))&&((d9 sr 4630511616 18270388224 511 0 0 3 bX)&&(d9 12061614 1051010 11010604 gi iq 0x238a2 7 bY)))&&((d9 wq 336855040 20971520 255 0 0 4 bZ)&&(d9 uf 34493958144 9126806016 511 0 0 3 cA)))&&(((((d9 iz yu sn jy 32 34 6 cB)&&(d9 wn 402719874 33595928 jc gm 0x8638e3923 8 cC))&&((d9 aa0 327680 6860800 4095 32 32 5 cD)&&(d9 7720960 1376256 6344704 32767 32 32 5 cE)))&&((d9 wk ae5 536870960 511 0 0 3 cF)&&(d9 sx ae5 553648241 pe 32 32 4 cG)))&&((d9 sg 4764794880 25769852928 jy 32 32 5 cH)&&(d9 ac6 336858498 600309877 fi ag5 ag4 11 cI))))&&(((((d9 nn yq zr gi rd 0x8e38e4 8 cJ)&&(d9 nx vo 33595904 jy 0 0 5 cK))&&((d9 lc yl 18819842048 jc iq 0x238e2 8 Lz)&&(d9 wp 336856320 20971584 pe 32 32 4 Ma)))&&((d9 ow 471074048 23069248 gi 2080 2209 7 Mb)&&(d9 ur 4631560192 19365625856 jy 0 0 3 Mc)))&&((d9 ya yn 3808428096 jc 32 33 5 Md)&&(d9 mf ym zx gb gq 0x22922822 8 Me))))&&(((((d9 jg jm zw fi gm 0x8a28a5962 11 Mf)&&(d9 nv 34494218240 10227810304 pe 2080 2210 7 Mg))&&((d9 iv 4296343552 18257825792 jy 32 33 6 Mh)&&(d9 ky 268700672 566231104 jy 0 0 5 Mi)))&&((d9 ab5 264322 11010665 jj 32 32 6 Mj)&&(d9 jp 134482050 598213225 js gx 0x238e59658a5962 10 Mk)))&&((d9 oo 134479874 52953097 pe 0 0 5 Ml)&&(d9 lm 268697602 20456144913 0x7ffffff 32 32 6 Mm))))=true:=by decide +kernel
abbrev tF:=G j7
abbrev tK:=F j7
abbrev tN:=H j7
abbrev tO:=E j7
lemma j8:((((((((d9 kc yo 18266345472 gi gm 0x8e38e3861 8 Mn)&&(d9 jb 4631822338 20456144917 fu gm 0x9209228a2 9 Mo))&&((d9 km 469828992 33612288 gi 32 33 7 Mq)&&(d9 lg 38856032256 9126985728 jy 0 0 4 Mv)))&&((d9 pu 34359740544 3221368896 pe 0 0 3 Mw)&&(d9 ln 4496294272 10771030528 gi iq 0x228a1 6 Mx)))&&((d9 il vo zb gi 32 32 5 Mz)&&(d9 kh 4764730752 27950842368 gi 32 32 5 Na)))&&(((((d9 il vo zb gi 2080 2081 6 Nc)&&(d9 nt 402916480 57147968 gi gq 0x228a2861 7 Nl))&&((d9 ix ae0 57193024 fu rd 0x8a28a0 8 Nm)&&(d9 jn ab0 ze fu iq 0x238a3 8 Np)))&&((d9 kq 4764794882 27950899228 fu gq 0x228a28a3 8 Nq)&&(d9 jq vp 33554968 jy 0 0 5 Nr)))&&((d9 lk vp 27950842392 gi iq 0x218a0 6 Ns)&&(d9 nn yq zr gi iq 0x208a2 7 Nu))))&&(((((d9 ro yu zg gi 32 32 7 Nv)&&(d9 od aa9 zd gb lz 0x9248618a2924924 9 Nw))&&((d9 kl 470877570 40428060 fi 2080 2080 10 Nx)&&(d9 lp 4294967682 10737418764 jy 0 0 5 Ny)))&&((d9 jo 4295034240 27917345280 gi 32 33 7 Nz)&&(d9 jn ab0 ze fu gm 0x8618638e3 9 Oa)))&&((d9 jk s7 52953664 jc iq 0x21861 7 Oc)&&(d9 od aa9 zd gb gk 0x218628a38e4 8 Oe))))&&(((((d9 ie yl 18819842101 fu iq 0x218e3 8 Of)&&(d9 mq 336856448 55050304 gi 32 32 6 Ok))&&((d9 kk 336920576 20992000 jy 32 33 6 Ow)&&(d9 xi 38990318848 17716887552 jj 32 32 7 Ox)))&&((d9 pg 39124533248 26306854912 jc 32 32 7 Oy)&&(d9 vg 201329026 570425900 jc gq 0x238e38e1 8 Pa)))&&((d9 ix ae0 57193024 fu gk 0x239238e38a5 10 Pe)&&(d9 xw 34493958272 12398363200 jj 32 32 8 Pf))))=true:=by decide +kernel
abbrev tQ:=G j8
abbrev tS:=F j8
abbrev tU:=H j8
abbrev tW:=E j8
lemma j9:((((((((d9 tq oa 27397378624 fi 32 32 10 Pq)&&(d9 ac8 202377602 581435948 fk 32 32 9 Pt))&&((d9 ae3 336856450 55050325 gb gq 0x218648a4 9 Pv)&&(d9 ju 34762460288 28487885312 fk gq 0x228e28e1 8 Py)))&&((d9 jt yk sn jj 2080 2144 6 Qa)&&(d9 nd 39125519616 zg fk gm 0x8a29218a0 8 Qb)))&&((d9 yg 38655756672 2156396544 pe 0 0 4 Qc)&&(d9 nh 38991302016 19910885376 fk 32 33 7 Qd)))&&(((((d9 mf ym zx gb 32 32 9 Qf)&&(d9 ye yn 2718064640 jc iq aa4 6 Qh))&&((d9 xh 38990318976 19897933824 fk gx 0x229659658e3863 9 Qi)&&(d9 jt yk sn jj iq 0x238a2 7 Qk)))&&((d9 xb 39124471168 za tc je 0x865965864921 9 Ql)&&(d9 zu 4497604992 11864113728 fk rd 0x8a08a2 8 Qs)))&&((d9 jg jm zw fi je 0x8618a28a2922 10 Qt)&&(d9 ja 34628439168 21001404480 fu im 0x9658639659658a38e3 10 Re))))&&(((((d9 ng 38991626242 21001564213 fx 2080 2145 11 Rn)&&(d9 xe oc 28502917688 fs 32 32 10 Rr))&&((d9 7079643 263298 6816345 jj 32 32 7 Ry)&&(d9 s3 vp 40370712 gi 32 32 7 Sd)))&&((d9 ma 34762394752 za jc 32 32 7 Sq)&&(d9 ad1 af0 564133929 16383 32 32 5 Sz)))&&((d9 xu yp 9674346496 jj 32 33 6 Ta)&&(d9 xc yo 26858409984 0x3ffffffffffff iq 0x21861 8 Tb))))&&(((((d9 iu 34360069250 20414345329 fs je 0x9229269638e5 11 Tc)&&(d9 jz 38655823234 19340615732 fi 32 32 11 Te))&&((d9 ab2 1379714 13267061 ab8 32 32 11 Tg)&&(d9 yw my 28997906461 ag6 32 32 11 Tm)))&&((d9 tp 39125843970 29593628733 rn 32 32 13 Tt)&&(d9 ac5 402721922 570597944 fk iq 0x22861 8 Tu)))&&((d9 nr 38856034688 11308032512 fk 32 33 8 Tv)&&(d9 pf 39125581824 26321534976 fk gq 0x228e28a2 9 Tz))))=true:=by decide +kernel
abbrev tX:=G j9
abbrev tZ:=F j9
abbrev uG:=H j9
abbrev uK:=E j9
lemma F5:((((d9 ue 34494220418 12409549417 zz gx 0x21924924861922 11 Uc)&&((d9 kz yj yz fq 2080 2145 9 Uj)&&(d9 kz yj yz fq 32 32 9 Uk)))&&((d9 xr 38857342976 12409372672 tc 32 32 8 Um)&&(d9 af9 66690 6857240 jj 32 33 6 Ur)))&&((d9 xf 34359807106 27932664376 af2 rd 0x8a28a0 9 Us)&&(d9 uq 4630513026 20451426389 fk gm 0x8238a28e1 7 Uw)))=true:=by decide +kernel
lemma c7:(((((((m3 gh ti sj fi)&&(m3 ik ad6 40428032 gb))&&(m3 gp s7 aa8 fu))&&((m3 fr ox oh gb)&&(m3 fo oy rm fi)))&&((((m3 ft se sv ot)&&((m3 gz oa sk fk)&&(m3 b6 gj ig fb)))&&(m3 gf my rc js))&&((m3 gn oc si fk)&&(m3 gr pt ra fq))))&&((((m3 gw ui uu fi)&&((m3 gy ry sh fq)&&(m3 fw li ll fs)))&&(m3 iy yi zf fq))&&((m3 fz ly mt fk)&&(m3 ib yv zy gi))))&&((((m3 gc px rb fs)&&((m3 fv kp kr fx)&&(m3 gv ri sy fu)))&&(m3 gl lj ml fy))&&((m3 gu pw py ii)&&(m3 ga jm lq gg))))=true:=by decide +kernel
abbrev q4P:=N (F (F c7))
abbrev q4Q:=E c7
abbrev q4T:=O (E (H c7))
abbrev pJ:=E (G c7)
abbrev pK:=F c7
abbrev pL:=F (H c7)
abbrev pQ:=O (F q4Q)
abbrev pU:=N (E q4Q)
abbrev qP:=N (F q4Q)
abbrev rC:=O (E q4Q)
abbrev rE:=G c7
abbrev rJ:=E pK
abbrev rM:=H c7
abbrev sW:=O (F pK)
abbrev sZ:=N pL
abbrev tT:=N pJ
abbrev uZ:=G q4Q
abbrev vA:=H q4Q
abbrev vE:=O pJ
abbrev vV:=H pK
abbrev vW:=N rJ
abbrev wB:=G rE
abbrev wH:=G pK
abbrev wJ:=O rJ
abbrev wL:=O pL
abbrev wM:=N (E rM)
lemma f7:((((((((((c6 gh 32 32 10 Mp)&&(c6 ik gm 0x861863924 9 Mr))&&(c6 gh 32 32 10 Ms))&&(c6 gp 32 32 9 Mt))&&((((c6 gh 32 32 10 Mu)&&(c6 ik iq 0x21921 8 My))&&(c6 ik gm 0x9228628e3 8 Nb))&&(c6 fr gq 0x208638e2 8 Nd)))&&((((c6 fr 32 32 8 Nf)&&(c6 fr iq 0x21864 8 Ng))&&(c6 fr gq 0x218e3923 8 Nh))&&(c6 fr 32 32 8 Ni)))&&((((c6 fr 32 32 8 Nj)&&(c6 fr gm 0x8a38e38e2 8 Nk))&&(c6 fo je 0x8628a38e1924 10 Nn))&&(c6 gh 32 34 10 No)))&&(((((((c6 gh gx 0x259648e3861962 10 Nt)&&(c6 fo 32 32 10 Ob))&&(c6 fo je 0x8a28a2965924 10 Od))&&(c6 fo gm 0x8e1861923 10 Og))&&((((c6 fo gk 0x24921965863 10 Oh)&&(c6 fo 32 32 10 Oi))&&(c6 fo re 0x218e58669668e4961 10 Oj))&&(c6 gp 2080 2080 7 Ol)))&&((((c6 gp 0 0 7 Om)&&(c6 fo lu L4 10 On))&&(c6 ft 32 33 9 Oo))&&(c6 ft im 0x924924924924924924 9 Op)))&&((((c6 ft 32 33 9 Oq)&&(c6 ft 32 33 9 Os))&&(c6 ft gx 0x228a2924924924 9 Ot))&&(c6 gz 32 32 9 Ou))))&&(((((((c6 gz gq 0x218628e2 9 Ov)&&(c6 gz gm 0x921864921 9 Oz))&&(c6 gz 32 32 9 Pb))&&(c6 gz gm 0x8a19248e3 9 Pc))&&((((c6 b6 gm 0x9248e38e3 14 Pd)&&(c6 gf 32 32 9 Pg))&&(c6 gf 32 33 9 Ph))&&(c6 gf 32 33 9 Pi)))&&((((c6 gf 32 33 9 Pj)&&(c6 gf gk 0x22924924922 9 Pk))&&(c6 gn 32 32 9 Pl))&&(c6 gn 32 32 9 Pm)))&&((((c6 gn 32 33 9 Pn)&&(c6 gn 32 33 9 Po))&&(c6 gn gk 0x249249238a3 9 Pp))&&(c6 gr 32 32 10 Pr))))&&(((((((c6 b6 mm ab9 14 Ps)&&(c6 gw 32 32 10 Pu))&&(c6 gw 32 32 10 Pw))&&(c6 gw gk 0x258a58a28a4 10 Px))&&((((c6 gw gx 0x219659628a5922 10 Pz)&&(c6 gy gq 0x22962862 10 Qe))&&(c6 gy 32 32 10 Qg))&&(c6 gy 32 32 10 Qj)))&&((((c6 gy 32 32 10 Qm)&&(c6 gy gk 0x249228a48a2 10 Qn))&&(c6 b6 gq 0x248e38e3 14 Qo))&&(c6 gp gk 0x218218638e3 8 Qp)))&&((((c6 fw re 0x218618628a49248a2 10 Qq)&&(c6 iy gx 0x218a28a28648e2 10 Qr))&&(c6 fz 32 32 9 Qu))&&(c6 fz 32 32 9 Qv))))=true:=by decide +kernel
abbrev qB:=G f7
abbrev qC:=F f7
abbrev qE:=H f7
abbrev qF:=E f7
lemma f8:((((((((((c6 fz 32 32 9 Qw)&&(c6 fz 32 32 9 Qx))&&(c6 fz gk 0x219248e38e1 9 Qy))&&(c6 b6 gk 0x248e38e38e3 14 Qz))&&((((c6 b6 gk 0x268e38e38e3 14 Ra)&&(c6 ib 32 32 8 Rb))&&(c6 ib 32 32 8 Rc))&&(c6 ib 2080 2145 8 Rd)))&&((((c6 b6 im 0x9638e38e39249a38e3 14 Rf)&&(c6 gf gq 0x228a28e3 10 Rg))&&(c6 gc 32 32 11 Rh))&&(c6 gc 32 32 11 Ri)))&&((((c6 gc 32 32 11 Rj)&&(c6 gc gk 0x218e38e38e3 11 Rk))&&(c6 gc 32 32 11 Rl))&&(c6 gc mm ac0 11 Rm)))&&(((((((c6 fv 2080 2145 11 Ro)&&(c6 fv 2080 2146 11 Rp))&&(c6 fv 2080 2146 11 Rq))&&(c6 fv 2080 2080 11 Rs))&&((((c6 fv 32 34 11 Rt)&&(c6 fv 32 33 11 Ru))&&(c6 fv 32 33 11 Rv))&&(c6 fv 32 33 11 Rw)))&&((((c6 fv 32 33 11 Rx)&&(c6 gv 2080 2144 8 Rz))&&(c6 gv gm 0x8e18e28a2 8 Sa))&&(c6 gv rd 0x8228a2 8 Sb)))&&((((c6 gv 32 33 8 Sc)&&(c6 gv 32 32 8 Se))&&(c6 gv 32 33 8 Sf))&&(c6 gv gq 0x218a28a2 8 Sg))))&&(((((((c6 fw iq aa4 9 Sh)&&(c6 fw 2080 2080 9 Si))&&(c6 fw 2080 2080 9 Sj))&&(c6 fw 32 32 9 Sk))&&((((c6 fw 32 33 9 Sl)&&(c6 fw 32 32 9 Sm))&&(c6 fw 32 32 9 Sn))&&(c6 fw gk 0x219249238e3 9 So)))&&((((c6 fz gq 0x228618a2 8 Sp)&&(c6 fz 2080 2080 8 Sr))&&(c6 fz 32 32 8 Ss))&&(c6 fz 32 32 8 Su)))&&((((c6 fz 32 32 8 Sv)&&(c6 fz gq 0x238a28a2 8 Sw))&&(c6 fv kv we 11 Sx))&&(c6 b6 lz 0x9249659659238e2 14 Sy))))&&(((((((c6 gl 32 32 12 Td)&&(c6 gl 32 32 12 Tf))&&(c6 gl 32 32 12 Th))&&(c6 gl 32 32 12 Ti))&&((((c6 gl 32 32 12 Tj)&&(c6 gl ip vy 12 Tk))&&(c6 b6 gk 0x268e3923965 14 Tl))&&(c6 gu 32 32 12 Tn)))&&((((c6 gu 32 33 12 To)&&(c6 gu 32 33 12 Tp))&&(c6 gu lz 0x9659659629249e7 12 Tq))&&(c6 gu va uz 12 Tr)))&&((((c6 gu kv wf 12 Ts)&&(c6 gr gq 0x218648e1 10 Tw))&&(c6 gr 32 33 10 Tx))&&(c6 gr 32 34 10 Ty))))=true:=by decide +kernel
abbrev qG:=G f8
abbrev qH:=F f8
abbrev qI:=H f8
abbrev qJ:=E f8
lemma o7:(((((((c6 gr 32 32 10 Ua)&&(c6 gr je 0x9239658648e3 10 Ub))&&(c6 b6 af4 af3 14 Ud))&&(c6 b6 im 0x9638e38e39238e6923 14 Ue))&&((((c6 b6 gx 0x24925965963924 14 Uf)&&(c6 b6 lu L0 14 Ug))&&(c6 iy 32 32 9 Uh))&&((c6 iy 32 32 9 Ui)&&(c6 ga 2080 2147 10 Ul))))&&((((c6 ga 2080 2145 10 Un)&&(c6 ga 2080 2145 10 Uo))&&(c6 ga 2080 2147 10 Up))&&(c6 ga 32 35 10 Uq)))&&((((c6 ga 32 32 10 Ut)&&(c6 ga 32 33 10 Uu))&&(c6 ga im 0x8e38e38a59a6925964 10 Uv))&&((c6 ga gm 0x8a28a48a3 10 Lj)&&(c6 b6 fc jx 14 Lk))))=true:=by decide +kernel
abbrev wQ:=F o7
abbrev wT:=E o7
set_option maxHeartbeats 0 in
lemma q4:(((((((a7 mi yp 1082130432 255 0 0 4 [] dE dl)&&(a7 oq af0 18874377 255 0 0 4 [] dF dl))&&(a7 aa2 1376256 4214784 511 0 0 4 [] bV dd))&&(a7 iw 134219906 570425896 jy iq aa4 7 [] bW dp))&&((((a7 sr 4630511616 18270388224 511 0 0 3 [] bX dr)&&(a7 12061614 1051010 11010604 gi iq 0x238a2 7 [] bY ea))&&(a7 wq 336855040 20971520 255 0 0 4 [] bZ dd))&&(a7 uf 34493958144 9126806016 511 0 0 3 [] cA a4)))&&((((a7 iz yu sn jy 32 34 6 [] cB dg)&&(a7 wn 402719874 33595928 jc gm 0x8638e3923 8 [] cC dp))&&(a7 aa0 327680 6860800 4095 32 32 5 [] cD dd))&&(a7 7720960 1376256 6344704 32767 32 32 5 [] cE dd)))&&((((a7 wk ae5 536870960 511 0 0 3 [] cF ei)&&(a7 sx ae5 553648241 pe 32 32 4 [] cG ei))&&(a7 sg 4764794880 25769852928 jy 32 32 5 [] cH dd))&&(a7 nn yq zr gi rd 0x8e38e4 8 [] cJ dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 nx vo 33595904 jy 0 0 5 [] cK dd)&&(a7 lc yl 18819842048 jc iq 0x238e2 8 [] Lz dr))&&(a7 wp 336856320 20971584 pe 32 32 4 [] Ma a4))&&(a7 ow 471074048 23069248 gi 2080 2209 7 [] Mb dc))&&((((a7 ur 4631560192 19365625856 jy 0 0 3 [] Mc dc)&&(a7 ya yn 3808428096 jc 32 33 5 [] Md dc))&&(a7 mf ym zx gb gq 0x22922822 8 [] Me dc))&&(a7 jg jm zw fi gm 0x8a28a5962 11 [] Mf ds)))&&((((a7 nv 34494218240 10227810304 pe 2080 2210 7 [] Mg dt)&&(a7 iv 4296343552 18257825792 jy 32 33 6 [] Mh dd))&&(a7 ky 268700672 566231104 jy 0 0 5 [] Mi a4))&&(a7 ab5 264322 11010665 jj 32 32 6 [] Mj dj)))&&((((a7 oo 134479874 52953097 pe 0 0 5 [] Ml de)&&(a7 lm 268697602 20456144913 0x7ffffff 32 32 6 [] Mm dd))&&(a7 kc yo 18266345472 gi gm 0x8e38e3861 8 [] Mn dd))&&(a7 jb 4631822338 20456144917 fu gm 0x9209228a2 9 [] Mo df)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 gh ti sj fi 32 32 10 [] Mp ek)&&(a7 ik ad6 40428032 gb gm 0x861863924 9 [] Mr dv))&&(a7 gh ti sj fi 32 32 10 [63] Ms dv))&&(a7 gp s7 aa8 fu 32 32 9 [] Mt ds))&&((((a7 gh ti sj fi 32 32 10 [63,fl] Mu dy)&&(a7 lg 38856032256 9126985728 jy 0 0 4 [] Mv a4))&&(a7 pu 34359740544 3221368896 pe 0 0 3 [] Mw a4))&&(a7 ln 4496294272 10771030528 gi iq 0x228a1 6 [] Mx dh)))&&((((a7 ik ad6 40428032 gb iq 0x21921 8 [] My dt)&&(a7 il vo zb gi 32 32 5 [] Mz a4))&&(a7 kh 4764730752 27950842368 gi 32 32 5 [] Na a4))&&(a7 il vo zb gi 2080 2081 6 [] Nc dd)))&&((((a7 fr ox oh gb gq 0x208638e2 8 [] Nd dd)&&(a7 fr ox oh gb 32 32 8 [4032,fl,fa] Nf dr))&&(a7 fr ox oh gb iq 0x21864 8 [4032,fl,fa,ff] Ng ee))&&(a7 fr ox oh gb 32 32 8 [4032,fl,fa,fe] Ni dc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 fr ox oh gb 32 32 8 [4032,fl,fa,fe,ff] Nj dd)&&(a7 nt 402916480 57147968 gi gq 0x228a2861 7 [] Nl dd))&&(a7 ix ae0 57193024 fu rd 0x8a28a0 8 [] Nm dd))&&(a7 fo oy rm fi je 0x8628a38e1924 10 [] Nn dd))&&((((a7 gh ti sj fi 32 34 10 [63,4032,fl,fa] No eh)&&(a7 jn ab0 ze fu iq 0x238a3 8 [] Np dd))&&(a7 kq 4764794882 27950899228 fu gq 0x228a28a3 8 [] Nq dd))&&(a7 jq vp 33554968 jy 0 0 5 [] Nr a4)))&&((((a7 lk vp 27950842392 gi iq 0x218a0 6 [] Ns a4)&&(a7 nn yq zr gi iq 0x208a2 7 [] Nu dd))&&(a7 ro yu zg gi 32 32 7 [] Nv dg))&&(a7 od aa9 zd gb lz 0x9248618a2924924 9 [] Nw df)))&&((((a7 kl 470877570 40428060 fi 2080 2080 10 [] Nx df)&&(a7 lp 4294967682 10737418764 jy 0 0 5 [] Ny dn))&&(a7 jo 4295034240 27917345280 gi 32 33 7 [] Nz dn))&&(a7 jn ab0 ze fu gm 0x8618638e3 9 [] Oa dn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 fo oy rm fi 32 32 10 [] Ob eb)&&(a7 jk s7 52953664 jc iq 0x21861 7 [] Oc dc))&&(a7 od aa9 zd gb gk 0x218628a38e4 8 [] Oe de))&&(a7 ie yl 18819842101 fu iq 0x218e3 8 [] Of dd))&&((((a7 fo oy rm fi 32 32 10 [4032,fd,fa,fp,ff,fh,fm] Oi dk)&&(a7 mq 336856448 55050304 gi 32 32 6 [] Ok a4))&&(a7 gp s7 aa8 fu 2080 2080 7 [] Ol dh))&&(a7 gp s7 aa8 fu 0 0 7 [fl] Om a4)))&&((((a7 ft se sv ot 32 33 9 [] Oo eg)&&(a7 ft se sv ot 32 33 9 [63,fa] Oq dt))&&(a7 ft se sv ot 32 33 9 [63,fd,fa] Os ee))&&(a7 gz oa sk fk 32 32 9 [] Ou dv)))&&((((a7 gz oa sk fk gq 0x218628e2 9 [fl] Ov es)&&(a7 kk 336920576 20992000 jy 32 33 6 [] Ow ds))&&(a7 xi 38990318848 17716887552 jj 32 32 7 [] Ox ds))&&(a7 pg 39124533248 26306854912 jc 32 32 7 [] Oy ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 gz oa sk fk gm 0x921864921 9 [fl,fa] Oz dy)&&(a7 vg 201329026 570425900 jc gq 0x238e38e1 8 [] Pa dn))&&(a7 gz oa sk fk 32 32 9 [4032,fl,fa] Pb eh))&&(a7 xw 34493958272 12398363200 jj 32 32 8 [] Pf dp))&&((((a7 gf my rc js 32 32 9 [] Pg dv)&&(a7 gf my rc js 32 33 9 [fl] Ph ek))&&(a7 gf my rc js 32 33 9 [63,fl] Pi en))&&(a7 gf my rc js 32 33 9 [63,fl,fd] Pj eh)))&&((((a7 gn oc si fk 32 32 9 [] Pl dw)&&(a7 gn oc si fk 32 32 9 [4032] Pm dz))&&(a7 gn oc si fk 32 33 9 [63,4032] Pn el))&&(a7 gn oc si fk 32 33 9 [63,4032,fa] Po ep)))&&((((a7 tq oa 27397378624 fi 32 32 10 [] Pq dd)&&(a7 gr pt ra fq 32 32 10 [] Pr dd))&&(a7 ac8 202377602 581435948 fk 32 32 9 [] Pt dn))&&(a7 gw ui uu fi 32 32 10 [] Pu eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 ae3 336856450 55050325 gb gq 0x218648a4 9 [] Pv dx)&&(a7 gw ui uu fi 32 32 10 [fl] Pw dx))&&(a7 gw ui uu fi gk 0x258a58a28a4 10 [4032,fl] Px dr))&&(a7 ju 34762460288 28487885312 fk gq 0x228e28e1 8 [] Py dd))&&((((a7 jt yk sn jj 2080 2144 6 [] Qa a4)&&(a7 nd 39125519616 zg fk gm 0x8a29218a0 8 [] Qb dc))&&(a7 yg 38655756672 2156396544 pe 0 0 4 [] Qc dx))&&(a7 nh 38991302016 19910885376 fk 32 33 7 [] Qd dc)))&&((((a7 mf ym zx gb 32 32 9 [] Qf ds)&&(a7 gy ry sh fq 32 32 10 [4032] Qg ds))&&(a7 ye yn 2718064640 jc iq aa4 6 [] Qh dw))&&(a7 gy ry sh fq 32 32 10 [4032,fa] Qj ea)))&&((((a7 jt yk sn jj iq 0x238a2 7 [] Qk dr)&&(a7 gy ry sh fq 32 32 10 [4032,fd,fa] Qm dr))&&(a7 gp s7 aa8 fu gk 0x218218638e3 8 [] Qp dc))&&(a7 fw li ll fs re 0x218618628a49248a2 10 [] Qq dc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 iy yi zf fq gx 0x218a28a28648e2 10 [] Qr dc)&&(a7 zu 4497604992 11864113728 fk rd 0x8a08a2 8 [] Qs dc))&&(a7 jg jm zw fi je 0x8618a28a2922 10 [] Qt dc))&&(a7 fz ly mt fk 32 32 9 [] Qu dx))&&((((a7 fz ly mt fk 32 32 9 [4032] Qv ds)&&(a7 fz ly mt fk 32 32 9 [4032,fa] Qw ea))&&(a7 fz ly mt fk 32 32 9 [4032,fd,fa] Qx er))&&(a7 ib yv zy gi 32 32 8 [fa] Rb ee)))&&((((a7 ib yv zy gi 32 32 8 [fa,fe] Rc eg)&&(a7 ib yv zy gi 2080 2145 8 [63,fa,fe] Rd de))&&(a7 gc px rb fs 32 32 11 [] Rh eu))&&(a7 gc px rb fs 32 32 11 [63] Ri ef)))&&((((a7 gc px rb fs 32 32 11 [63,4032] Rj ev)&&(a7 gc px rb fs gk 0x218e38e38e3 11 [63,4032,fa] Rk ed))&&(a7 gc px rb fs 32 32 11 [63,4032,fd,fa] Rl ew))&&(a7 ng 38991626242 21001564213 fx 2080 2145 11 [] Rn dg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 fv kp kr fx 2080 2145 11 [fe] Ro dq)&&(a7 fv kp kr fx 2080 2146 11 [63,fe] Rp dl))&&(a7 fv kp kr fx 2080 2146 11 [63,fd,fe] Rq di))&&(a7 xe oc 28502917688 fs 32 32 10 [] Rr dj))&&((((a7 fv kp kr fx 2080 2080 11 [63,fd,fa,fe] Rs dj)&&(a7 fv kp kr fx 32 34 11 [63,4032,fd,fa,fe] Rt dk))&&(a7 fv kp kr fx 32 33 11 [63,4032,fd,fa,fe,fg] Ru df))&&(a7 fv kp kr fx 32 33 11 [63,4032,fd,fa,fe,fg,fp] Rv de)))&&((((a7 fv kp kr fx 32 33 11 [63,4032,fd,fa,fe,fg,fp,fh] Rw dd)&&(a7 fv kp kr fx 32 33 11 [63,4032,fd,fa,fe,fg,fp,fh,fm] Rx dg))&&(a7 7079643 263298 6816345 jj 32 32 7 [] Ry dk))&&(a7 gv ri sy fu 2080 2144 8 [] Rz dk)))&&((((a7 gv ri sy fu gm 0x8e18e28a2 8 [fg] Sa de)&&(a7 gv ri sy fu rd 0x8228a2 8 [fg,fh] Sb dd))&&(a7 gv ri sy fu 32 33 8 [fg,fh,fm] Sc dl))&&(a7 s3 vp 40370712 gi 32 32 7 [] Sd di)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 gv ri sy fu 32 32 8 [fd,fg,fh,fm] Se di)&&(a7 gv ri sy fu 32 33 8 [fd,fa,fg,fh,fm] Sf df))&&(a7 gv ri sy fu gq 0x218a28a2 8 [fd,fa,fg,fp,fh,fm] Sg a4))&&(a7 fw li ll fs iq aa4 9 [] Sh dq))&&((((a7 fw li ll fs 2080 2080 9 [63] Si di)&&(a7 fw li ll fs 2080 2080 9 [63,fa] Sj dl))&&(a7 fw li ll fs 32 32 9 [63,fd,fa] Sk dg))&&(a7 fw li ll fs 32 33 9 [63,fd,fa,fj] Sl dc)))&&((((a7 fw li ll fs 32 32 9 [63,fd,fa,ff,fj] Sm dk)&&(a7 fw li ll fs 32 32 9 [63,fd,fa,fg,ff,fj] Sn dm))&&(a7 fz ly mt fk gq 0x228618a2 8 [] Sp dj))&&(a7 ma 34762394752 za jc 32 32 7 [] Sq de)))&&((((a7 fz ly mt fk 2080 2080 8 [4032] Sr dq)&&(a7 fz ly mt fk 32 32 8 [63,4032] Ss di))&&(a7 fz ly mt fk 32 32 8 [63,4032,fa] Su dc))&&(a7 fz ly mt fk 32 32 8 [63,4032,fa,ff] Sv dl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a7 fz ly mt fk gq 0x238a28a2 8 [63,4032,fd,fa,ff] Sw a4)&&(a7 ad1 af0 564133929 16383 32 32 5 [] Sz dt))&&(a7 xu yp 9674346496 jj 32 33 6 [] Ta dl))&&(a7 xc yo 26858409984 0x3ffffffffffff iq 0x21861 8 [] Tb dt))&&((((a7 gl lj ml fy 32 32 12 [] Td ec)&&(a7 jz 38655823234 19340615732 fi 32 32 11 [] Te eb))&&(a7 gl lj ml fy 32 32 12 [fj] Tf eb))&&(a7 ab2 1379714 13267061 ab8 32 32 11 [] Tg ej)))&&((((a7 gl lj ml fy 32 32 12 [ff,fj] Th ej)&&(a7 gl lj ml fy 32 32 12 [fg,ff,fj] Ti du))&&(a7 gl lj ml fy 32 32 12 [fg,fp,ff,fj] Tj dv))&&(a7 yw my 28997906461 ag6 32 32 11 [] Tm du)))&&((((a7 gu pw py ii 32 32 12 [] Tn et)&&(a7 gu pw py ii 32 33 12 [63] To ex))&&(a7 gu pw py ii 32 33 12 [63,fd] Tp ey))&&(a7 tp 39125843970 29593628733 rn 32 32 13 [] Tt dg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a7 ac5 402721922 570597944 fk iq 0x22861 8 [] Tu de)&&(a7 nr 38856034688 11308032512 fk 32 33 8 [] Tv de))&&(a7 gr pt ra fq 32 33 10 [fl] Tx dn))&&(a7 gr pt ra fq 32 34 10 [4032,fl] Ty dp))&&((((a7 pf 39125581824 26321534976 fk gq 0x228e28a2 9 [] Tz ec)&&(a7 gr pt ra fq 32 32 10 [4032,fl,fa] Ua ee))&&(a7 iy yi zf fq 32 32 9 [] Uh dc))&&(a7 iy yi zf fq 32 32 9 [ff] Ui a4)))&&((((a7 kz yj yz fq 2080 2145 9 [] Uj dc)&&(a7 kz yj yz fq 32 32 9 [ff] Uk a4))&&(a7 ga jm lq gg 2080 2147 10 [] Ul de))&&(a7 xr 38857342976 12409372672 tc 32 32 8 [] Um dc)))&&((((a7 ga jm lq gg 2080 2145 10 [fh] Un dc)&&(a7 ga jm lq gg 2080 2145 10 [ff,fh] Uo dg))&&(a7 ga jm lq gg 2080 2147 10 [ff,fh,fj] Up dk))&&(a7 ga jm lq gg 32 35 10 [fg,ff,fh,fj] Uq dl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma F0:((((a7 af9 66690 6857240 jj 32 33 6 [] Ur dd)&&((a7 xf 34359807106 27932664376 af2 rd 0x8a28a0 9 [] Us dd)&&(a7 ga jm lq gg 32 32 10 [fd,fg,ff,fh,fj] Ut dm)))&&((a7 ga jm lq gg 32 33 10 [fd,fe,fg,ff,fh,fj] Uu df)&&(a7 ga jm lq gg im 0x8e38e38a59a6925964 10 [fd,fe,fg,fp,ff,fh,fj] Uv dh)))&&((a7 uq 4630513026 20451426389 fk gm 0x8238a28e1 7 [] Uw a4)&&(a7 ga jm lq gg gm 0x8a28a48a3 10 [fl,fd,fe,fg,fp,ff,fh,fj] Lj a4)))=true:=by decide +kernel
lemma s0:U mi dl 4:=e0 (O (G tF)) a6 (G (G q4))
lemma s1:U mr dd 4:=a3 (O (G tG)) s0
lemma g6:U ms dc 4:=a3 (N (G tG)) s1
lemma Il:U ms df 4:=a3 (O (F tG)) g6
lemma dG:U oq dl 4:=e0 (N (G tF)) a6 (F (G q4))
lemma Im:U ov dc 4:=a3 (N (F tG)) dG
lemma Ae:U kt dc 4:=a3 (O (H tG)) Im
lemma In:U tw dg 4:=a3 (N (H tG)) Ae
lemma Af:U rr dg 4:=a3 (O (E tG)) In
lemma P8:U pl dg 4:=a3 (N (E tG)) Af
lemma Z3:U ko dg 4:=a3 (O (G tH)) P8
lemma Hk:U ko de 4:=a3 (N (G tH)) Z3
lemma Hl:U mg de 4:=a3 (O (F tH)) Hk
lemma D0:U mz de 4:=a3 (N (F tH)) Hl
lemma cL:U ad2 de 4:=a3 (O (H tH)) D0
lemma Hm:U pb de 4:=a3 (N (H tH)) cL
lemma Z4:U vw de 4:=a3 (O (E tH)) Hm
lemma K2:U mn de 4:=a3 (N (E tH)) Z4
lemma Hn:U aa2 dd 4:=e0 (O (F tF)) a6 (H (G q4))
lemma Ho:U ab4 dk 4:=a3 (O (G vR)) Hn
lemma Hp:U tv dg 4:=a3 (N (G vR)) Ho
lemma Hq:U af7 dk 4:=a3 (O (F vR)) Hp
lemma Z5:U vh de 4:=a3 (N (F vR)) Hq
lemma Hr:U ag1 dk 4:=a3 (O (H vR)) Z5
lemma cM:U ae9 di 4:=a3 (N (H vR)) Hr
lemma K3:U iw dp 7:=e0 (N (F tF)) (I (a8 rF K2) (I (a8 rF Z5) (I (a8 qA cM) a6))) (E (G q4))
lemma K4:U ic dp 7:=a3 (N (G tI)) K3
lemma Hs:U ag3 dc 4:=a3 (N (F tI)) g6
lemma Ht:U ag2 dc 4:=a3 (O (H tI)) Im
lemma Hu:U sr dr 3:=e0 (O (H tF)) a6 (G (F q4))
lemma Hv:U uv dw 3:=a3 (N (H tI)) Hu
lemma Z6:U sc dw 3:=a3 (O (E tI)) Hv
lemma cN:U yy dr 7:=a3 (O (F sQ)) (a3 (N (G sQ)) (e0 (N (H tF)) (I (a8 (O (G sQ)) Hs) (I (a8 (O (G sQ)) Ht) (I (a3 (N (E tI)) Z6) a6))) (F (F q4))))
lemma cO:U zi dr 7:=a3 (N (F sQ)) cN
lemma cP:U ou ei 7:=a3 (N (H sQ)) (a3 (O (H sQ)) cO)
lemma Hw:U ou dp 7:=a3 (O (E sQ)) cP
lemma cQ:U wq dd 4:=e0 (O (E tF)) a6 (H (F q4))
lemma cR:U mb dd 4:=a3 (N (G tJ)) cQ
lemma Hx:U kj dm 4:=a3 (O (F tJ)) cR
lemma cS:U lv df 4:=a3 (N (F tJ)) Hx
lemma K5:U lv de 4:=a3 (O (H tJ)) cS
lemma Hy:U wz dw 3:=a3 (N (H tJ)) Hv
lemma Hz:U wy di 4:=a3 (N (E tJ)) K2
lemma cT:c5 uf 3:=v5 (N (E tF)) a6 (E (F q4))
lemma Ia:U iz dg 6:=e0 (O (G tK)) (I (b8 2047 cT) a6) (G (H q4))
lemma Ib:U iz di 6:=a3 (N (G tL)) Ia
lemma cU:U jq di 6:=a3 (O (F tL)) Ib
lemma cV:U wn dp 8:=e0 (N (G tK)) (I (a8 rF K5) (I (a3 (O (E tJ)) Hy) (I (a8 qA (a3 (O (G tL)) Hz)) (I (a8 qA Hz) (I (a8 qA cM) (I (a8 qA cU) a6)))))) (F (H q4))
lemma cW:U la dp 8:=a3 (N (F tL)) cV
lemma Ic:U wt dd 4:=a3 (N (H tL)) D0
lemma Z7:U aa3 dd 4:=a3 (O (E tL)) Ic
lemma Id:U aa0 dd 5:=e0 (O (F tK)) (I Z7 a6) (H (H q4))
lemma cX:U wk ei 3:=e0 (O (H tK)) a6 (G (E q4))
lemma Ie:U it dc 4:=a3 (N (F tM)) Hs
lemma cY:U lr dc 4:=a3 (O (H tM)) Ie
lemma Z8:U lr dd 4:=a3 (N (H tM)) cY
lemma P6:U kj dd 4:=a3 (O (E tM)) Z8
lemma If:U sg dd 5:=e0 (O (E tK)) (I P6 a6) (H (E q4))
lemma Z9:U mx di 4:=a3 (O (G pV)) K2
lemma Ig:U oq di 4:=a3 (N (G pV)) Z9
lemma K6:U rl de 4:=a3 (N (F pV)) K5
set_option maxHeartbeats 0 in
lemma q4B:a7 ac6 336858498 600309877 fi ag5 ag4 11 [] cI dz=true:=by decide +kernel
lemma Ih:U gw dv 11:=a3 (N (E pV)) (e0 (N (E tK)) (I (a8 sR Il) (I (a3 (O (G tI)) K3) (I (a3 (O (F tI)) K4) (I (a3 (N (E sQ)) Hw) (I (a3 (O (G tJ)) Hw) (I (a3 (O (H tL)) cW) (I (a8 sR (a3 (N (E tL)) Id)) (I (a8 sR (a3 (O (G tM)) (e0 (N (F tK)) (I Hn a6) (E (H q4))))) (I (a8 sR (a3 (N (G tM)) Id)) (I (a3 (O (F tM)) (e0 (N (H tK)) (I cX a6) (F (E q4)))) (I (a8 sR (a3 (N (E tM)) If)) (I (a8 vY (a3 (O (F pV)) Ig)) (I (a8 vY (a3 (O (H pV)) K6)) a6))))))))))))) q4B)
lemma Ii:U uc dd 4:=a3 (N (F tC)) Z8
lemma D1:U jl dd 4:=a3 (O (H tC)) Ii
lemma Aa:U it dd 4:=a3 (N (H tC)) D1
lemma cZ:U kn ds 8:=a3 (N (E tC)) (e0 (O (G tN)) (I (a3 (O (F tC)) cX) (I (a8 pS D1) (I (a8 pS Z8) (I (a8 pS Aa) a6)))) (E (E q4)))
lemma F6:U nx dd 5:=e0 (N (G tN)) a6 (G (G q5))
lemma Ab:U pa dc 5:=a3 (O (G rN)) F6
lemma dB:U zv dc 5:=a3 (N (G rN)) Ab
lemma dC:U aa6 dc 5:=a3 (O (F rN)) dB
lemma Ac:U pd dc 5:=a3 (N (F rN)) dC
lemma Ij:U ut dc 5:=a3 (O (H rN)) Ac
lemma Ik:U ug dc 5:=a3 (N (H rN)) Ij
lemma dD:U zn dc 5:=a3 (O (E rN)) Ij
lemma Ad:U vz dd 4:=a3 (N (E rN)) s1
lemma U9:U rs dm 4:=a3 (O (G uY)) Ad
lemma De:U mb dm 4:=a3 (N (G uY)) U9
lemma Ux:U mi dm 4:=a3 (O (F uY)) U9
lemma Df:U lc dr 8:=e0 (O (F tN)) (I (a8 q4J dD) (I (a8 pW De) (I (a8 pW Ux) a6))) (F (G q5))
lemma Uy:U lf ds 8:=a3 (N (H uY)) Df
lemma V0:U jk ds 8:=a3 (O (E uY)) Uy
lemma N7:U po dc 5:=a3 (N (E uY)) Ik
lemma V1:U su dc 5:=a3 (O (G rO)) N7
lemma Dg:U wu dc 5:=a3 (N (G rO)) V1
lemma Uz:c5 wp 4:=v5 (N (F tN)) (I (d4 (a3 (O (F rO)) (b5 cT))) a6) (H (G q5))
lemma Dh:U ow dc 7:=e0 (O (H tN)) (I Dg (I (b8 3839 Uz) a6)) (E (G q5))
lemma V2:U mq dc 7:=a3 (N (F rO)) Dh
lemma N8:U lh dc 7:=a3 (O (H rO)) V2
lemma N9:U kn dc 7:=a3 (N (H rO)) N8
lemma Va:U ur dc 3:=e0 (N (H tN)) a6 (G (F q5))
lemma Vb:U yd dc 3:=a3 (N (E rO)) (a3 (O (E rO)) Va)
lemma Vc:U xd dc 5:=a3 (N (G pX)) (e0 (O (E tN)) (I (a3 (O (G pX)) Va) a6) (F (F q5)))
lemma Vd:U xt dc 5:=a3 (O (F pX)) Vc
lemma Ve:U mf dc 8:=e0 (N (E tN)) (I N7 (I N9 (I Ab (I Vb (I Vd a6))))) (H (F q5))
lemma Vf:U xz dc 8:=a3 (N (F pX)) Ve
lemma Di:U jg ds 11:=e0 (O (G tO)) (I cZ (I (a8 vC Ac) (I (a8 vC Ik) (I V0 (I Uy (I (a8 vC Vf) a6)))))) (E (F q5))
lemma O0:U nv dt 7:=e0 (N (G tO)) (I (a8 vD D0) (I (a8 q4I (a3 (O (E pX)) dG)) a6)) (G (H q5))
lemma V3:U jr dt 7:=a3 (N (G tD)) O0
lemma Vg:U ad0 dn 7:=a3 (O (F tD)) V3
lemma Vh:U pb df 4:=a3 (N (F tD)) Hm
lemma Dj:U wx dj 4:=a3 (O (H tD)) Vh
lemma Dk:U kt dd 4:=a3 (N (E tD)) Ae
lemma I3:U iv dd 6:=e0 (O (F tO)) (I Dk a6) (F (H q5))
lemma Dl:U mj df 6:=a3 (O (G rP)) I3
lemma Dm:U ji df 6:=a3 (N (G rP)) Dl
lemma O1:U ji dq 6:=a3 (O (F rP)) Dm
lemma Dn:U os dk 6:=a3 (N (F rP)) O1
lemma Vi:U mu dk 6:=a3 (O (H rP)) Dn
lemma I4:U iw de 6:=a3 (N (H rP)) Vi
lemma Do:c5 ky 5:=v5 (N (F tO)) a6 (H (H q5))
lemma Dp:c5 ab3 5:=d4 (a3 (O (E rP)) (b5 Do))
lemma O2:c5 mu 5:=d4 (a3 (N (E rP)) (b5 Dp))
lemma Vj:U ab5 dj 6:=e0 (O (H tO)) (I (b8 4093 O2) a6) (E (H q5))
set_option maxHeartbeats 0 in
lemma mQ:a7 jp 134482050 598213225 js gx 0x238e59658a5962 10 [] Mk dn=true:=by decide +kernel
lemma Dq:U kg dn 10:=a3 (O (F vS)) (e0 (N (H tO)) (I Vg (I (a8 rQ Z5) (I (a8 vT (a3 (N (H tD)) Dj)) (I (a3 (O (E tD)) Vg) (I (a8 vT Dj) (I (a8 rQ cL) (I (a8 rQ Hm) (I (a8 rQ I4) (I (a8 vT Vj) a6))))))))) mQ)
lemma V4:U jf eb 10:=a3 (N (H vS)) Dq
lemma Vk:U nf ey 10:=a3 (O (E vS)) V4
lemma Vl:U oo de 5:=e0 (O (E tO)) a6 (G (E q5))
lemma Vm:U jr de 5:=a3 (O (G tP)) Vl
lemma Vn:U jr dj 5:=a3 (N (G tP)) Vm
lemma Dr:U wr dd 5:=a3 (O (F tP)) Vn
lemma Ds:U lm dd 6:=e0 (N (E tO)) (I Dr a6) (F (E q5))
lemma Vo:U lm df 6:=a3 (N (F tP)) Ds
lemma Vp:U ke dd 6:=a3 (N (H tP)) I3
lemma I5:U s8 dd 4:=a3 (O (E tP)) Ic
lemma Vq:U kc dd 8:=e0 (O (G tQ)) (I I3 (I Vp (I (a3 (N (E tP)) I5) (I I5 (I (a3 (O (G tR)) I5) (I Dk a6)))))) (H (E q5))
lemma V5:U ib di 8:=a3 (N (G tR)) Vq
lemma Dt:U ud df 8:=a3 (O (F tR)) V5
lemma Du:U oi df 8:=a3 (N (F tR)) Dt
lemma Vr:U oz df 8:=a3 (O (H tR)) Du
lemma Dv:U ok dc 4:=a3 (N (H tR)) Ae
lemma Vs:U zm df 4:=a3 (O (E tR)) Dv
lemma Vt:U ix dk 9:=a3 (N (E tR)) (e0 (N (G tQ)) (I Dm (I Dl (I Vo (I (a3 (O (H tP)) Im) (I Vr (I Vs a6)))))) (E (E q5)))
lemma Vu:U it dm 4:=a3 (O (F sS)) Hx
lemma Vv:U jl dh 4:=a3 (N (F sS)) Vu
lemma Dw:U vz dh 4:=a3 (O (H sS)) Vv
lemma O3:U lr dh 4:=a3 (N (H sS)) Dw
lemma Vw:U s4 dh 4:=a3 (O (E sS)) O3
lemma Vx:U zo dy 7:=a3 (N (E sS)) Hw
set_option maxHeartbeats 0 in
lemma mR:a7 km 469828992 33612288 gi 32 33 7 [] Mq dd=true:=by decide +kernel
lemma C7:U km dd 7:=e0 (O (F tQ)) (I F6 a6) mR
lemma Vy:U fr dr 9:=a3 (O (H qY)) (e0 (c8 (F rE) (F (G qB))) (I (a8 (O (F qY)) O3) (I (a8 (O (F qY)) Vw) (I (a8 (N (F qY)) F6) (I (a3 (O (G qY)) Vx) (I (a3 (N (G qY)) Vx) (I (a8 (N (F qY)) C7) a6)))))) (F (G q6)))
lemma V6:c5 mh 5:=d4 (a3 (N (E qY)) (b5 O2))
lemma Vz:c5 ji 5:=d4 (a3 (O (G rR)) (b5 V6))
lemma Wa:c5 s9 5:=d4 (a3 (N (G rR)) (b5 Vz))
lemma V7:c5 lx 5:=d4 (a3 (O (F rR)) (b5 Wa))
lemma V8:c5 vu 5:=d4 (a3 (N (F rR)) (b5 V7))
lemma I6:c5 rh 5:=d4 (a3 (O (H rR)) (b5 V8))
lemma C8:c5 ir 5:=d4 (a3 (N (H rR)) (b5 I6))
lemma I7:c5 lw 5:=d4 (a3 (O (E rR)) (b5 C8))
lemma I8:c5 mw 5:=d4 (a3 (N (E rR)) (b5 Dp))
lemma F1:c5 lg 4:=v5 (N (F tQ)) a6 (F (F q6))
lemma Dx:c5 ua 4:=d4 (a3 (O (G rS)) (b5 F1))
lemma O4:c5 s5 4:=d4 (a3 (N (G rS)) (b5 Dx))
lemma B2:c5 ks 4:=d4 (a3 (O (F rS)) (b5 O4))
lemma Wb:c5 zj 4:=d4 (a3 (N (F rS)) (b5 B2))
lemma V9:c5 St 4:=d4 (a3 (O (H rS)) (b5 Wb))
lemma Dy:c5 wo 4:=d4 (a3 (N (H rS)) (b5 V9))
lemma W0:c5 vs 4:=d4 (a3 (O (E rS)) (b5 Dy))
lemma Wc:c5 ae7 4:=d4 (a3 (N (E rS)) (b5 W0))
lemma W1:c5 vv 4:=d4 (a3 (O (G rT)) (b5 Wc))
lemma O5:c5 wc 4:=d4 (a3 (N (G rT)) (b5 W1))
lemma I9:c5 rk 4:=d4 (a3 (O (F rT)) (b5 O5))
lemma W2:c5 pu 3:=v5 (O (H tQ)) a6 (H (F q6))
lemma Wd:c5 ad9 3:=d4 (a3 (N (H rT)) (b5 (d4 (a3 (O (H rT)) (b5 (d4 (a3 (N (F rT)) (b5 W2))))))))
lemma We:c5 ae8 3:=d4 (a3 (O (E rT)) (b5 Wd))
lemma Wf:c5 af1 3:=d4 (a3 (N (E rT)) (b5 We))
lemma Wg:c5 aa5 3:=d4 (a3 (O (G rU)) (b5 Wf))
lemma Dz:c5 um 3:=d4 (a3 (N (G rU)) (b5 Wg))
lemma W3:U ln dh 6:=e0 (N (H tQ)) (I (b8 4091 I9) (I (b8 4091 (d4 (a3 (O (F rU)) (b5 Dz)))) (I (b8 4091 (d4 (a3 (N (F rU)) (b5 Wg)))) a6))) (E (F q6))
lemma O6:U jo de 6:=a3 (O (H rU)) W3
lemma Ea:U vf de 6:=a3 (N (H rU)) O6
lemma Eb:c5 uo 3:=d4 (a3 (O (E rU)) (b5 Dz))
lemma Wh:c5 6923904 3:=d4 (a3 (N (E rU)) (b5 Eb))
lemma Ec:U il dm 6:=a3 (O (G rV)) W3
lemma Wi:U ad7 dl 6:=a3 (O (F rV)) (a3 (N (G rV)) Ec)
lemma Ed:c5 kh 5:=v5 (N (E tQ)) (I B2 a6) (H (H q6))
lemma Wj:c5 oj 5:=d4 (a3 (N (H rV)) (b5 Ed))
lemma Ee:c5 oe 5:=d4 (a3 (O (E rV)) (b5 Wj))
lemma Wk:c5 3728256 3:=d4 (a3 (O (G qZ)) (b5 Wh))
set_option maxHeartbeats 0 in
lemma mS:a7 ik ad6 40428032 gb gm 0x9228628e3 8 [fd] Nb de=true:=by decide +kernel
lemma Wl:U fr de 8:=a3 (O (H qZ)) (a3 (N (F qZ)) (m2 (d7 fd vZ (d5 (c8 (F rE) (F (F qB))) (I (a8 vD Ea) (I (b8 3575 Wh) (I (a8 q4I Wi) a6))) (G (H q6))) (d6 (O (F qZ)) (d5 (c8 (F rE) (H (F qB))) (I K6 (I K5 (I (b8 3583 (d4 (a3 (O (H rV)) (b5 (d4 (a3 (N (F rV)) (b5 (v5 (O (E tQ)) (I B2 a6) (F (H q6)))))))))) (I Ea (I (b8 3583 (d4 (a3 (N (E rV)) (b5 Ee)))) (I (b8 3583 Wk) a6)))))) mS)))))
lemma W4:U il dd 6:=e0 (O (G tS)) (I (b8 3071 B2) (I F6 a6)) (E (H q6))
lemma Wm:U fr dd 8:=e0 (c8 vE (E (F qB))) (I (b8 3071 Ed) (I Aa (I P6 (I W4 (I C7 a6))))) (G (E q6))
lemma O7:U s2 dc 7:=a3 (O (G rG)) C7
lemma W5:U kh dc 7:=a3 (N (G rG)) O7
set_option maxHeartbeats 0 in
lemma mT:a7 fr ox oh gb gq 0x218e3923 8 [4032,fl,fa,ff,fh] Nh dm=true:=by decide +kernel
lemma Wn:c5 og 4:=d4 (a3 (O (G pE)) (b5 V9))
set_option maxHeartbeats 0 in
lemma mU:a7 fr ox oh gb gm 0x8a38e38e2 8 [4032,fl,fa,fe,ff,fm] Nk a4=true:=by decide +kernel
lemma Wo:c5 fr 8:=d4 (m2 (d7 fl vF (n9 [] (a3 (N (H qZ)) Wl)) (d6 qK (d7 fa rH (n9 [fl] (a3 (O (E qZ)) Wm)) (d6 (O (F pF)) (d7 4032 vG (n9 [fl,fa] (a3 (N (E qZ)) Wm)) (d6 (O (G pF)) (d7 fe vH (d7 ff (O (E rG)) (d5 (c8 vE (G (H qB))) (I (a8 q4J W5) a6) (F (E q6))) (d6 (N (E rG)) (d7 fh (O (H rG)) (d5 (c8 vE (F (H qB))) (I (b8 3551 Eb) (I (a8 (O (F rG)) Ec) (I (a8 (N (F rG)) O6) a6))) (H (E q6))) (d6 (N (H rG)) (d5 (c8 vE (H (H qB))) (I (b8 4063 B2) (I (b8 4063 Dz) (I Hx (I Vu (I Ec a6))))) mT))))) (d6 wA (d7 ff qW (d5 (c8 vE (E (H qB))) (I W5 a6) (E (E q6))) (d6 (O (H pE)) (d7 fm vI (d5 (c8 vE (G (E qB))) (I C7 a6) (G (G q7))) (d6 (O (F pE)) (d5 (c8 vE (F (E qB))) (I (b5 Ee) (I (b5 B2) (I (b5 Wb) (I (b5 Wn) (I (b5 I9) (I (b5 Wj) a6)))))) mU))))))))))))))
lemma J0:c5 ik 8:=d4 (a3 (N (H pF)) (b5 Wo))
lemma Ef:U ol df 6:=a3 (O (E pF)) Ia
lemma Eg:U kk dd 6:=a3 (N (E pF)) Ef
lemma J1:c5 mo 5:=d4 (a3 (N (G qQ)) (b5 I7))
lemma O8:c5 jh 5:=d4 (a3 (O (F qQ)) (b5 Do))
lemma Eh:c5 wm 4:=d4 (a3 (N (F qQ)) (b5 B2))
lemma W6:U nt dd 7:=e0 (N (G tS)) (I (b8 3071 J1) (I (b8 3071 O8) (I (b8 3071 Eh) (I (a3 (O (H qQ)) Vh) (I Ic a6))))) (F (G q7))
lemma O9:U ix dd 8:=e0 (O (F tS)) (I W6 (I (b8 3071 I8) (I (b8 3071 I7) (I F6 a6)))) (H (G q7))
lemma Wp:U fo dd 10:=e0 (c8 tT (H (E qB))) (I (b8 3071 I7) (I (b8 3071 I8) (I (b8 3071 J0) (I (a3 (O (G qQ)) Eg) (I Eg (I W6 (I C7 (I O9 a6)))))))) (E (G q7))
lemma Wq:U gh di 10:=a3 (N (H qQ)) Wp
lemma Wr:U ki eh 7:=a3 (N (E qQ)) V3
lemma Ws:U ki dd 5:=a3 (O (G qR)) Dr
lemma W7:U jn dd 8:=e0 (N (F tS)) (I Aa (I Ws (I Ad a6))) (F (F q7))
lemma Wt:c5 mj 5:=d4 (a3 (O (F qR)) (b5 V7))
lemma Wu:U kq dd 8:=e0 (O (H tS)) (I P6 (I (b8 3071 (d4 (a3 (N (G qR)) (b5 I6)))) (I (b8 3071 I6) (I (b8 3071 Wt) (I Ws a6))))) (H (F q7))
lemma J2:c5 jq 5:=v5 (N (H tS)) a6 (E (F q7))
lemma Ei:c5 uk 3:=d4 (a3 (N (F qR)) (b5 W2))
lemma W8:c5 lk 6:=v5 (O (E tS)) (I J2 (I (d4 (a3 (O (H qR)) (b5 Ei))) (I B2 a6))) (G (H q7))
set_option maxHeartbeats 0 in
lemma mV:a7 gh ti sj fi gx 0x259648e3861962 10 [63,4032,fl,fa,fe] Nt dd=true:=by decide +kernel
lemma Ej:U gh dd 10:=m2 (d7 63 (N (H pT)) (d5 (c8 wB (G (G qB))) (I (a8 (N (G sS)) (a3 (O (G sS)) Vt)) a6) (G (G q6))) (d6 sT (d7 fl wC (d5 (c8 wB (H (G qB))) (I (a3 (N (H qY)) Vy) a6) (H (G q6))) (d6 (O (H pT)) (d7 4032 (N (G pT)) (d5 (c8 wB (G (F qB))) (I (a3 (O (E qY)) (e0 (c8 (H rE) (E (G qB))) (I V0 a6) (E (G q6)))) a6) (G (F q6))) (d6 (O (F pT)) (d7 fa (N (E qR)) (n9 [63,4032,fl] (a8 vJ Wq)) (d6 (O (G pT)) (d7 fe wD (d5 (c8 wB (E (E qB))) (I Wr a6) (G (F q7))) (d6 (O (E qR)) (d5 (c8 wB (G (G qC))) (I C7 (I Ad (I W7 (I Wu (I W4 (I (b8 3071 W8) (I (b8 3071 I6) (I s1 (I P6 a6))))))))) mV)))))))))))
lemma J3:U fo di 10:=a3 (N (E pT)) Ej
lemma W9:U fo dj 10:=a3 (O (G rW)) J3
lemma Ek:U ro dg 7:=e0 (O (G tU)) (I Ia a6) (H (H q7))
lemma Wv:U ad8 df 4:=a3 (N (H rW)) Hp
lemma Ww:U ad3 df 9:=a3 (N (E rW)) (e0 (N (G tU)) (I cS (I Vs (I (a3 (N (G rW)) Il) (I Il (I (a3 (O (F rW)) Dl) (I Ef (I (a3 (N (F rW)) (e0 (N (E tS)) (I D1 (I Z8 (I Vp a6))) (F (H q7)))) (I (a3 (O (H rW)) Ek) (I Wv (I (a3 (O (E rW)) Ho) a6)))))))))) (E (H q7)))
lemma Wx:U ad4 df 9:=a3 (O (G tE)) Ww
lemma Wy:U kl df 10:=e0 (O (F tU)) (I Ww (I Wx a6)) (G (E q7))
lemma El:U fo dl 10:=a3 (N (G tE)) Wy
lemma Em:U lp dn 5:=e0 (N (F tU)) a6 (F (E q7))
lemma Wz:U og dn 5:=a3 (N (F tE)) Em
lemma X0:U jo dn 7:=e0 (O (H tU)) (I Wz a6) (H (E q7))
lemma En:c5 ol 5:=d4 (a3 (O (F qS)) (b5 J2))
lemma Xa:c5 wd 5:=d4 (a3 (N (F qS)) (b5 En))
lemma X1:c5 th 5:=d4 (a3 (O (H qS)) (b5 Xa))
lemma Eo:c5 kk 5:=d4 (a3 (N (H qS)) (b5 X1))
lemma J4:U jk dc 7:=e0 (O (E tU)) (I Ac (I Dg (I Ab a6))) (F (G q8))
set_option maxHeartbeats 0 in
lemma mW:a7 fo oy rm fi je 0x8a28a2965924 10 [4032,fl,fd,fa] Od dc=true:=by decide +kernel
lemma Xb:U fo dc 10:=m2 (d7 fl (O (H pO)) (d5 (c8 tT (F (G qC))) (I (a3 (O (E tE)) (e0 (N (H tU)) (I (a3 (O (F tE)) Em) (I Wz (I Em (I X0 (I (a3 (O (H tE)) X0) (I (a3 (N (H tE)) X0) a6)))))) (E (E q7)))) a6) (G (G q8))) (d6 qK (d7 4032 (O tV) (n9 [fl] (a8 pY W9)) (d6 (N tV) (d7 fa (O vU) (n9 [4032,fl] (a8 (O (G qS)) J3)) (d6 (N vU) (d7 fd wE (n9 [4032,fl,fa] (a8 (N (G qS)) El)) (d6 (N (E qS)) (d5 (c8 tT (H (G qC))) (I (b8 3839 Eo) (I (b8 3839 X1) (I (b8 3839 O5) (I (b8 3839 W1) (I J4 (I O7 (I Dh (I V2 a6)))))))) mW)))))))))
lemma Xc:c5 aa7 4:=d4 (a3 (N (H pO)) (b5 O4))
lemma Xd:c5 lp 4:=d4 (a3 (O (E pO)) (b5 Xc))
lemma Xe:U ae1 dh 8:=a3 (N (G rX)) (e0 (N (E tU)) (I (b8 3583 Ei) (I (b8 3583 Xd) (I K6 (I (b8 3583 En) (I (b8 3583 (d4 (a3 (N (E pO)) (b5 V8)))) (I (b8 3583 W8) (I (a3 (O (G rX)) O6) a6))))))) (H (G q8)))
lemma Xf:U ad5 dh 8:=a3 (O (F rX)) Xe
lemma Ep:U uy de 6:=a3 (N (F rX)) Ds
lemma X2:U rt de 6:=a3 (O (H rX)) Ep
lemma X3:U rv de 6:=a3 (N (H rX)) X2
lemma X4:U ie dd 8:=e0 (O (G tW)) (I cQ (I cR (I (a3 (O (E rX)) X3) a6))) (E (G q8))
lemma P0:U gp de 8:=a3 (N (E rX)) X4
lemma Eq:U wv de 6:=a3 (O (G rA)) Ep
set_option maxHeartbeats 0 in
lemma mX:a7 fo oy rm fi gm 0x8e1861923 10 [] Og em=true:=by decide +kernel
lemma X5:c5 vn 6:=d4 (a3 (N (F rA)) (b5 W8))
lemma Er:c5 rj 6:=d4 (a3 (O (H rA)) (b5 X5))
lemma Es:c5 vq 6:=d4 (a3 (N (H rA)) (b5 Er))
lemma X6:c5 vr 6:=d4 (a3 (O (E rA)) (b5 Es))
lemma Et:c5 af8 6:=d4 (a3 (N (E rA)) (b5 X6))
set_option maxHeartbeats 0 in
lemma mY:a7 fo oy rm fi gk 0x24921965863 10 [4032,fl,fd,fa] Oh de=true:=by decide +kernel
lemma Eu:U fo de 10:=m2 (d7 fl (O (F qD)) (d5 (c8 tT (E (G qC))) (I (a8 q4K Ea) (I (b8 3579 I7) (I (a8 vK Xf) (I (a8 q4K P0) (I (b8 3579 J0) (I (a8 q4K Eq) a6)))))) mX) (d6 qK (d7 4032 (N (G qD)) (n9 [fl] (a8 vT W9)) (d6 (N tV) (d7 fa vL (n9 [4032,fl] (a8 qA J3)) (d6 (N vU) (d7 fd vZ (n9 [4032,fl,fa] (a8 q4I El)) (d6 (N (E qS)) (d5 (c8 tT (G (F qC))) (I (b8 3583 Et) (I P0 (I K5 (I K6 (I (b8 3583 J0) (I (b8 3583 I7) (I (b8 3583 J1) a6))))))) mY)))))))))
lemma Xg:U fo df 10:=a3 (N (F qD)) Eu
lemma X7:U tg dh 6:=a3 (N (H qD)) W3
lemma Ev:U pc dh 6:=a3 (O (E qD)) X7
lemma Xh:U s6 dh 6:=a3 (N (E qD)) X7
set_option maxHeartbeats 0 in
lemma mZ:a7 fo oy rm fi re 0x218e58669668e4961 10 [4032,fd,fa,fg,fp,ff,fh,fm] Oj dh=true:=by decide +kernel
lemma Xi:c5 mq 6:=v5 (N (G tW)) (I O8 a6) (F (F q8))
lemma Ew:c5 gp 7:=d4 (m2 (d7 fl vF (d5 (c8 (H rE) (E (F qC))) (I Ev (I Xh a6)) (H (F q8))) (d6 qK (d5 (c8 (H rE) (G (H qC))) a6 (E (F q8))))))
set_option maxHeartbeats 0 in
lemma nA:a7 fo oy rm fi lu L4 10 [4032,fl,fd,fa,fg,fp,ff,fh,fm] On a4=true:=by decide +kernel
lemma Ey:c5 fo 10:=d4 (m2 (d7 4032 vG (n9 [] W9) (d6 sU (d7 fa rH (n9 [4032] J3) (d6 wF (d7 fd rI (n9 [4032,fa] El) (d6 wG (d7 ff qW (n9 [4032,fd,fa] Xb) (d6 (N (G pM)) (d7 fm vI (n9 [4032,fd,fa,ff] Wp) (d6 (O (G pM)) (d7 fp vM (n9 [4032,fd,fa,ff,fm] Xg) (d6 (N (E pP)) (d7 fh vN (n9 [4032,fd,fa,fp,ff,fm] Eu) (d6 (N (H pP)) (d7 fg sV (d5 (c8 tT (F (F qC))) (I Vt a6) (G (F q8))) (d6 (N (F pP)) (d7 fl vF (d5 (c8 tT (H (F qC))) (I Xe (I (b8 4091 I9) (I (b8 4091 (d4 (a3 (O (H qD)) (b5 Ed)))) (I Ev (I (b8 4091 Wf) (I O3 (I (b8 4091 We) (I (b8 4091 J0) (I Vw (I Xh (I Xf a6))))))))))) mZ) (d6 (N (G pP)) (d5 (c8 tT (F (H qC))) (I (b5 Eo) (I (b5 X1) (I (b5 I8) (I (b5 I7) (I (b5 O8) (I (b5 J1) (I (b5 W1) (I (b5 O5) (I (b5 I9) (I (b5 J0) (I (b5 (d4 (a3 (O (G pP)) (b5 Xi)))) (I (b5 Ew) (I (b5 Eh) (I (b5 Dy) (I (b5 V9) (I (b5 Et) (I (b5 X6) a6))))))))))))))))) nA))))))))))))))))))))
lemma z7:c5 kx 10:=d4 (a3 (O (E pM)) (b5 Ey))
lemma P1:c5 gh 10:=d4 (a3 (N (E pM)) (b5 z7))
lemma F3:c5 kl 10:=d4 (a3 (O (G rY)) (b5 P1))
lemma Xj:U ru eg 7:=a3 (N (G rY)) O0
lemma Xk:U ny di 4:=a3 (O (F rY)) Z9
lemma Ez:U ww de 4:=a3 (N (F rY)) D0
lemma Xl:U ny dm 4:=a3 (N (H rY)) Xk
lemma Fa:U nz dm 4:=a3 (O (E rY)) Xl
lemma nB:a7 ft se sv ot im 0x924924924924924924 9 [63] Op dp=true:=by decide +kernel
lemma Fb:U oo dt 7:=a3 (N (F qT)) V3
lemma Xm:U ru ee 7:=a3 (O (H qT)) Fb
set_option maxHeartbeats 0 in
lemma nC:a7 ft se sv ot gx 0x228a2924924924 9 [63,fd,fa,fe] Ot de=true:=by decide +kernel
lemma C9:U ft de 9:=m2 (d7 63 (N (G rB)) (d5 (c8 wH (H (H qC))) (I Xj a6) (G (H q8))) (d6 sT (d7 fa vL (d5 (c8 wH (E (H qC))) (I (a8 rF K2) (I (a8 qA Xk) (I (a8 rF D0) (I (a8 rF Hl) (I (a8 rF Hk) (I (a8 qA Ig) (I (a8 rF Z4) (I (a8 qA Z9) (I (a8 rF Ez) (I (a8 qA (a3 (O (H rY)) Ig)) (I (a8 qA (a3 (N (E rY)) Fa)) (I (a8 qA (a3 (O (F qT)) (a3 (N (G qT)) (a3 (O (G qT)) Hz)))) a6)))))))))))) nB) (d6 (O (G rB)) (d7 fd vZ (d5 (c8 wH (G (E qC))) (I Fb a6) (F (H q8))) (d6 (N (E qT)) (d7 fe wI (d5 (c8 wH (F (E qC))) (I Xm a6) (H (H q8))) (d6 (O (E qT)) (d5 (c8 wH (H (E qC))) (I D0 (I Hl (I Hk (I Z4 (I Ez (I K2 (I X3 (I X2 (I Ep a6))))))))) nC)))))))))
lemma Fc:U ia dd 9:=a3 (O (F rB)) C9
lemma Fd:U kd dd 6:=a3 (O (H rB)) Eg
lemma Fe:U vx dd 7:=a3 (N (H rB)) C7
lemma Xn:U oj dj 7:=a3 (O (E rB)) C7
lemma Xo:U kk ds 6:=e0 (O (F tW)) (I (a8 vC (a3 (N (G qL)) D1)) a6) (F (E q8))
lemma Xp:U kd ds 6:=a3 (O (F qL)) Xo
lemma Xq:U ac9 de 4:=a3 (N (H qL)) K6
lemma Ff:U vg dn 8:=e0 (N (H tW)) (I (a8 rQ I4) (I (a8 rQ Z5) (I (a8 rQ Xq) (I (a8 rQ K6) (I (a8 vT (a3 (N (E qL)) (a3 (O (E qL)) Dj))) a6))))) (F (G q9))
lemma Xr:U ma dn 8:=a3 (O (G rZ)) Ff
lemma Fg:c5 iz 5:=d4 (a3 (O (F rZ)) (b5 J2))
lemma nD:a7 gz oa sk fk gm 0x8a19248e3 9 [4032,fl,fa,fe] Pc dd=true:=by decide +kernel
lemma Fh:U gz dd 9:=m2 (d7 fl wC (d5 (c8 sW (E (E qC))) (I (a3 (N (F rB)) cV) a6) (E (H q8))) (d6 qK (d7 fa (N (E qR)) (d5 (c8 sW (G (G qE))) (I (a8 vJ Ib) (I (b8 3055 C8) (I (a8 sX Fd) (I (a8 sX Fe) (I (a8 vJ (a3 (N (E rB)) Xn)) a6))))) (G (E q8))) (d6 (O (F pF)) (d7 4032 (N (G pT)) (d5 (c8 sW (F (G qE))) (I (a8 pS Fe) (I (a8 pS D1) (I (a8 pS Aa) (I (a3 (N (F qL)) (e0 (N (F tW)) (I Xp a6) (H (E q8)))) (I (a3 (O (H qL)) (e0 (O (H tW)) (I Xp a6) (E (E q8)))) (I (a8 pS Ii) a6)))))) (G (G q9))) (d6 (O (G pF)) (d7 fe wD (d5 (c8 sW (H (G qE))) (I (a3 (N (G rZ)) Xr) a6) (H (G q9))) (d6 wA (d5 (c8 sW (E (G qE))) (I (b8 3071 Fg) (I (b8 3071 C8) (I P6 (I D1 (I Fe (I Fd a6)))))) nD)))))))))
abbrev Ln:=k6 b6 gj Pd es
abbrev mB:=t4 b6 gj ig fb gm
abbrev oM:List g4:=[⟨0,BE 0x9248e38e3 (f9 Ln),Ln⟩]
lemma nE:oM.all (mB 14)=true:=by decide +kernel
lemma X8:U mw dl 6:=a3 (N (F rZ)) I3
lemma Xs:U lw dl 6:=a3 (O (H rZ)) X8
set_option maxHeartbeats 0 in
lemma nF:a7 ix ae0 57193024 fu gk 0x239238e38a5 10 [] Pe dt=true:=by decide +kernel
lemma Fi:U ix dt 10:=e0 (O (E tW)) (I (a8 vD Ez) (I V3 (I (a8 q4I X8) (I (a8 q4I (a3 (N (H rZ)) Xs)) (I (a8 q4I Xs) (I (a8 q4I (a3 (O (E rZ)) Id)) (I (a8 q4I Wi) a6))))))) nF
lemma X9:U ku eg 10:=a3 (N (E rZ)) Fi
lemma Xt:U ja ev 10:=a3 (O (G sA)) X9
lemma Fj:U jw dh 9:=a3 (O (F sA)) C9
lemma Xu:U ia di 9:=a3 (N (F sA)) Fj
lemma Fk:U np du 7:=a3 (N (H sA)) O0
lemma Xv:U ki du 7:=a3 (O (E sA)) Fk
lemma Fl:U ag0 du 7:=a3 (N (E sA)) Xv
lemma Fm:U rf du 7:=a3 (O (G sB)) Fl
lemma nG:a7 gf my rc js gk 0x22924924922 9 [63,fl,fd,fe] Pk dd=true:=by decide +kernel
lemma Fn:U gf dd 9:=m2 (d7 fl wC (d5 (c8 vV (F (F qE))) (I (a3 (O (H sA)) (e0 (N (E tW)) (I K4 a6) (E (G q9)))) a6) (G (F q9))) (d6 qK (d7 63 (N (H pT)) (d5 (c8 vV (H (F qE))) (I (a3 (N (G sB)) Fm) a6) (F (F q9))) (d6 (N (G sC)) (d7 fd (N (E sB)) (d5 (c8 vV (E (F qE))) (I (a3 (O (F sB)) Fb) a6) (H (F q9))) (d6 (O (G sC)) (d7 fe wD (d5 (c8 vV (G (H qE))) (I Wr a6) (E (F q9))) (d6 (O (E sB)) (d5 (c8 vV (F (H qE))) (I I3 (I Hn (I (a3 (N (F sB)) Z7) (I Dk (I Z7 (I (a3 (O (H sB)) Z7) (I (a3 (N (H sB)) Ds) a6))))))) nG)))))))))
lemma Fo:U gf df 9:=a3 (O (F sC)) Fn
lemma Fp:U jp dl 9:=a3 (N (F sC)) Fo
lemma Fq:U jp de 9:=a3 (O (H sC)) Fp
lemma J5:c5 ij 5:=d4 (a3 (N (F sD)) (b5 O2))
lemma P2:c5 ic 5:=d4 (a3 (O (H sD)) (b5 J5))
lemma Xw:U jq df 6:=a3 (N (H sD)) Ef
lemma Xx:c5 iw 5:=d4 (a3 (O (E sD)) (b5 P2))
set_option maxHeartbeats 0 in
lemma nH:a7 gn oc si fk gk 0x249249238a3 9 [63,4032,fa,fe] Pp df=true:=by decide +kernel
lemma Xy:U mv dd 9:=a3 (N (G sE)) (m2 (d7 4032 (O (G sE)) (d5 (c8 wJ (H (H qE))) (I (a3 (N (E sC)) Df) a6) (G (H q9))) (d6 sU (d7 63 (O (E qU)) (d5 (c8 wJ (E (H qE))) (I (a3 (O (G sD)) cW) a6) (F (H q9))) (d6 (N (E qU)) (d7 fa (O (H qU)) (d5 (c8 wJ (G (E qE))) (I (a3 (N (G sD)) O0) a6) (H (H q9))) (d6 wK (d7 fe (O (F qU)) (d5 (c8 wJ (F (E qE))) (I (a3 (O (F sD)) O0) a6) (E (H q9))) (d6 (N (F qU)) (d5 (c8 wJ (H (E qE))) (I (b8 3967 P2) (I Xw (I (b8 3967 Xx) (I (a3 (N (E sD)) D1) (I (a3 (O (G qU)) Ht) (I (a3 (N (G qU)) Ht) (I Wv a6))))))) nH))))))))))
lemma Xz:U pk dd 8:=a3 (N (F sE)) W7
lemma Ya:U ie di 8:=a3 (O (H sE)) Xz
lemma Yb:U tq dd 10:=e0 (O (G tX)) (I Fh a6) (G (E q9))
lemma Yc:U gr dd 10:=e0 (c8 vW (E (E qE))) (I Fh a6) (F (E q9))
lemma Yd:U jv dm 8:=a3 (O (G sF)) Wu
lemma Fr:U jv di 8:=a3 (N (G sF)) Yd
lemma Fs:U ku dc 8:=a3 (O (F sF)) O9
abbrev Lo:=k6 b6 gj Ps di
abbrev mC:=t4 b6 gj ig fb mm
abbrev oN:List g4:=[⟨0,BE ab9 (f9 Lo),Lo⟩]
set_option maxHeartbeats 0 in
lemma nI:oN.all (mC 14)=true:=by decide +kernel
lemma Ye:U yc dx 9:=a3 (O (F qM)) (e0 (O (F tX)) (I (a8 sY g6) (I (a3 (O (E sF)) Xo) (I (a8 pY (a3 (N (E sF)) Ux)) (I (a8 sY V2) (I (a8 pY (a3 (O (G qM)) V2)) a6))))) (G (G r3)))
lemma Yf:c5 ke 5:=d4 (a3 (O (H qM)) (b5 V6))
lemma Ft:U oz dc 7:=a3 (O (E qM)) W6
lemma Fu:U nj dc 7:=a3 (N (E qM)) Ft
lemma Y0:U rx dc 7:=a3 (O (G rK)) Fu
lemma Yg:U kc dc 7:=a3 (N (G rK)) Y0
lemma Fv:U nm dc 7:=a3 (O (F rK)) N8
lemma Yh:U ju dd 8:=e0 (N (F tX)) (I W4 (I D1 (I (b8 3071 C8) (I Ii (I (a3 (O (H rK)) F6) a6))))) (E (G r3))
set_option maxHeartbeats 0 in
lemma nJ:a7 gw ui uu fi gx 0x219659628a5922 10 [4032,fl,fe] Pz dc=true:=by decide +kernel
lemma Fw:U gw dc 10:=m2 (d7 fl (O (H pO)) (d5 (c8 (G rM) (F (G qF))) (I (a3 (N (H sF)) (e0 (N (G tX)) (I Ff a6) (H (E q9)))) a6) (E (E q9))) (d6 qK (d7 4032 (O tV) (d5 (c8 (G rM) (H (G qF))) (I (a3 (N (F qM)) Ye) a6) (F (G r3))) (d6 (N tV) (d7 fe (O (E rK)) (d5 (c8 (G rM) (E (G qF))) (I (b8 3807 (d4 (a3 (N (H qM)) (b5 Yf)))) (I (a8 q4J N8) (I (a8 q4J Yg) (I (a8 q4J Fv) (I (a8 q4J Ie) (I cO (I (a8 q4J Dv) a6))))))) (H (G r3))) (d6 (N (E rK)) (d5 (c8 (G rM) (G (F qF))) (I N8 (I Ij (I Dv (I Yg (I Fv (I cY (I (a3 (N (F rK)) Ae) (I Ie (I (a3 (N (H rK)) Yh) a6))))))))) nJ)))))))
lemma Y1:U me dj 10:=a3 (O (G tY)) Fw
lemma Yi:U ab7 dc 7:=a3 (N (G tY)) O7
lemma Fx:c5 jt 6:=v5 (O (H tX)) (I Fg (I (d4 (a3 (O (F tY)) (b5 Uz))) a6)) (G (F r3))
lemma Y2:U rp dc 5:=a3 (O (H tY)) N7
lemma Yj:U nd dc 8:=e0 (N (H tX)) (I Yi (I N7 (I (b8 3839 Fx) (I (a3 (N (F tY)) Vb) (I Y2 (I Vc a6)))))) (F (F r3))
lemma Yk:U nh dc 7:=e0 (N (E tX)) (I Y2 a6) (E (F r3))
lemma nK:a7 gy ry sh fq gq 0x22962862 10 [] Qe dx=true:=by decide +kernel
lemma Yl:U zk dj 5:=a3 (O (E tY)) F6
lemma Ym:U xl dj 5:=a3 (N (E tY)) Yl
lemma Yn:U yr dw 3:=a3 (N (G vO)) Z6
set_option maxHeartbeats 0 in
lemma nL:a7 xh 38990318976 19897933824 fk gx 0x229659658e3863 9 [] Qi dw=true:=by decide +kernel
lemma Fy:U ul dr 3:=a3 (O (H vO)) Hu
set_option maxHeartbeats 0 in
lemma nM:a7 xb 39124471168 za tc je 0x865965864921 9 [] Ql dr=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nN:a7 gy ry sh fq gk 0x249228a48a2 10 [4032,fd,fa,fe] Qn dc=true:=by decide +kernel
lemma Fz:U gy dc 10:=m2 (d7 4032 (O tV) (d5 (c8 wL (F (F qF))) (I (a8 sY N9) (I (a8 sY Yj) (I (a8 sY O7) (I (e0 (O (E tX)) a6 (H (F r3))) (I (a8 pY (a3 (N (H tY)) Yk)) a6))))) nK) (d6 sU (d7 fa (O vU) (d5 (c8 wL (H (F qF))) (I (e0 (O (G tZ)) (I cZ a6) (G (H r3))) a6) (F (H r3))) (d6 wF (d7 fd wE (d5 (c8 wL (E (F qF))) (I (a3 (N (F vO)) (e0 (O (F tZ)) (I (a8 q4M (a3 (O (G vO)) Ym)) (I (a8 q4M Xn) (I (a8 q4M Ym) (I (a8 q4M Yl) (I Z6 (I Yn (I Hy (I Hv (I (e0 (N (G tZ)) (I Hy (I Yn (I Z6 a6))) (H (H r3))) a6))))))))) nL)) a6) (E (H r3))) (d6 wG (d7 fe (O (E rK)) (d5 (c8 wL (G (H qF))) (I (e0 (O (H tZ)) (I (a8 q4J W5) (I (a8 pW U9) (I (a8 pW De) (I (a8 q4J N9) (I Fy (I (a3 (N (H vO)) Fy) (I (a3 (O (E vO)) Hu) (I (e0 (N (F tZ)) (I (a8 pW De) (I (a8 pW U9) (I Fy a6))) (G (E r3))) a6)))))))) nM) a6) (F (E r3))) (d6 (N (E vO)) (d5 (c8 wL (F (H qF))) (I Yi (I Yk (I N7 (I N9 (I O7 (I Y2 (I Vd a6))))))) nN)))))))))
lemma Ga:U tx dj 10:=a3 (O (G uA)) Fz
abbrev Lp:=k6 b6 gj Qo dx
abbrev mD:=t4 b6 gj ig fb gq
abbrev oO:List g4:=[⟨0,BE 0x248e38e3 (f9 Lp),Lp⟩]
lemma nO:oO.all (mD 14)=true:=by decide +kernel
lemma Gb:U wl dc 7:=a3 (N (G uA)) J4
lemma Y3:U lf dc 7:=a3 (O (F uA)) Gb
lemma Yo:U lc dc 7:=a3 (N (F uA)) Y3
lemma Yp:U jb dc 8:=a3 (O (H uA)) O9
lemma Yq:U jv dc 8:=a3 (N (H uA)) Yp
lemma Yr:U ae6 dc 6:=a3 (N (E uA)) W4
lemma Ys:U pc dc 6:=a3 (O (G uB)) Yr
lemma Yt:U gp dc 8:=e0 (c8 (H rE) (E (H qF))) (I (b8 3839 O5) (I (b8 3839 I9) (I (b8 3839 W1) (I Ys (I Yr (I J4 (I (a3 (N (G uB)) Ys) a6))))))) (H (E r3))
lemma Yu:U fw dc 10:=e0 (c8 sZ (G (E qF))) (I Y0 (I Yo (I dD (I Y2 (I Ik (I Fu (I Ft (I (a3 (O (E uA)) Yq) (I Yq (I Yp (I (a3 (O (F uB)) Yt) a6))))))))))) (E (E r3))
lemma Yv:U nq dc 10:=a3 (N (F uB)) Yu
lemma Yw:U iu dj 10:=a3 (O (H uB)) Yv
lemma Y4:U gc dj 10:=a3 (N (H uB)) Yw
lemma Yx:U yx dc 8:=a3 (O (E uB)) Vf
lemma Yy:U iy dc 10:=e0 (c8 (H rM) (F (E qF))) (I Gb (I (b8 3839 Fx) (I V1 (I Yx (I Y3 (I Dh (I Yo (I Fv (I Yj a6))))))))) (G (G r4))
lemma Gc:U ni dj 10:=a3 (N (E uB)) Yy
lemma Gd:U jg dc 10:=e0 (O (E tZ)) (I Gb (I V1 (I N9 (I J4 (I N8 (I Y3 (I (e0 (N (H tZ)) (I dB (I V1 (I J4 (I dC a6)))) (F (G r4))) (I Ve a6)))))))) (H (G r4))
lemma Ge:U jz dj 10:=a3 (O (G sG)) Gd
lemma Yz:U jk ea 8:=a3 (N (G sG)) V0
lemma Gf:U oi dc 7:=a3 (O (H sG)) Ft
set_option maxHeartbeats 0 in
lemma nP:a7 fz ly mt fk gk 0x219248e38e1 9 [63,4032,fd,fa] Qy dc=true:=by decide +kernel
lemma Za:U fz dc 9:=m2 (d7 4032 (O tV) (d5 (c8 q4T (H (E qF))) (I (a3 (O (F sG)) Yz) a6) (E (G r4))) (d6 sU (d7 fa (O vU) (d5 (c8 q4T (E (E qF))) (I V0 a6) (G (F r4))) (d6 wF (d7 fd wE (d5 (c8 q4T (G (G qG))) (I Yz a6) (F (F r4))) (d6 wG (d7 63 (N (H sG)) (d5 (c8 q4T (F (G qG))) (I (a3 (N (F sG)) Ff) a6) (H (F r4))) (d6 (O (E sG)) (d5 (c8 q4T (H (G qG))) (I Gf (I Ab (I Ac (I Dg (I Hs (I g6 (I J4 a6))))))) nP)))))))))
lemma Gg:U mv dj 9:=a3 (N (E sG)) Za
abbrev Lq:=k6 b6 gj Qz dw
abbrev mE:=t4 b6 gj ig fb gk
abbrev oP:List g4:=[⟨0,BE 0x248e38e38e3 (f9 Lq),Lq⟩]
lemma nQ:oP.all (mE 14)=true:=by decide +kernel
abbrev Lr:=k6 b6 gj Ra ei
abbrev mF:=t4 b6 gj ig fb gk
abbrev oQ:List g4:=[⟨0,BE 0x268e38e38e3 (f9 Lr),Lr⟩]
lemma nR:oQ.all (mF 14)=true:=by decide +kernel
lemma F4:U ic de 6:=a3 (O (H qN)) I4
lemma Gh:U kf dk 6:=a3 (N (H qN)) F4
lemma Y5:U ij dk 6:=a3 (O (E qN)) Gh
lemma Y6:U jh dk 6:=a3 (N (E qN)) Y5
lemma Zb:U ky dk 6:=a3 (O (G sH)) Y6
lemma P3:U pv dm 4:=a3 (O (F sH)) I5
lemma Gi:U uw dj 4:=a3 (N (F sH)) P3
lemma Y7:U ib de 8:=m2 (d7 fa vL (n9 [] (a8 qA V5)) (d6 (N (E sH)) (d7 fe wI (d5 (c8 wM (F (F qG))) (I Xm a6) (E (F r4))) (d6 (O (E sH)) (d7 63 (N (G rB)) (d5 (c8 wM (H (F qG))) (I Xj a6) (G (H r4))) (d6 (N (H sH)) (d5 (c8 wM (E (F qG))) (I I4 (I F4 a6)) (F (H r4)))))))))
lemma Y8:U ld dk 8:=a3 (O (G pR)) Y7
lemma Zc:U ab1 dj 4:=a3 (N (G pR)) Gi
set_option maxHeartbeats 0 in
lemma nS:a7 ja 34628439168 21001404480 fu im 0x9658639659658a38e3 10 [] Re ef=true:=by decide +kernel
lemma Zd:U ja ef 10:=e0 (N (E tZ)) (I (a8 qX Zb) (I (a8 qX Gh) (I (a8 qX Y5) (I (a3 (N (G sH)) X0) (I (a8 vQ Gi) (I (a8 vQ (a3 (O (H sH)) Gi)) (I (a8 qX Hr) (I (a8 qX Hq) (I (a8 qX Y6) (I (a8 qX Y8) (I (a8 vQ (a3 (O (F pR)) Zc)) (I (a8 vQ Zc) a6)))))))))))) nS
lemma Ze:U nl dc 9:=a3 (N (E pR)) Gg
lemma Zf:U gn dj 9:=a3 (O (G sI)) Ze
abbrev Ls:=k6 b6 gj Rf dj
abbrev mG:=t4 b6 gj ig fb im
abbrev oR:List g4:=[⟨0,BE 0x9638e38e39249a38e3 (f9 Ls),Ls⟩]
lemma nT:oR.all (mG 14)=true:=by decide +kernel
lemma Gj:U iv dh 6:=a3 (O (G qV)) O1
lemma nU:a7 gf my rc js gq 0x228a28e3 10 [] Rg du=true:=by decide +kernel
lemma Gk:U gf du 10:=e0 (c8 vV (F (H qG))) (I (a8 wN Gj) (I (a8 (O (F qV)) Dm) (I Fm (I Fl (I Xv a6))))) nU
lemma Zg:U ph ex 10:=a3 (N (F qV)) Gk
lemma Zh:U ux ej 10:=a3 (N (E qV)) X9
lemma Zi:U xj eu 10:=a3 (O (G sJ)) Zh
lemma Y9:U ft dg 9:=a3 (O (G rL)) C9
lemma J6:U ia dg 9:=a3 (N (G rL)) Y9
lemma Zj:U ia dk 9:=a3 (O (F rL)) J6
lemma Zk:U ja ew 10:=a3 (O (H rL)) Fi
lemma Gl:U ts de 6:=a3 (O (E rL)) O6
lemma Zl:U 15978240 de 6:=a3 (O (G uC)) O6
lemma Gm:U 241338 de 6:=a3 (N (G uC)) Zl
lemma Zm:U ae4 dk 8:=a3 (O (H uC)) Y8
set_option maxHeartbeats 0 in
lemma nV:a7 gc px rb fs mm ac0 11 [63,4032,fd,fa,fe] Rm dk=true:=by decide +kernel
lemma Gn:U gc dk 11:=m2 (d7 63 (O (H uD)) (d5 (c8 uZ (H (H qG))) (I Zi a6) (H (H r4))) (d6 sT (d7 4032 (O (F uD)) (d5 (c8 uZ (E (H qG))) (I (a3 (N (G sJ)) Zd) a6) (E (H r4))) (d6 (N (F uD)) (d7 fa (N (G uD)) (d5 (c8 uZ (G (E qG))) (I Xt a6) (G (E r4))) (d6 wK (d7 fd (N (E uC)) (d5 (c8 uZ (F (E qG))) (I (a3 (O (F sJ)) K3) (I (a3 (N (F sJ)) K3) (I (a3 (O (H sJ)) K4) (I (a3 (N (H sJ)) K3) (I (a3 (O (E sJ)) K4) (I (a3 (N (E sJ)) K4) (I (a8 (N (F rL)) Zj) a6))))))) (F (E r4))) (d6 (O (G uD)) (d7 fe (N (H uC)) (d5 (c8 uZ (H (E qG))) (I Zk a6) (H (E r4))) (d6 (O (E uC)) (d5 (c8 uZ (E (E qG))) (I Y8 (I Hr (I Ho (I Hq (I Y6 (I Gh (I Y5 (I Zb (I Vi (I Dn (I (a3 (N (H rL)) Y7) (I (a3 (N (E rL)) Gl) (I (a3 (O (F uC)) Gm) (I (a3 (N (F uC)) Gm) (I Zm (I Zj a6)))))))))))))))) nV)))))))))))
lemma Go:U jw dg 9:=a3 (O (E uD)) J6
lemma Gp:U ft dl 9:=a3 (O (G uE)) C9
lemma Zn:U ft dq 9:=a3 (N (G uE)) Gp
lemma Zo:U 5059795 dl 8:=a3 (N (F uE)) Du
lemma Zp:U xn dl 8:=a3 (O (H uE)) Zo
lemma Zq:U ld dl 8:=a3 (N (H uE)) Zp
lemma Zr:U ft df 9:=a3 (O (E uE)) C9
lemma Gq:c5 rg 7:=d4 (a3 (N (E uE)) (b5 Ew))
lemma Gr:c5 ns 7:=d4 (a3 (O (G uF)) (b5 Gq))
lemma Gs:c5 os 5:=d4 (a3 (O (F uF)) (b5 O2))
lemma Z0:c5 gv 8:=d4 (m2 (d7 fg sV (d5 (c8 qP (F (H qH))) (I (e0 (O (F uG)) (I Dn a6) (H (H r5))) (I Y6 a6)) (E (H r5))) (d6 (O (F sK)) (d7 fh vN (d5 (c8 qP (H (H qH))) (I (b8 3583 J1) (I Vm (I Vl (I K5 (I (b8 3583 (d4 (a3 (N (F uF)) (b5 X6)))) (I Z4 a6)))))) (G (E r5))) (d6 (N (G sK)) (d7 fm vI (d5 (c8 qP (E (H qH))) (I (b8 3071 Gs) (I (b8 3071 J2) (I Dr (I W6 a6)))) (F (E r5))) (d6 (O (G sK)) (d7 fd rI (d5 (c8 qP (G (E qH))) (I (a3 (O (H uF)) X8) a6) (H (E r5))) (d6 (N (E uF)) (d7 fa rH (d5 (c8 qP (F (E qH))) (I (e0 (N (F uG)) (I cU a6) (E (E r5))) a6) (G (G r6))) (d6 (O (E uF)) (d7 fp vM (d5 (c8 qP (H (E qH))) (I Xw a6) (F (G r6))) (d6 (N (H uF)) (d5 (c8 qP (E (E qH))) (I (b5 J1) (I (b5 J2) (I (b5 Gs) (I (b5 O8) (I (b5 X5) a6))))) (H (G r6))))))))))))))))
lemma Zs:c5 kf 5:=d4 (a3 (N (F sK)) (b5 J5))
lemma Gt:c5 tu 8:=d4 (a3 (O (H sK)) (b5 Z0))
lemma Zt:U ps dl 8:=a3 (N (E sK)) Fr
lemma Gu:U jb di 8:=a3 (O (G sL)) Zt
lemma Zu:c5 yf 5:=d4 (a3 (O (H sL)) (b5 V6))
lemma Gv:c5 ty 4:=d4 (a3 (N (H sL)) (b5 W0))
lemma Gw:c5 uh 4:=d4 (a3 (O (E sL)) (b5 W0))
set_option maxHeartbeats 0 in
lemma nW:a7 fw li ll fs gk 0x219249238e3 9 [63,fd,fa,fe,fg,ff,fj] So a4=true:=by decide +kernel
lemma Zv:c5 fw 9:=d4 (m2 (d7 63 wO (d5 (c8 sZ (G (G qI))) (I (a3 (N (H sK)) O1) (I O1 (I (a3 (O (E sK)) O1) a6))) (E (G r6))) (d6 sT (d7 fa rH (d5 (c8 sZ (F (G qI))) (I Gu (I Fr a6)) (G (F r6))) (d6 (O (G rB)) (d7 fd rI (d5 (c8 sZ (H (G qI))) (I Zt (I (a3 (N (G sL)) Gu) a6)) (F (F r6))) (d6 (N (E qT)) (d7 fj wP (d5 (c8 sZ (E (G qI))) (I (a3 (O (F sL)) X4) a6) (H (F r6))) (d6 (O (H qO)) (d7 ff qW (d5 (c8 sZ (G (F qI))) (I Y0 a6) (E (F r6))) (d6 (O (F qO)) (d7 fg sV (d5 (c8 sZ (F (F qI))) (I (a3 (N (F sL)) X4) a6) (G (H r6))) (d6 (N (G qO)) (d7 fe vH (d5 (c8 sZ (H (F qI))) (I Yd a6) (F (H r6))) (d6 (O (G qO)) (d5 (c8 sZ (E (F qI))) (I (b5 V7) (I (b5 Vz) (I (b5 Zu) (I (b5 Gv) (I (b5 Gw) (I (b5 W0) (I (b5 (d4 (a3 (N (E sL)) (b5 Gr)))) a6))))))) nW))))))))))))))))
lemma Zw:c5 nq 9:=d4 (a3 (O (E qO)) (b5 Zv))
lemma Zx:c5 iu 9:=d4 (a3 (N (E qO)) (b5 Zw))
lemma Zy:c5 gc 9:=d4 (a3 (O (G sM)) (b5 Zx))
lemma Zz:c5 xg 6:=d4 (a3 (N (G sM)) (b5 X5))
lemma Gx:c5 uj 4:=d4 (a3 (O (F sM)) (b5 O4))
lemma aA:U ma de 7:=e0 (O (H uG)) (I F4 a6) (E (H r6))
lemma aB:c5 fz 8:=d4 (m2 (d7 4032 vG (d5 (c8 q4T (G (H qI))) (I Vn (I (a3 (N (F sM)) If) (I (b8 4093 Er) (I (b8 4093 Es) (I (a3 (O (H sM)) If) a6))))) (H (H r6))) (d6 sU (d7 63 wO (d5 (c8 q4T (F (H qI))) (I (a3 (N (H sM)) aA) (I (a3 (O (E sM)) aA) a6)) (G (E r6))) (d6 (N (E qU)) (d7 fa rH (d5 (c8 q4T (H (H qI))) (I (a3 (N (E sM)) Ek) a6) (F (E r6))) (d6 wK (d7 ff qW (d5 (c8 q4T (E (H qI))) (I Gf a6) (H (E r6))) (d6 (O (F uH)) (d7 fd rI (d5 (c8 q4T (G (E qI))) (I (a3 (O (G uH)) Ek) a6) (E (E r6))) (d6 (N (G uH)) (d5 (c8 q4T (F (E qI))) (I (b5 Xa) (I (b5 Wa) (I (b5 V8) (I (b5 En) (I (b5 Wc) a6))))) (G (G q2))))))))))))))
lemma Gy:c5 mv 8:=d4 (a3 (N (F uH)) (b5 aB))
lemma aC:c5 nl 8:=d4 (a3 (O (H uH)) (b5 Gy))
lemma Gz:c5 gn 8:=d4 (a3 (N (H uH)) (b5 aC))
lemma aD:c5 xx 4:=d4 (a3 (O (E uH)) (b5 Gx))
set_option maxHeartbeats 0 in
lemma nX:a7 fv kp kr fx kv we 11 [63,4032,fd,fa,fe,fg,fp,fh,fm,fj] Sx a4=true:=by decide +kernel
lemma aE:c5 fv 11:=d4 (m2 (d7 fe vH (n9 [] (a3 (N (E uD)) (e0 (O (G uG)) (I J6 (I Go a6)) (E (E r4))))) (d6 (O (G uI)) (d7 63 wO (d5 (c8 pQ (G (G qH))) (I (a3 (O (F uE)) Zn) (I Zn a6)) (G (G r5))) (d6 (N (E uJ)) (d7 fd rI (d5 (c8 pQ (F (G qH))) (I Zq (I Gp a6)) (F (G r5))) (d6 (O (E uJ)) (d7 fa rH (d5 (c8 pQ (H (G qH))) (I V5 (I Xu a6)) (H (G r5))) (d6 (N (H uJ)) (d7 4032 vG (d5 (c8 pQ (E (G qH))) (I Y4 (I (e0 (N (G uG)) (I Zf a6) (E (G r5))) a6)) (G (F r5))) (d6 (O (H uJ)) (d7 fg sV (d5 (c8 pQ (G (F qH))) (I Y8 a6) (F (F r5))) (d6 (N (F uJ)) (d7 fp vM (d5 (c8 pQ (F (F qH))) (I Zr a6) (H (F r5))) (d6 (O (F uJ)) (d7 fh vN (d5 (c8 pQ (H (F qH))) (I C9 a6) (E (F r5))) (d6 (N (G uJ)) (d7 fm vI (d5 (c8 pQ (E (F qH))) (I Fc a6) (G (H r5))) (d6 (O (G uJ)) (d7 fj wP (d5 (c8 pQ (G (H qH))) (I J6 a6) (F (H r5))) (d6 (N (E uH)) (d5 (c8 pQ (H (E qI))) (I (b5 (d4 (a3 (N (G uF)) (b5 Gr)))) (I (b5 Xx) (I (b5 J2) (I (b5 J1) (I (b5 O2) (I (b5 Gs) (I (b5 P2) (I (b5 Fg) (I (b5 J5) (I (b5 Z0) (I (b5 Zs) (I (b5 Gt) (I (b5 Zy) (I (b5 Zz) (I (b5 Gx) (I (b5 Gz) (I (b5 aD) (I (b5 W8) (I (b5 Dx) (I (b5 O4) a6)))))))))))))))))))) nX))))))))))))))))))))))
lemma aG:c5 ng 11:=d4 (a3 (N (G uI)) (b5 aE))
abbrev Lt:=k6 b6 gj Sy dl
abbrev mH:=t4 b6 gj ig fb lz
abbrev oS:List g4:=[⟨0,BE 0x9249659659238e2 (f9 Lt),Lt⟩]
lemma nY:oS.all (mH 14)=true:=by decide +kernel
lemma Ha:U ob df 6:=a3 (N (H uI)) Vo
lemma Hb:U tz dh 6:=a3 (N (E uI)) Ha
set_option maxHeartbeats 0 in
lemma nZ:a7 iu 34360069250 20414345329 fs je 0x9229269638e5 11 [] Tc du=true:=by decide +kernel
lemma aH:U iu du 11:=e0 (O (G uK)) (I (b8 3963 I8) (I Fm (I Fk (I (a3 (O (H uI)) (e0 (N (H uG)) (I (a8 vD D0) a6) (F (G q2)))) (I (a8 wN Dw) (I (a8 (O (F qV)) Ha) (I (a3 (N (G uL)) (e0 (N (E uG)) (I (a8 q4I (a3 (O (E uI)) Vj)) (I (a8 q4I (e0 (O (E uG)) (I s0 a6) (H (G q2)))) (I (a8 q4I (a3 (O (G uL)) Hb)) a6))) (E (G q2)))) (I (a8 wN Hb) a6)))))))) nZ
lemma aI:U iu ec 11:=a3 (O (F uL)) aH
lemma aJ:U ab2 ej 11:=e0 (O (F uK)) (I Zh a6) (E (F q2))
lemma aK:c5 5592405 6:=d4 (a3 (N (F uL)) (b5 X5))
lemma aL:c5 1864135 6:=d4 (a3 (O (H uL)) (b5 aK))
lemma aM:U 13578291 dh 6:=a3 (N (H uL)) Hb
lemma Z1:U md dg 4:=a3 (N (E uL)) In
lemma aO:U pn dh 4:=a3 (O (G sN)) Z1
lemma aP:U ke dh 6:=a3 (O (F sN)) Gj
lemma aQ:U jf df 9:=a3 (O (H sN)) Fo
lemma Hc:U jf dh 9:=a3 (N (H sN)) aQ
lemma aR:U xk dh 8:=a3 (N (E sN)) X4
abbrev mA:=k6 gl lj Tk dh
abbrev mI:=t4 gl lj ml fy ip
abbrev Dc:=v9 fy ip vy 12 [fg,fp,ff,fm,fj] gl mA
abbrev Cw:=Dc.flatMap (fun s=>q0 gl fy ip 11 (true,s))
abbrev Cp:=Ch gl lj ml fy ip 11
set_option maxHeartbeats 0 in
lemma kT:(Cw.take 14).all (Cp)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kU:(Cw.drop 14).all (Cp)=true:=by decide +kernel
lemma lD:Cw.all (Cp)=true:=K7 kT kU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:Dc.all (mI 12)=true:=Jj gl lj ml fy ip 9 Dc (by decide +kernel) lD
lemma aS:U gl dh 12:=m2 (d7 fj (N (G sO)) (d5 (c8 vA (G (G qJ))) (I aI a6) (G (F q2))) (d6 (O (F sO)) (d7 ff (N (E sP)) (d5 (c8 vA (F (G qJ))) (I (e0 (N (G uK)) (I V4 a6) (F (F q2))) a6) (H (F q2))) (d6 (O (G sO)) (d7 fg (N (H sP)) (d5 (c8 vA (H (G qJ))) (I aJ a6) (G (H q2))) (d6 (O (E sP)) (d7 fp (N (F sP)) (d5 (c8 vA (E (G qJ))) (I aH a6) (F (H q2))) (d6 (O (H sP)) (d7 fm (N (G sP)) (d5 (c8 vA (G (F qJ))) (I Ih a6) (H (H q2))) (d6 (O (F sP)) (d5 (c8 vA (F (F qJ))) (I (b8 4091 Dp) (I Dw (I (b8 4091 aL) (I O3 (I aM (I (a3 (O (E uL)) Z9) (I X7 (I Fj (I Gj (I (b8 4091 X1) (I (b8 4091 I8) (I (b8 4091 Gy) (I Vv (I aO (I (a3 (N (G sN)) O3) (I aP (I (a3 (N (F sN)) Y7) (I Hc (I (a3 (O (E sN)) Hc) (I (a3 (O (G sP)) aR) (I aR a6))))))))))))))))))))) oA)))))))))))
lemma aT:U xq de 12:=a3 (N (F sO)) aS
abbrev Lu:=k6 b6 gj Tl dr
abbrev mJ:=t4 b6 gj ig fb gk
abbrev oT:List g4:=[⟨0,BE 0x268e3923965 (f9 Lu),Lu⟩]
lemma oB:oT.all (mJ 14)=true:=by decide +kernel
lemma aU:U pp de 6:=a3 (N (G vB)) X2
lemma Hd:U ir dg 6:=a3 (N (H vB)) I3
set_option maxHeartbeats 0 in
lemma oC:a7 gu pw py ii lz 0x9659659629249e7 12 [63,fd,fa] Tq ec=true:=by decide +kernel
lemma aV:U pm dm 4:=a3 (N (G uM)) P3
lemma He:U ub dg 4:=a3 (N (F uM)) P8
lemma aW:U xo dg 4:=a3 (O (H uM)) I5
lemma aX:U mg dg 4:=a3 (O (E uM)) Z3
lemma aY:U xy dg 4:=a3 (N (E uM)) D0
lemma aZ:U pr dg 4:=a3 (O (G vX)) K2
lemma bA:U xm dg 4:=a3 (N (F vX)) Af
lemma bB:U xp dm 4:=a3 (O (H vX)) P3
set_option maxHeartbeats 0 in
lemma oD:a7 gu pw py ii va uz 12 [63,fl,fd,fa] Tr eo=true:=by decide +kernel
lemma bC:U nf dg 9:=a3 (O (F uN)) Fn
set_option maxHeartbeats 0 in
lemma oE:a7 gu pw py ii kv wf 12 [63,fl,fd,fa,fe] Ts dg=true:=by decide +kernel
lemma bD:U gu dg 12:=m2 (d7 63 (O (H uO)) (d5 (c8 rC (E (F qJ))) (I (a3 (N (H sO)) (e0 (N (F uK)) (I Gk a6) (E (H q2)))) a6) (G (E q2))) (d6 sT (d7 fd (O (F uO)) (d5 (c8 rC (G (H qJ))) (I Zg a6) (F (E q2))) (d6 (N (F uO)) (d7 fa (O (G uO)) (d5 (c8 rC (F (H qJ))) (I Vk a6) (H (E q2))) (d6 (N (G uO)) (d7 fl (O (E uN)) (d5 (c8 rC (H (H qJ))) (I (a8 uQ Z1) (I (a8 (N pN) (a3 (O (E sO)) aO)) (I (a3 (N (E sO)) Fl) (I (a3 (O (G vB)) Fk) (I (a8 uQ Y9) (I (a8 uQ (a3 (O (F vB)) aU)) (I (a8 (N pN) aM) (I (a8 uQ (a3 (N (F vB)) X3)) (I (a8 uQ (a3 (O (H vB)) Ha)) (I (a8 uQ Hd) a6)))))))))) oC) (d6 (N (E uN)) (d7 fe (O (H uN)) (d5 (c8 rC (E (H qJ))) (I (a8 pZ Y9) (I (a8 pZ J6) (I (a8 pZ Go) (I (a3 (O (G uM)) K3) (I (a8 rD (a3 (O (F uM)) aV)) (I (a8 pZ He) (I (a8 pZ aW) (I (a8 rD P3) (I (a8 rD (a3 (N (H uM)) P3)) (I (a8 pZ aX) (I (a8 pZ aY) (I (a8 pZ aZ) (I (a8 rD (a3 (N (G vX)) I5)) (I (a8 rD (a3 (O (F vX)) Fa)) (I (a8 pZ Z3) (I (a8 rD Xl) (I (a8 pZ Z1) (I (a8 rD aV) (I (a8 pZ bA) (I (a8 rD (a3 (N (H vX)) bB)) (I (a8 pZ Af) (I (a8 rD Fa) (I (a8 rD bB) (I (a8 pZ P8) a6)))))))))))))))))))))))) oD) (d6 (N (H uN)) (d5 (c8 rC (G (E qJ))) (I aW (I J6 (I Hd (I Y9 (I aZ (I bA (I Z1 (I Af (I aX (I He (I Z3 (I P8 (I aY (I Go (I (a3 (O (G uN)) He) (I (a3 (N (G uN)) P8) (I Hp (I In (I (a3 (N (F uN)) bC) (I bC a6)))))))))))))))))))) oE)))))))))))
lemma bE:U tp dg 13:=e0 (O (H uK)) (I bD a6) (E (E q2))
lemma Hf:U tr dm 13:=a3 (N (H uO)) bE
lemma bF:U kg de 9:=a3 (N (H uR)) Fq
lemma Hg:U ju de 8:=a3 (O (E uR)) (e0 (N (H uK)) (I Gm (I I4 (I (b8 3583 I6) a6))) (G (G q3)))
set_option maxHeartbeats 0 in
lemma oF:a7 gr pt ra fq gq 0x218648e1 10 [] Tw em=true:=by decide +kernel
lemma bG:U ab6 dg 6:=a3 (O (G uS)) Zl
lemma bH:U xv dh 6:=a3 (N (G uS)) bG
set_option maxHeartbeats 0 in
lemma oG:a7 gr pt ra fq je 0x9239658648e3 10 [4032,fl,fa,fe] Ub de=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oH:a7 ue 34494220418 12409549417 zz gx 0x21924924861922 11 [] Uc de=true:=by decide +kernel
lemma bI:U ue de 11:=e0 (G F5) (I Y7 (I Eq (I C9 (I bF (I I4 (I F4 (I (a3 (O (H uS)) X3) (I aU (I Fq a6))))))))) oH
abbrev Lv:=k6 b6 gj Ud em
abbrev mK:=t4 b6 gj ig fb af4
abbrev oU:List g4:=[⟨0,BE af3 (f9 Lv),Lv⟩]
set_option maxHeartbeats 0 in
lemma oI:oU.all (mK 14)=true:=by decide +kernel
lemma P4:U fw dq 11:=a3 (N (H uT)) Gn
abbrev Lw:=k6 b6 gj Ue dc
abbrev mL:=t4 b6 gj ig fb im
abbrev oV:List g4:=[⟨0,BE 0x9638e38e39238e6923 (f9 Lw),Lw⟩]
lemma oJ:oV.all (mL 14)=true:=by decide +kernel
abbrev Lx:=k6 b6 gj Uf df
abbrev mM:=t4 b6 gj ig fb gx
abbrev oW:List g4:=[⟨0,BE 0x24925965963924 (f9 Lx),Lx⟩]
lemma oK:oW.all (mM 14)=true:=by decide +kernel
abbrev Ly:=k6 b6 gj Ug dd
abbrev mN:=t4 b6 gj ig fb lu
abbrev oX:List g4:=[⟨0,BE L0 (f9 Ly),Ly⟩]
set_option maxHeartbeats 0 in
lemma oL:oX.all (mN 14)=true:=by decide +kernel
lemma bJ:c5 iy 9:=d4 (m2 (d7 ff qW (d5 (c8 (H rM) (H wQ)) (I Yx a6) (H (F q3))) (d6 (N (E tA)) (d5 (c8 (H rM) (O (E wQ))) (I (b5 Gt) a6) (E (F q3))))))
lemma bK:c5 kz 9:=d4 (m2 (d7 ff qW (d5 (O (F F5)) (I W5 (I Fu a6)) (G (H q3))) (d6 (N (E tA)) (d5 (N (F F5)) (I (b5 Gz) a6) (F (H q3))))))
lemma bM:c5 ae2 8:=d4 (a3 (O (F uU)) (b5 Z0))
lemma Hh:U gp df 8:=a3 (O (H uU)) P0
lemma bN:U af9 dd 6:=e0 (N (H F5)) (I Ad a6) (G F0)
lemma bO:c5 yh 4:=d4 (a3 (N (H uV)) (b5 Gw))
lemma bP:c5 ac7 6:=d4 (a3 (N (E uV)) (b5 Xi))
lemma bQ:c5 zq 3:=d4 (a3 (O (F uW)) (b5 Wd))
lemma bS:c5 zp 3:=d4 (a3 (O (H uW)) (b5 (d4 (a3 (N (F uW)) (b5 bQ)))))
lemma bT:c5 uq 7:=v5 (N (E F5)) (I Wt (I bS (I Xc (I O4 (I bQ (I (d4 (a3 (N (H uW)) (b5 bP))) a6)))))) (O (E F0))
lemma bU:c5 nr 7:=d4 (a3 (O (E uW)) (b5 bT))
lemma Lm:c5 ga 10:=d4 (m2 (d7 fh vN (d5 (c8 pU (N (E wQ))) (I F4 (I P0 a6)) (H (H q3))) (d6 (F wR) (d7 ff qW (d5 (c8 pU (G (H o7))) (I (e0 (O (H F5)) (I Y3 a6) (E (H q3))) (I Yt a6)) (G (E q3))) (d6 (G wR) (d7 fj wP (d5 (c8 pU (F (H o7))) (I (a3 (N (H uU)) Hh) (I (a3 (O (E uU)) Hh) a6)) (F (E q3))) (d6 (N (E wS)) (d7 fg sV (d5 (c8 pU (H (H o7))) (I Y5 (I (a3 (N (E uU)) P0) a6)) (H (E q3))) (d6 (O (E wS)) (d7 fd rI (d5 (c8 pU (E (H o7))) (I (a3 (O (G uV)) X8) a6) (E (E q3))) (d6 (H wS) (d7 fe vH (d5 (c8 pU (G wT)) (I (a3 (O (H uV)) (e0 (O (E F5)) (I (a3 (N (G uV)) W7) (I (a3 (O (F uV)) X2) (I (a3 (N (F uV)) bN) (I bN a6)))) (O (F F0)))) a6) (N (F F0))) (d6 (F wS) (d7 fp vM (d5 (c8 pU (F wT)) (I Hh a6) (O (H F0))) (d6 (G wS) (d7 fl vF (d5 (c8 pU (H wT)) (I (b8 4091 P2) (I (b8 4091 F1) (I (b8 4091 bO) (I (b8 4091 J5) (I (b8 4091 (d4 (a3 (O (E uV)) (b5 Eb)))) (I (b8 4091 W2) (I (b8 4091 I9) (I (b8 4091 Gq) (I W3 (I X7 (I Ev (I bH a6)))))))))))) (N (H F0))) (d6 (N (E uW)) (d5 (c8 pU (O (E wT))) (I (b5 (d4 (a3 (N (G uW)) (b5 (d4 (a3 (O (G uW)) (b5 bP))))))) (I (b5 Gr) (I (b5 J5) (I (b5 Gq) (I (b5 Ew) (I (b5 bU) a6)))))) (N (E F0))))))))))))))))))))
lemma Cr:c5 wj 4:=d4 (a3 (G wU) (b5 F1))
abbrev Li:=k6 b6 gj Lk (B 4095)
abbrev kZ:=t4 b6 gj ig fb fc
abbrev Cq:List g4:=[⟨0,BE jx (f9 Li),Li⟩]
abbrev l4:=Cq.flatMap (fun s=>q0 b6 fb fc 13 (true,s))
abbrev n1:=Ch b6 gj ig fb fc 13
abbrev u8:=Ch b6 gj ig fb fc 12
set_option maxHeartbeats 0 in
lemma kF:(l4.take 1).all (n1)=true:=by decide +kernel
abbrev T9:=((l4.drop 1).take 1).flatMap (q0 b6 fb fc 12)
set_option maxHeartbeats 0 in
lemma hU:(T9.take 12).all (u8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hV:((T9.drop 12).take 1).all (u8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hW:(T9.drop 13).all (u8)=true:=by decide +kernel
lemma iL:T9.all (u8)=true:=K7 hU (o8 hV hW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kG:((l4.drop 1).take 1).all (n1)=true:=K8 b6 gj ig fb fc 10 ((l4.drop 1).take 1) (by decide +kernel) iL
set_option maxHeartbeats 0 in
lemma kH:((l4.drop 2).take 2).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kI:((l4.drop 4).take 4).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kJ:((l4.drop 8).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kK:((l4.drop 9).take 2).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kL:((l4.drop 11).take 6).all (n1)=true:=by decide +kernel
abbrev Br:=((l4.drop 17).take 1).flatMap (q0 b6 fb fc 12)
set_option maxHeartbeats 0 in
lemma hZ:(Br.take 33).all (u8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iA:(Br.drop 33).all (u8)=true:=by decide +kernel
lemma iM:Br.all (u8)=true:=K7 hZ iA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kM:((l4.drop 17).take 1).all (n1)=true:=K8 b6 gj ig fb fc 10 ((l4.drop 17).take 1) (by decide +kernel) iM
abbrev Bs:=((l4.drop 18).take 1).flatMap (q0 b6 fb fc 12)
set_option maxHeartbeats 0 in
lemma iB:(Bs.take 15).all (u8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iC:(Bs.drop 15).all (u8)=true:=by decide +kernel
lemma iN:Bs.all (u8)=true:=K7 iB iC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kN:((l4.drop 18).take 1).all (n1)=true:=K8 b6 gj ig fb fc 10 ((l4.drop 18).take 1) (by decide +kernel) iN
set_option maxHeartbeats 0 in
lemma kO:((l4.drop 19).take 2).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jP:((l4.drop 21).take 6).all (n1)=true:=by decide +kernel
abbrev Bo:=((l4.drop 27).take 1).flatMap (q0 b6 fb fc 12)
set_option maxHeartbeats 0 in
lemma gZ:(Bo.take 25).all (u8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hD:(Bo.drop 25).all (u8)=true:=by decide +kernel
lemma hQ:Bo.all (u8)=true:=K7 gZ hD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jQ:((l4.drop 27).take 1).all (n1)=true:=K8 b6 gj ig fb fc 10 ((l4.drop 27).take 1) (by decide +kernel) hQ
set_option maxHeartbeats 0 in
lemma jR:((l4.drop 28).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jS:((l4.drop 29).take 6).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jT:((l4.drop 35).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jU:((l4.drop 36).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jV:((l4.drop 37).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jW:((l4.drop 38).take 5).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jX:(l4.drop 43).all (n1)=true:=by decide +kernel
lemma kW:l4.all (n1)=true:=K7 kF (o8 kG (o8 kH (o8 kI (o8 kJ (o8 kK (o8 kL (o8 kM (o8 kN (o8 kO (o8 jP (o8 jQ (o8 jR (o8 jS (o8 jT (o8 jU (o8 jV (o8 jW jX)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:Cq.all (kZ 14)=true:=Jj b6 gj ig fb fc 11 Cq (by decide +kernel) kW
abbrev jH:List ℕ:=[3567,3823,3951,2031,3055,4015,4079,3581,3837,3965,2045,3069,4029,4093,3575,3831,3959,2039,3063,4023,4087,3551,3807,3935,2015,3039,3999,4063,3579,3835,3963,2043,3067,4027,4091,3582,3838,3966,2046,3070,4030,4094,3583,3839,3967,2047,3071,4031,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:d9 b6 h6 ig fb 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hJ:(v9 fb 0 0 14 [] b6 (k6 b6 h6 [] a4)).all (fun s=>jH.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:c5 b6 14:=hP jL i5 hJ (I (i7 i5 i8 (N (G tC)) (a3 (O (G tC)) Ih)) (I (i7 i5 i8 (N (H pX)) Di) (I (i7 i5 i8 (O (H vS)) (a3 (N (F vS)) Dq)) (I (i7 i5 i8 (N (E vS)) Vk) (I (u0 (c8 q4P (G (F qE))) (I (b8 3055 F3) (I (a8 sX Ej) (I (b8 3055 z7) (I (a8 vJ J3) (I (a8 sX Fc) (I (a8 sX Fh) a6)))))) nE) (I (i7 i5 i8 (N (G sA)) Xt) (I (u0 (c8 q4P (G (G qF))) (I V5 (I J3 (I Wq (I (b8 4079 F3) (I (b8 4079 z7) (I Xu (I Ib (I (a3 (N (H sC)) Fq) (I (a3 (O (E sC)) Fj) (I (a3 (O (F sE)) Xy) (I (a3 (N (H sE)) Ya) (I Ya (I (a3 (O (E sE)) Yb) (I (a3 (N (E sE)) Yc) (I Fr (I (a3 (N (F sF)) Fs) a6)))))))))))))))) nI) (I (i7 i5 i8 (O (H sF)) Dq) (I (u0 (c8 q4P (H (H qF))) (I (a8 pY Y1) (I (b8 3837 P1) (I (b8 3837 z7) (I (a8 pY Ga) (I Ye a6))))) nO) (I (u0 (c8 q4P (E (G qG))) (I (a8 q4M W9) (I (a8 (O (G qN)) Wy) (I (a8 q4M Y1) (I (a8 q4M Y4) (I (a8 q4M Gc) (I (a8 q4M Ge) (I (a8 q4M Gg) a6))))))) nQ) (I (u0 (c8 q4P (G (F qG))) (I (a8 tB Ge) (I (a8 tB Gc) (I (a8 tB Y1) (I (a8 tB Y4) (I (a8 tB Ga) (I (b8 2045 z7) (I cP a6))))))) nR) (I (i7 i5 i8 (N (F qN)) (a3 (O (F qN)) Di)) (I (i7 i5 i8 (N (H pR)) Zd) (I (u0 (c8 q4P (G (H qG))) (I (b8 4093 z7) (I (b8 4093 F3) (I Y4 (I (a3 (O (E pR)) Gf) (I Gg (I Zf (I Ga (I Y1 (I Yw (I Ge (I Gc (I (a3 (O (F sI)) (a3 (N (G sI)) O9)) a6)))))))))))) nT) (I (i7 i5 i8 (N (F sI)) Fi) (I (i7 i5 i8 (N (H sI)) (a3 (O (H sI)) Di)) (I (i7 i5 i8 (N (E sI)) (a3 (O (E sI)) X9)) (I (i7 i5 i8 (O (H qV)) Zg) (I (i7 i5 i8 (O (E qV)) (a3 (N (H qV)) V4)) (I (i7 i5 i8 (N (H uD)) (a8 (N (F rL)) Gn)) (I (u0 (c8 q4P (E (E qI))) (I (b8 4087 aG) (I (b8 4087 z7) (I (b8 4087 F3) (I Gp (I Zo (I Zp (I (a3 (O (F uI)) Zm) (I Zq (I Fp (I (a3 (N (F uI)) Fp) a6)))))))))) nY) (I (i7 i5 i8 (O (H sO)) (a8 (N (F rG)) aT)) (I (u0 (c8 q4P (H (F qJ))) (I (a8 q4J Fs) (I Df (I (a8 q4J Gd) (I Vy (I (a8 q4J Fw) (I (a8 q4J Fz) (I cN a6))))))) oB) (I (i7 i5 i8 (O (E uO)) (a8 (N (E uO)) Hf)) (I (i7 i5 i8 (O (G uR)) (a8 pZ bD)) (I (i7 i5 i8 (N (G uR)) (a8 (O (F uR)) Hf)) (I (i7 i5 i8 (N (F uR)) Zk) (I (i7 i5 i8 (O (H uR)) Hf) (I (u0 (c8 q4P (H (G o7))) (I (b8 3579 F3) (I (a8 vK Hc) (I (b8 3579 P1) (I (b8 3579 z7) (I (a8 q4K Eu) (I (a8 q4K bF) (I (a8 vK (a3 (N (E uR)) Hg)) (I (a8 q4K Hg) (I (a8 q4K (m2 (d7 fl (O (F qD)) (d5 (c8 vW (F (E qJ))) (I (a8 q4K Hg) (I (a8 q4K Gl) (I (b8 3579 C8) (I (a8 q4K Wl) (I (a8 q4K (e0 (O (E uK)) (I F4 a6) (F (G q3)))) a6))))) oF) (d6 qK (d7 4032 (N (G qD)) (d5 (c8 vW (H (E qJ))) (I Xr a6) (H (G q3))) (d6 (N tV) (d7 fa vL (d5 (c8 vW (E (E qJ))) (I K4 a6) (E (G q3))) (d6 (N vU) (d7 fe wI (d5 (c8 vW (G (G o7))) (I (a3 (N (F uS)) (e0 (N (E uK)) (I (a8 uQ Hd) (I (a8 (N pN) bH) (I (a8 uQ bG) (I (b8 2043 (d4 (a3 (O (F uS)) (b5 Eo)))) (I (a8 (N pN) aP) a6))))) (G (F q3)))) a6) (F (F q3))) (d6 wA (d5 (c8 vW (F (G o7))) (I F4 (I (b8 3583 Fx) (I (b8 3583 C8) (I (b8 3583 Wo) (I K5 (I Xq (I Gl (I (b8 3583 Ee) a6)))))))) oG))))))))))) (I (a8 q4K bI) (I (a8 vK (a3 (N (H uS)) bI)) (I (b8 3579 C8) (I (b8 3579 I6) (I (a8 q4K Eq) a6)))))))))))))) oI) (I (i7 i5 i8 (O (E uS)) V4) (I (i7 i5 i8 (N (E uS)) Gk) (I (i7 i5 i8 (O (G uT)) aI) (I (i7 i5 i8 (N (G uT)) Ih) (I (i7 i5 i8 (O (F uT)) aJ) (I (i7 i5 i8 (N (F uT)) aS) (I (i7 i5 i8 (O (H uT)) X9) (I (i7 i5 i8 (O (E uT)) (a8 (N (E uT)) P4)) (I (i7 i5 i8 (O (G uX)) (a8 vY P4)) (I (i7 i5 i8 (N (G uX)) (a8 (O (F uX)) P4)) (I (i7 i5 i8 (N (F uX)) (a8 (N (G sS)) P4)) (I (i7 i5 i8 (O (H uX)) Zi) (I (i7 i5 i8 (N (H uX)) P4) (I (i7 i5 i8 (O (E uX)) aT) (I (u0 (c8 q4P (E (G o7))) (I Yv (I Ze (I Y0 (I (b8 3839 P1) (I Xb (I Za (I Yu (I Gd (I Yy (I Fw (I Fz (I Fs a6)))))))))))) oJ) (I (u0 (c8 q4P (G wQ)) (I Zr (I Wx (I Xg (I Vr (I (a3 (N (E uX)) Dt) (I Dt (I Du (I Fo (I aQ a6))))))))) oK) (I (i7 i5 i8 (O (G tA)) bE) (I (u0 (c8 q4P (F wQ)) (I Ej (I (b8 3071 F3) (I (b8 3071 Ey) (I (b8 3071 z7) (I Fc (I (a3 (N (G tA)) C9) (I Fd (I Vq (I Xy (I Fn (I Xz (I (a3 (O (F tA)) W7) (I Yc (I Yb (I (a3 (O (H tA)) (a3 (N (F tA)) Gu)) (I O9 (I Yh a6))))))))))))))))) oL) (I (i7 i5 i8 (N (H tA)) Gn) (I (u0 (c8 q4P (N (E wT))) (I (b8 4095 V8) (I (b8 4095 V6) (I (b8 4095 I8) (I (b8 4095 O8) (I (b8 4095 Do) (I (b8 4095 J5) (I (b8 4095 Zs) (I (b8 4095 Zu) (I (b8 4095 V7) (I (b8 4095 Yf) (I (b8 4095 C8) (I (b8 4095 P2) (I (b8 4095 Et) (I (b8 4095 (d4 (a3 (O (E tA)) (b5 X6)))) (I (b8 4095 Zz) (I (b8 4095 aL) (I (b8 4095 aK) (I (b8 4095 Es) (I (b8 4095 Er) (I (b8 4095 bJ) (I (b8 4095 (d4 (a3 (O (G uU)) (b5 bJ)))) (I (b8 4095 (d4 (a3 (N (G uU)) (b5 bK)))) (I (b8 4095 bM) (I (b8 4095 Z0) (I (b8 4095 Gt) (I (b8 4095 (d4 (a3 (N (F uU)) (b5 bM)))) (I (b8 4095 aB) (I (b8 4095 Gz) (I (b8 4095 Gy) (I (b8 4095 Zy) (I (b8 4095 Zx) (I (b8 4095 Zw) (I (b8 4095 Lm) (I (b8 4095 (d4 (a3 (H wR) (b5 Lm)))) (I (b8 4095 z7) (I (b8 4095 F3) (I (b8 4095 P1) (I (b8 4095 Ey) (I (b8 4095 aG) (I (b8 4095 aE) (I (b8 4095 aC) (I (b8 4095 Gx) (I (b8 4095 Gw) (I (b8 4095 (d4 (a3 (O (E wR)) (b5 F1)))) (I (b8 4095 bO) (I (b8 4095 (d4 (a3 (N (E wR)) (b5 Gv)))) (I (b8 4095 aD) (I (b8 4095 (d4 (a3 (H wU) (b5 (d4 (a3 (F wU) (b5 Cr))))))) (I (b8 4095 (d4 (a3 (O (E wU)) (b5 F1)))) (I (b8 4095 Wn) (I (b8 4095 bS) (I (b8 4095 Eh) (I (b8 4095 (d4 (a3 (G wV) (b5 (d4 (a3 (N (E wU)) (b5 Wk))))))) (I (b8 4095 (d4 (a3 (F wV) (b5 Cr)))) (I (b8 4095 (d4 (a3 (H wV) (b5 F1)))) (I (b8 4095 Gv) (I (b8 4095 (d4 (a3 (O (E wV)) (b5 V9)))) (I (b8 4095 (d4 (a3 (N (E wV)) (b5 Cr)))) (I (b8 4095 O5) (I (b8 4095 Xd) (I (b8 4095 W2) (I (b8 4095 Ei) (I (b8 4095 Zv) (I (b8 4095 J0) (I (b8 4095 bT) (I (b8 4095 bU) (I (b8 4095 F1) (I (b8 4095 Dx) (I (b8 4095 B2) (I (b8 4095 Dy) (I (b8 4095 bK) a6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) lC) a6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev U3:List (Nat×Nat):=[(7,19),(31,13),(7,1),(25,35),(11,23),(25,17),(23,5),(23,24),(7,30),(19,12),(18,0),(17,28),(13,34),(1,10),(7,22),(13,16),(12,4),(11,26),(10,32),(0,8),(8,20),(7,14),(6,2),(5,27),(4,33),(0,9),(2,21),(1,15),(0,3)]
abbrev B5:Nat:=10067554080
lemma Kb:B5≠0/\B5≠b6:=by decide +kernel
lemma gC:y0 (Lb.map (fun p=>(B5:ℕ).testBit (6*p.1.val+p.2.val)))=B5:=by decide +kernel
lemma iP:m4 U3 b6=b6:=by decide +kernel
lemma hH:m4 U3 B5=h6&&&b6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:(J8 b6).image (m4 U3)=J8 b6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ci g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(10067554080:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i9 b6 (J8 b6) (g9 B1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp jM i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g9 B1 i=0
      . exact Or.inl hx0
      . by_cases hx1:g9 B1 i=b6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (iI Le (Nat.le_of_not_lt h))
 have hfin:g9 (N1 C.gates B1) C.output=B5:=by
  rw [← gC,g9,iS,List.map_map]
  congr 1;unfold B1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=S8 (nu2:=1) (iT B5 C.gates hF Kb.1 Kb.2 12 B1 (J8 b6) Le kS hinv C.output hfin) hs (by rw [dS];exact hN)
 have moved:=Je U3 b6 B5 14 1 (J8 b6) hb
 rw [iP,hH,hE] at moved
 exact iE moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lA (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (10067554080:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124886__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cl:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,7]⟩,⟨.or,[0,6]⟩,⟨.or,[5,11]⟩,⟨.or,[12,13]⟩,⟨.and,[4,10]⟩,⟨.or,[2,13]⟩,⟨.and,[14,17]⟩,⟨.or,[9,12]⟩,⟨.not,[15]⟩,⟨.or,[2,20]⟩,⟨.or,[8,21]⟩,⟨.or,[1,19]⟩,⟨.or,[16,18]⟩,⟨.and,[22,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem kY:PEqualNP.MetaComplexity.FanInTwo Cl:=by
 intro g hg
 simp only [Cl,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124886__k15_aux
open PEqualNP.Outside.V_meta_124886__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124886__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10067554080 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10067554080 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cl, kY, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => lA C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
