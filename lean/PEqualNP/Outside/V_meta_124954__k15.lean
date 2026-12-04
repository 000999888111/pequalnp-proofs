import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR 141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR 142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR 142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
Checker adapted from odinfree, V_meta_124886__k15.lean (PR 172886), Apache-2.0.
Rectangle certificate sources also include odinfree's V_meta_125037__k15.lean,
V_meta_124897__k15.lean, and V_meta_124811__k14.lean, Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124954__k15_aux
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
def h6:ℕ:=18123376800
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
abbrev aA:=2080
abbrev aB:=133152
abbrev aC:=0xffffffffffffffffffffffff
abbrev aD:=0x3fffffffffffffffffffffffffffffffffffff
abbrev aE:=0x7fffffffffffffff
abbrev aG:=8521760
abbrev aH:=0x7ffffffffffffffffffffffff
abbrev aI:=0xffffffffffffffff
abbrev aJ:=0xffffffffffffffffffffffffffffffffffff
abbrev aK:=67612438462
abbrev aL:=34359738367
abbrev aM:=545392672
abbrev aO:=0xfffffffffffffff
abbrev aP:=63265312384
abbrev aQ:=28353496704
abbrev aR:=234939264
abbrev aS:=784001920
abbrev aT:=0x7ffffffffffffffffffffff
abbrev aU:=630607872
abbrev aV:=33814345664
abbrev aW:=771943296
abbrev aX:=51266911168
abbrev aY:=637692288
abbrev aZ:=766958400
abbrev a9:=801045440
abbrev bA:=1048575
abbrev bB:=766955565
abbrev bC:=436315776
abbrev bD:=801045487
abbrev bE:=32715696000
abbrev bF:=9850917
abbrev bG:=738380544
abbrev bH:=34905131040
abbrev bI:=675072128
abbrev bJ:=63250345600
abbrev bK:=18119444640
abbrev bM:=704817792
abbrev bN:=65431388220
abbrev bO:=738377772
abbrev bP:=62159818809
abbrev bQ:=49492993822
abbrev bS:=30534647808
abbrev bT:=766955520
abbrev bU:=9853248
abbrev bV:=503441280
abbrev bW:=59993193920
abbrev bX:=63265312442
abbrev bY:=163880
abbrev bZ:=62174761017
abbrev b4:=732695232
abbrev b7:=63265308730
abbrev cA:=1040445374
abbrev cB:=67612438400
abbrev cC:=335626240
abbrev cD:=528349120
abbrev cE:=10918464
abbrev cF:=664697280
abbrev cG:=11451115
abbrev cH:=1005567739
abbrev cI:=54539059200
abbrev cJ:=31632773120
abbrev cK:=32723558400
abbrev cL:=17586503808
abbrev cM:=16227841856
abbrev cN:=57982283190
abbrev cO:=63250345658
abbrev cP:=56922427445
abbrev cQ:=674547712
abbrev cR:=0xfffffffffffffffffffffffff
abbrev cS:=62292233856
abbrev cT:=55629843648
abbrev cU:=22554169344
abbrev cV:=45812812416
abbrev cW:=62174527545
abbrev cX:=18119428224
abbrev cY:=58902408576
abbrev cZ:=357912576
abbrev c0:=392000960
abbrev c4:=755159085
abbrev c7:=698616384
abbrev da:=704645760
abbrev db:=125973312
abbrev dc:=10385895
abbrev dd:=771943342
abbrev de:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev df:=834928689
abbrev dg:=53448278065
abbrev dh:=18122016896
abbrev di:=45143295488
abbrev dj:=54525955200
abbrev dk:=715655808
abbrev dl:=64340868800
abbrev dm:=17582571648
abbrev dn:=58888252800
abbrev dp:=374956032
abbrev dq:=906194304
abbrev dr:=715655850
abbrev ds:=906194358
abbrev dt:=65431392000
abbrev du:=10915881
abbrev dv:=715827840
abbrev dw:=10119552
abbrev dx:=732871360
abbrev dy:=92410688
abbrev dz:=647653760
abbrev dB:=30534649600
abbrev dC:=971477049
abbrev dD:=174762
abbrev dE:=920350080
abbrev dF:=23628177408
abbrev dG:=56707203072
abbrev d0:=53687094450
abbrev ea:=158118
abbrev eb:=21474918400
abbrev ec:=1039650877
abbrev ed:=1056698302
abbrev ee:=749734656
abbrev ef:=2145
abbrev eg:=27924104832
abbrev eh:=57811619893
abbrev ei:=54774205683
abbrev ej:=24960
abbrev ek:=18122016928
abbrev el:=45143295514
abbrev em:=64356093691
abbrev en:=0x7fffffffffffff
abbrev eo:=63250341946
abbrev ep:=65446871100
abbrev eq:=872628276
abbrev er:=66537905984
abbrev es:=62277267130
abbrev et:=50596099935
abbrev eu:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ev:=17582571520
abbrev ew:=698613801
abbrev ex:=674809984
abbrev ey:=234881920
abbrev ez:=10119590
abbrev fa:=50164067246
abbrev fb:=1005326016
abbrev fc:=53700201600
abbrev fd:=903303221
abbrev fe:=54539062400
abbrev ff:=52344916992
abbrev fg:=64356093632
abbrev fh:=56707203124
abbrev fi:=18258067456
abbrev fj:=369190272
abbrev fk:=57996438966
abbrev fl:=25769902080
abbrev fm:=64356335296
abbrev fn:=67612434494
abbrev fo:=262143
abbrev fp:=109191936
abbrev fq:=0x3fffffffffffff
abbrev fr:=698613760
abbrev fs:=647498112
abbrev ft:=469878528
abbrev fu:=783999022
abbrev fv:=675072160
abbrev fw:=426086425
abbrev fx:=47983018028
abbrev fy:=58902187392
abbrev fz:=28360312448
abbrev f7:=29451093696
abbrev f8:=45130917376
abbrev ga:=54526160000
abbrev gb:=66521911357
abbrev gc:=15133124352
abbrev ge:=30534647836
abbrev gf:=32715696030
abbrev gg:=63366479611
abbrev gh:=19327353984
abbrev gi:=56707206400
abbrev gj:=62292233914
abbrev gk:=51539607600
abbrev gl:=18119426080
abbrev gm:=30541873152
abbrev gn:=66537902141
abbrev gp:=698781737
abbrev gq:=147492
abbrev gr:=67628437438
abbrev gt:=67628687422
abbrev gu:=937393655
abbrev gv:=67628691328
abbrev gw:=24702186944
abbrev gx:=838864000
abbrev gy:=11012736
abbrev gz:=596379840
abbrev gC:=469876736
abbrev gZ:=45801974400
abbrev hD:=721599168
abbrev hE:=141472
abbrev hH:=125973327
abbrev hJ:=956538432
abbrev hQ:=8650785
abbrev hU:=942442656
abbrev hV:=63125083
abbrev hW:=0xffffffffffffff
abbrev hZ:=55629843699
abbrev ia:=872631552
abbrev ib:=56720621568
abbrev ic:=28353603200
abbrev ie:=0x820820820820
abbrev ig:=0x3ffffffffffff
abbrev ii:=57996438912
abbrev ij:=18119444608
abbrev ik:=869010624
abbrev il:=17987029120
abbrev im:=42006164800
abbrev ip:=886046772
abbrev iq:=494260224
abbrev ir:=460175040
abbrev it:=61083746360
abbrev iu:=61069295672
abbrev iv:=604127232
abbrev iw:=920350134
abbrev ix:=988286650
abbrev iy:=50591839040
abbrev iz:=52626194481
abbrev iA:=64356331579
abbrev iB:=166400
abbrev iC:=990101243
abbrev iE:=238609280
abbrev iL:=32715694080
abbrev iM:=9963904
abbrev iN:=671255040
abbrev iP:=671139968
abbrev i5:=755161920
abbrev i8:=647651328
abbrev ja:=596523200
abbrev jb:=674545664
abbrev jc:=698781696
abbrev jd:=2233928386592
abbrev je:=971480697
abbrev jf:=688036416
abbrev jg:=988286592
abbrev jh:=23622411648
abbrev ji:=60144225792
abbrev jj:=54774205632
abbrev jk:=673712256
abbrev jl:=26178748416
abbrev jm:=28360310784
abbrev jn:=18122279040
abbrev jo:=46233814592
abbrev jp:=62159822400
abbrev jq:=55616474304
abbrev jr:=289669120
abbrev js:=32723437440
abbrev jt:=32723560320
abbrev ju:=59070447095
abbrev jv:=0xffffffffffffffffffffffffffffffffff
abbrev jw:=301991040
abbrev jx:=942981152
abbrev jy:=96669725
abbrev jz:=53448278016
abbrev jH:=27269529600
abbrev jL:=44722028585
abbrev jP:=49492993792
abbrev jQ:=988524160
abbrev jR:=57797726261
abbrev jS:=55848206336
abbrev jT:=1597824
abbrev jU:=41600
abbrev jV:=58888252854
abbrev jW:=59070447040
abbrev jX:=23628178816
abbrev j7:=21480079360
abbrev j8:=374957440
abbrev j9:=443025050
abbrev kc:=460175067
abbrev kd:=64340868859
abbrev ke:=258048
abbrev kf:=16515072
abbrev kg:=1056964608
abbrev kh:=67645734912
abbrev ki:=1090785345
abbrev kj:=2181570690
abbrev kk:=4363141380
abbrev kl:=8726282760
abbrev km:=17452565520
abbrev kn:=674545696
abbrev ko:=788724672
abbrev kp:=92409856
abbrev kq:=9054370
abbrev kr:=108160
abbrev ks:=8912930
abbrev kt:=11184810
abbrev ku:=9177315
abbrev kv:=715653162
abbrev kx:=749731884
abbrev ky:=869219571
abbrev kz:=57811623232
abbrev kF:=61083749888
abbrev kG:=170394240
abbrev kH:=839068800
abbrev kI:=46221440576
abbrev kJ:=31625170944
abbrev kK:=4294967295
abbrev kL:=66521915200
abbrev kM:=0xfffffffffffffffffffff
abbrev kN:=920128896
abbrev kO:=23997276160
abbrev kT:=17986766976
abbrev kU:=40915641600
abbrev kW:=385971648
abbrev kY:=27924211328
abbrev kZ:=28360418944
abbrev la:=54539062450
abbrev lc:=28360312474
abbrev ld:=851968050
abbrev le:=56922430784
abbrev lf:=66537652285
abbrev lg:=17181196320
abbrev lh:=39741231125
abbrev li:=18122850336
abbrev lj:=48415051805
abbrev lk:=18121785376
abbrev ll:=44052975641
abbrev lm:=939575456
abbrev ln:=62159585337
abbrev lp:=62292471424
abbrev lq:=63265546298
abbrev lr:=9437220
abbrev lt:=6124992
abbrev lu:=406634624
abbrev lv:=121714496
abbrev lw:=28998219456
abbrev lx:=44722196480
abbrev ly:=49085340480
abbrev lz:=59978776055
abbrev lA:=374957462
abbrev lC:=5059776
abbrev lD:=30534649628
abbrev lE:=29451204288
abbrev lF:=27269632000
abbrev lG:=12952076288
abbrev lH:=28353601536
abbrev lI:=92409869
abbrev lJ:=715653120
abbrev lK:=673974400
abbrev lL:=11184768
abbrev lM:=738377728
abbrev lN:=436209280
abbrev lO:=10117158
abbrev lP:=1006878780
abbrev lQ:=971243577
abbrev lR:=971480640
abbrev lS:=419534400
abbrev lT:=956534841
abbrev lU:=323749056
abbrev lV:=869010675
abbrev lW:=23622410240
abbrev lX:=17182492800
abbrev lY:=45109741056
abbrev lZ:=56720621620
abbrev l4:=58902187446
abbrev ma:=903306560
abbrev mb:=851971200
abbrev md:=886050048
abbrev me:=443025024
abbrev mf:=18119442464
abbrev mg:=56707206452
abbrev mh:=53448281201
abbrev mi:=62159818752
abbrev mj:=27263078400
abbrev mk:=9150170671482912
abbrev ml:=562298880
abbrev mm:=15711995
abbrev mn:=68702961600
abbrev mo:=57996217728
abbrev mq:=40812308864
abbrev mr:=937393600
abbrev ms:=10485800
abbrev mt:=18122279072
abbrev mu:=46233814619
abbrev mv:=18119428256
abbrev mw:=64356089915
abbrev mx:=26850201600
abbrev my:=973319866
abbrev mz:=100869918
abbrev mA:=805324960
abbrev mB:=425984000
abbrev mC:=1040445312
abbrev mD:=61069299200
abbrev mE:=63265549952
abbrev mF:=27924209664
abbrev mG:=27269529625
abbrev mH:=943245472
abbrev mI:=113452830
abbrev mJ:=45108341376
abbrev mK:=922975680
abbrev mL:=520222656
abbrev mM:=55848206388
abbrev mN:=58902405120
abbrev mQ:=715827882
abbrev mR:=4981952
abbrev mS:=7190208
abbrev mT:=2663040
abbrev mU:=17985194144
abbrev mV:=63366479552
abbrev mW:=33806219231
abbrev mX:=61203521088
abbrev mY:=49085337645
abbrev mZ:=511305600
abbrev nd:=59070221760
abbrev nf:=9963942
abbrev ng:=732695275
abbrev nh:=5592384
abbrev ni:=23997187456
abbrev nj:=15267323904
abbrev nl:=27917289088
abbrev nm:=30064885760
abbrev nn:=30534534912
abbrev no:=0x20820820820820820
abbrev np:=1073741823
abbrev nq:=17986502688
abbrev nr:=39825117205
abbrev ns:=17986750592
abbrev nt:=40915436800
abbrev nv:=63250108032
abbrev nx:=45139100160
abbrev ny:=53448478769
abbrev nz:=62159588928
abbrev nA:=32715573120
abbrev nB:=14176800768
abbrev nC:=29444015808
abbrev nD:=17586241664
abbrev nE:=15133124382
abbrev nF:=57996217782
abbrev nG:=17181722784
abbrev nH:=41888724311
abbrev nI:=68702961663
abbrev nJ:=0xffffffffffffffffffffffffffffffff
abbrev nK:=41449843072
abbrev nL:=20406076608
abbrev nM:=28360310810
abbrev nN:=44040392729
abbrev nO:=53435433009
abbrev nP:=52344913968
abbrev nQ:=0x820820820820820820
abbrev nR:=67628437376
abbrev nS:=45812981760
abbrev nT:=33814218688
abbrev nU:=51266911215
abbrev nV:=23628087296
abbrev nW:=65431142460
abbrev nX:=18122309664
abbrev nY:=46234021915
abbrev nZ:=17986764800
abbrev n1:=40915640320
abbrev n2:=45812812458
abbrev oa:=30541873180
abbrev ob:=28360417306
abbrev oc:=15267324800
abbrev od:=0x820820820820820820820
abbrev oe:=47983017984
abbrev og:=49085337600
abbrev oh:=18122311808
abbrev oi:=46234023488
abbrev oj:=66588503936
abbrev ok:=66588503998
abbrev ol:=45108169386
abbrev on:=65446874880
abbrev oo:=31632773149
abbrev oq:=31632775005
abbrev os:=1039654781
abbrev ot:=56908537152
abbrev ou:=28991141568
abbrev ov:=56922427392
abbrev ow:=63351013115
abbrev ox:=61203517497
abbrev oy:=63250104378
abbrev oz:=55629840435
abbrev oA:=64340865083
abbrev oB:=32723560350
abbrev oC:=46903593664
abbrev oD:=46903593707
abbrev oE:=31625172800
abbrev oF:=25088062912
abbrev oG:=50176125824
abbrev oH:=59993190455
abbrev oI:=47983020800
abbrev oJ:=46903769792
abbrev oK:=22554083328
abbrev oL:=18122014752
abbrev oM:=45143293978
abbrev oN:=0x820820820820820
abbrev oO:=0x7fffffffffffffffffffffffffffffffff
abbrev oP:=0x3fffffffffffffffffffffffffffffff
abbrev oQ:=0x7ffffffffffffffffff
abbrev oR:=0x820820820820820820820820
abbrev oS:=0x20820820820820820820820820820820
abbrev oT:=B 4031
abbrev oU:=B 3839
abbrev oV:=B 4079
abbrev oW:=B 3583
abbrev oX:=B 4091
abbrev oY:=B 3967
abbrev oZ:=B 4027
abbrev o7:=B 2047
abbrev pa:=B 4063
abbrev pb:=B 4094
abbrev pc:=B 4093
abbrev pd:=B 3071
abbrev pe:=B 4087
abbrev pf:=B 3965
abbrev pg:=B 3579
abbrev ph:=B 4030
abbrev pk:=B 3835
abbrev pl:=B 3055
abbrev pm:=B 4015
abbrev pn:=B 3966
abbrev po:=B 4029
abbrev pp:=B 3067
abbrev pr:=B 3951
abbrev ps:=B 4023
abbrev pt:=B 2045
abbrev pu:=B 3063
abbrev pv:=B 3582
abbrev pw:=B 3581
abbrev px:=B 3935
abbrev py:=B 3831
abbrev pA:=B 3567
abbrev pB:=B 2031
abbrev pC:=B 3838
abbrev pD:=B 3039
abbrev pE:=B 2043
abbrev pF:=B 3837
abbrev pG:=B 3807
abbrev pH:=B 3575
abbrev pI:=B 2015
abbrev pJ:=B 3743
abbrev pK:=B 3823
abbrev pL:=B 3963
abbrev pM:=B 3069
abbrev pN:=B 3999
abbrev pO:=(bY,4)
abbrev pP:=(bO,7)
abbrev pQ:=(aU,6)
abbrev pR:=(aS,10)
abbrev pS:=(cC,4)
abbrev pT:=(aW,8)
abbrev pU:=(aY,7)
abbrev pV:=(dj,7)
abbrev pW:=(aQ,6)
abbrev pX:=(bF,7)
abbrev pY:=(da,5)
abbrev pZ:=(dz,8)
abbrev qa:=(aU,7)
abbrev qb:=(aQ,7)
abbrev qc:=(cT,10)
abbrev qd:=(aP,10)
abbrev qe:=(bV,8)
abbrev qf:=(cK,9)
abbrev qg:=(dn,9)
abbrev qh:=(ej,4)
abbrev qi:=(eb,4)
abbrev qj:=(aR,6)
abbrev qk:=(cE,6)
abbrev ql:=(bT,8)
abbrev qm:=(bF,6)
abbrev qn:=(a9,11)
abbrev qo:=(fh,9)
abbrev qp:=(bC,6)
abbrev qq:=(cJ,9)
abbrev qr:=(dq,9)
abbrev qs:=(bN,9)
abbrev qt:=(dp,7)
abbrev qu:=(bP,9)
abbrev qv:=(bS,6)
abbrev qw:=(bM,7)
abbrev qx:=(aR,7)
abbrev qy:=(dv,9)
abbrev qz:=(ey,5)
abbrev qA:=(bG,7)
abbrev qB:=(bU,6)
abbrev qC:=(b4,8)
abbrev qD:=(fr,5)
abbrev qE:=(ez,8)
abbrev qF:=(bB,9)
abbrev qG:=(dd,9)
abbrev qH:=(bD,12)
abbrev qI:=(df,7)
abbrev qJ:=(cG,9)
abbrev qK:=(dC,9)
abbrev qL:=(cU,6)
abbrev qM:=(ff,5)
abbrev qN:=(fe,8)
abbrev qO:=(cI,6)
abbrev qP:=(bE,9)
abbrev qQ:=(dE,10)
abbrev qR:=(gh,4)
abbrev qS:=(gk,4)
abbrev qT:=(fl,4)
abbrev qU:=(es,10)
abbrev qV:=(cN,10)
abbrev qW:=(aK,12)
abbrev qX:=(aX,12)
abbrev qY:=(er,12)
abbrev qZ:=(bB,10)
abbrev q2:=(cY,11)
abbrev q3:=(bZ,11)
abbrev q4:=(bN,10)
abbrev q5:=(ds,10)
abbrev q6:=(cA,11)
abbrev q7:=(cB,11)
abbrev q8:=(gr,12)
abbrev q9:=(gt,12)
abbrev ra:=[pR]
abbrev rb:=[ql]
abbrev rc:=[qZ]
abbrev rd:=[qd]
abbrev re:=[q7]
abbrev rf:=[(aW,9)]
abbrev rg:=[qn]
abbrev rh:=[(fb,10)]
abbrev ri:=[(ji,8)]
abbrev rj:=[qo]
abbrev rk:=[qQ]
abbrev rl:=[pO,qS]
abbrev rm:=[(iw,11)]
abbrev rn:=[(c7,6)]
abbrev ro:=[qa,qD,(lM,5)]
abbrev rp:=[(jc,6)]
abbrev rq:=[(c7,7),(ee,7)]
abbrev rr:=[(bU,7),(cE,7)]
abbrev rs:=[qk,pQ,(bG,6),(ee,6)]
abbrev rt:=[qy]
abbrev ru:=[(b4,9)]
abbrev rv:=[qH]
abbrev rx:=[(jf,5),(lS,4)]
abbrev ry:=[(dx,10)]
abbrev rz:=[(lV,10)]
abbrev rA:=[(jj,9)]
abbrev rB:=[(cS,9)]
abbrev rC:=[(dk,6)]
abbrev rD:=[qc,qd]
abbrev rE:=[qc]
abbrev rF:=[(jp,9)]
abbrev rG:=[(bS,7)]
abbrev rH:=[(bX,11)]
abbrev rI:=[(eh,11)]
abbrev rJ:=[q5]
abbrev rK:=[q6]
abbrev rL:=[qU]
abbrev rM:=[pT]
abbrev rN:=[qr]
abbrev rO:=[(fd,10)]
abbrev rP:=[(cD,11)]
abbrev rQ:=[(dr,9)]
abbrev rR:=[(218157069,4),(c4,7),(ew,6),pX,(du,7)]
abbrev rS:=[(lJ,5),(gy,5),(gz,7),(c7,7)]
abbrev rT:=[qw,(iN,5),(gy,5),(lL,7)]
abbrev rU:=[(bG,6),(ee,6),(iM,5),qx,qy,(dw,7)]
abbrev rV:=[(9177280,5),(8788032,5),qy,(cE,7),(hD,8)]
abbrev rW:=[(dw,6),(fs,6),(aY,6)]
abbrev rX:=[pZ,(gz,6),qB,pQ,(ja,7),(630610240,7)]
abbrev rY:=[(kr,5),(lN,5),(167813760,5)]
abbrev rZ:=[(b4,9),(783813504,9)]
abbrev r3:=[(c7,6),qk,pQ,qD,qj,qC,(cF,9),(dx,9),(aZ,9),(i5,7)]
abbrev r4:=[pZ,(i8,6),(aZ,9),qj,pT,qk,(c7,6)]
abbrev r5:=[(dw,7),pU,(613416960,4)]
abbrev r6:=[qE,(ku,6),qm,qB,(9320675,7)]
abbrev sc:=[qn,qE,qF,(kt,8),qG,(fu,9),(kv,6),(du,6),(kx,6),(11012778,6),(lO,6)]
abbrev sd:=[(lR,9),qI,(10918505,7)]
abbrev se:=[(du,7),qI,(je,10),(fw,7),(lT,7),(hQ,4)]
abbrev sf:=[qJ,qK,(dx,9),(ky,10),(dD,7)]
abbrev sg:=[(lW,5),(21474919680,5)]
abbrev sh:=[(fc,7),(51552193536,5),(eg,7)]
abbrev si:=[(dg,9),(fd,9),(57811619840,9),qm,qL]
abbrev sj:=[(fs,7),(55834578176,5),(iM,5),qM,pV,(mb,7)]
abbrev sk:=[qN,(fs,7),(iM,5),(579340416,5),(md,6),qM,(ib,6)]
abbrev sn:=[(bC,7),(19327427712,5),qb]
abbrev so:=[(jl,5),pV,(jm,7),(cS,9)]
abbrev sp:=[(cV,7),(cI,7),qb,(jg,9)]
abbrev sq:=[(cV,7),(681576960,5),(kG,5),(fz,8)]
abbrev sr:=[qN,(cV,7),(fc,6),qM]
abbrev ss:=[qN,(fz,8),(cV,7),(fc,6),qO,(dk,6),pW,(me,6)]
abbrev st:=[(ic,9),(iN,5),pV,(42949839360,5),qw]
abbrev su:=[qj,qp,(ft,5),qz,(kr,5)]
abbrev sv:=[(ga,7),(60129545728,5),(iN,5)]
abbrev sw:=[(ga,7),pW,qp,(lH,5)]
abbrev sx:=[qp,(jq,7),pW,(mj,5),(kH,5),(hD,7),(hJ,7),(mi,7),(nz,7)]
abbrev sy:=[qj,(fj,6),(jh,6),(gC,5),(dB,7),(lW,5)]
abbrev sA:=[pW,qv,(27917395584,6),qe]
abbrev sB:=[qj,qv,pW,qp,(iL,7)]
abbrev sC:=[qP,(ge,7),(23622411670,7),(369190294,7)]
abbrev sD:=[(fk,10),(ei,9),qE,qL]
abbrev sE:=[(gz,7),qN,(51539610624,4),(ml,4)]
abbrev sF:=[qQ,(cI,7),(mo,8),qg,(nK,9),qR]
abbrev sG:=[pZ,qN,(ii,9),qg,(kN,8),(fy,9),(dF,6),(dG,6),(dp,6),(ib,6),(aY,6),(23628088704,6),(ia,6),(fc,6),(i8,6),qO,(374867328,6),(md,6),(fs,6),(mb,6),(kO,7),(mq,7),(56720834560,7)]
abbrev sH:=[q2,(bU,7),pV,(ik,8)]
abbrev sI:=[qr,(cF,9),(ma,9),(834931776,7),(cZ,6),qB,pQ,(kW,7),(ja,7)]
abbrev sJ:=[q2,(gz,7),(cI,7),qL,(cZ,6),qB,(nL,6)]
abbrev sK:=[q2,(cZ,7),qa,(ik,8),(jq,7)]
abbrev sL:=[(kY,9),(jm,7),(jw,4)]
abbrev sM:=[(jh,8),(dB,7),qb,qx,(fj,8)]
abbrev sN:=[(dr,8),(lc,9),(gj,9),(b7,9),(ms,4)]
abbrev sO:=[(dr,8),(gj,9),(b7,9),qS,(ms,4),(d0,6),(36516134946,5),(nM,7),(ld,6)]
abbrev sP:=[(d0,7),(eo,9),(bJ,9),qT]
abbrev sQ:=[qF,(cZ,6),(eq,6),(df,6)]
abbrev sR:=[(cW,9),(b7,9),(869007411,7),(55629840384,7)]
abbrev sS:=[(688033833,5),(mj,5)]
abbrev sT:=[qF,qq,(cW,9),qs,(ep,9),(ec,10),(66537902080,10),(lf,10),qm,qL,(du,6),qv,(df,6),(mx,6),(bO,6),(jz,6),(jH,6),pQ,(kx,6),(dG,6),(gm,6),(ew,6),(cZ,6),(ip,6),(ib,6),(ge,7),(fx,7),(cP,8),(jL,7),(iq,7),(bT,7),(bP,8)]
abbrev sU:=[(cW,9),(du,6),(mx,6),(bP,8)]
abbrev sV:=[(bV,9),qG,(my,9),(ea,6)]
abbrev sW:=[qG,(eo,9),qs,qS,(gq,4),pO,(ge,7),(eq,6)]
abbrev sX:=[(bJ,10),qx,(dt,9),qg]
abbrev sY:=[(dg,9),(lQ,9),(62174527488,9),(mB,5),(nO,6),(ln,8)]
abbrev sZ:=[(gx,5),(fj,8),(973319808,9),(aW,9),qz]
abbrev s3:=[(nP,5),(jl,5),(954204216,6)]
abbrev s4:=[pT,(ic,8),(gi,8),(mD,8),pS,(iv,4),(jw,4),pY,(gx,5),(61069069824,6),(61069295616,6),(939757056,6)]
abbrev s5:=[(cO,11),qs,(dt,9),(cN,9),(gf,10)]
abbrev s6:=[pT,qs,qP,qg,(cO,10),(d0,6),pW]
abbrev s7:=[(ea,7),(dG,7),(eq,7),qP]
abbrev s8:=[qQ,(ld,7),(14380470,9),(647653798,9)]
abbrev s9:=[(mJ,8),(41449687424,8),qx,(nS,7),(gZ,7)]
abbrev ta:=[(nR,11),qf,(ii,9),(dt,9),pT,(lp,9)]
abbrev tb:=[pX,(9699365,5),(55834574900,5),(213044,5),(52613349425,5)]
abbrev tc:=[(iz,8),(jz,7),(fi,4),(jL,7),(nW,7)]
abbrev td:=[qt,(ib,6),(dG,6),qO,(kO,8)]
abbrev te:=[qt,(jS,5),(nV,5),(55834787840,5),(53700198400,5),(dF,7)]
abbrev tf:=[pX,(du,7),(fd,9),qK,(lr,4),pO,(fw,7),(hQ,4),(eq,6),(ip,6),(c4,7)]
abbrev tg:=[(dr,9),(11182122,7),(iB,4)]
abbrev th:=[(jT,5),(91520,5),(mR,4)]
abbrev ti:=[(mS,8),(iq,8),qe,(jU,4)]
abbrev tj:=[(iq,8),(fz,8),qe,(lw,9),qq,(ir,9),qf,(33806219200,10),(25776095232,4),(167772800,4),(mT,5),(jl,5),(426086400,6),(oc,7)]
abbrev tk:=[qy,(mJ,8),(gZ,8),(50176122880,9),(ly,10),(oc,7)]
abbrev tm:=[(58888249398,10),(gi,9)]
abbrev tn:=[(lp,10),(jX,9),(mo,9),qi]
abbrev tp:=[qr,qo,qV,(gi,9),pU,(kW,7),(ia,7),(ot,7)]
abbrev tq:=[qU,qu,(jp,9),(iC,10),(ou,7),(hD,7),(hJ,7),(mX,7)]
abbrev tr:=[(cN,9),(d0,7),(56908533813,7)]
abbrev ts:=[(bV,9),(iE,8),(306708480,4)]
abbrev tu:=[(973316154,7),(iu,7),(oy,7),(63250341888,7)]
abbrev tv:=[(dg,8),qK,(62174760960,9),(it,8),qu]
abbrev tw:=[(cO,11),(29444126400,9),qu,(iC,10),(64340627195,10)]
abbrev tx:=[qK,pO,(10488320,4),(426088025,8)]
abbrev ty:=[qu,(eo,9),(990097467,8),(64340623419,8),(64340865024,8)]
abbrev tz:=[q3,(lq,11),(oz,9),(1005563963,10),(64356331520,10),(oA,10)]
abbrev tA:=[(cZ,7),(dg,8),qa,(lZ,8),(jR,9)]
abbrev tB:=[(jm,7),(iE,8),(jX,8),(gm,7)]
abbrev tC:=[(783813504,9),(oC,10)]
abbrev tD:=[pO,(iB,4),(838864050,6)]
abbrev tE:=[qh,(340787200,4),pS]
abbrev tF:=[(cD,10),(gw,9),(oE,9),qf,qh,pS,qi,(nh,5)]
abbrev tG:=[(gm,7),(j8,8),(jX,8),(jT,5),(j7,4)]
abbrev tH:=[(c0,9),qq,qP,(gw,9),(js,9),qf,(oF,10),(j7,4),(340787200,4),qi,pS,(iE,7),(ni,7),(22554170688,7)]
abbrev tI:=[(aZ,9),(oI,7),(40359055360,7)]
abbrev tJ:=[(fj,8),(cZ,7),qt,(lU,7),pS]
abbrev tK:=[(ea,7),pP,(dD,7),pU]
abbrev tL:=[q4,qo,(eo,9),(iL,8),(771940398,8)]
abbrev tM:=[(fn,11),qV,(dt,10),(aY,8),(lD,9),pP,(iv,4),qi,(gq,4),pS,qA,qh]
abbrev tN:=[q6,(fa,11),(fn,11),qU,(dt,10),(jU,4),qw,pP,qe,qA,(dB,8),pO,(gC,5),qT]
abbrev tO:=[(fa,11),(cO,11),(fn,11),q5,qV,(dt,10),(lD,9),pO,pU,pP,(ft,6),qT,(iv,4),qA,(gq,4),(iB,4),qh]
abbrev tP:=[(le,10),(dw,7),qR,(9177280,5)]
abbrev tQ:=[q4,qo,qu,(kJ,8),(c4,8)]
abbrev tR:=[qc,(61218463296,10),qd,(mV,11),(jQ,10),(lE,11),(dl,11),(1005567680,11),(oJ,11),(ik,8)]
abbrev tS:=[(mB,5),(289738752,5),(26172555264,5),(jH,7)]
abbrev tT:=[(aU,8),(613564416,5),(gp,9),(kx,7),pP]
abbrev tU:=[(ku,7),pX,(bU,7),(nf,7)]
abbrev tV:=[pX,pP,qa,(fx,8),(jL,8)]
abbrev tW:=[(cD,11),(lE,11),(31632774976,11),(gw,10),(js,10),(cK,10),(33806217216,9),(jH,7),(jw,4),(jr,4),qt,(mF,7),qT,(fi,4),pS,(gm,7)]
abbrev tX:=[(5858688,5),(nh,4),(lC,4)]
abbrev tY:=[(iz,8),qI,(hQ,4),(mG,7),(ln,7)]
abbrev tZ:=[(bV,9),(j9,8),(lA,9)]
abbrev ua:=[(ez,9),(ix,10),(fu,10),(kt,9),(511305630,11),q6,(dr,8)]
abbrev ub:=[(dk,8),(cG,10),(ew,7)]
abbrev uc:=[(ip,8),(dc,10),(cF,10),(j8,8)]
abbrev ud:=[(dr,9),(dc,10),(cG,10),(cF,10),(fu,10),(aZ,10),pP,qA]
abbrev ue:=[(nP,5),(939753528,6),(dg,8),(lF,9),(it,9),(iu,9),(289738752,5)]
abbrev uf:=[pY,qb,(60129775104,8),(bM,8)]
abbrev ug:=[(kG,5),(5768576,4),qz,(369100160,5),(lN,5),(me,7)]
abbrev uh:=[qO,(d0,8),(b7,10),qM,(eg,8),(51552190512,5)]
abbrev ui:=[(df,8),(289669137,5),(35995779072,5),(lF,9),(fw,8),(gp,9),(lx,8),(35442130977,5)]
abbrev uj:=[(mT,5),(bC,8),(aR,8),(lt,8),(mS,8),(511182720,9),(112320,6),(124800,6),(251659200,6),(lC,5),(238551936,6),(302064768,5),(jT,5)]
abbrev uk:=[(ea,8),(aY,8),(eq,8),qi]
abbrev ul:=[(dD,8),(lP,9),(1006882560,9),qe,(jU,4)]
abbrev um:=[(iz,8),(oK,5),(18258067473,5),(mM,8),(21480079380,5),(52626194432,5),(jS,5),(cU,7),(14110773,7)]
abbrev uo:=[(nU,13),(cH,12),(gg,12),(iA,12),qW,q8,(ec,11),(1056694334,11),(n2,9),(cP,10),(fa,10),(lr,4),(oa,7),(lO,7),(ep,9),(ky,10),(ob,8),(fk,11),pX]
abbrev up:=[(oq,12),(os,12),qX,(lz,12),(kd,12),qY,(mY,11),(mm,10),(520222687,10),(ov,7),(ow,10),(494262109,10),(mX,7),(ox,7),(kW,7),(15179328,7)]
abbrev uq:=[(oB,12),qH,qX,(gn,12),(lA,9),(nf,7),(kY,8),(mh,10),(kc,10),(kv,7),(oD,11)]
abbrev ur:=[qH,(aV,12),(kd,12),(iA,12),qY,(357913941,9),(jQ,10),(58902405174,11),(mg,9),(l4,11),(kF,8),(lR,9)]
abbrev ut:=[(29451204315,12),(bW,12),(gg,12),(fm,12),qY,(ok,12),qW,q8,q9,(gv,12),(lc,9),(j7,4),(mW,11),q3,(cU,7),(aX,11),(fi,4),(ol,7),(dF,7),(on,9),(47994374956,8),(38177343715,8),qR,qE]
abbrev uu:=[(np,13),(cH,12),qn,(hZ,11),(kz,11),(fg,11),qc,(cW,10),(62174531136,10),(fb,9),(mh,9),(ny,9),(53448481856,9),qJ,(cF,9),(f7,9),(gb,10),(jr,4),(dl,10),qq,(fi,4),qC,(kJ,7),(jq,7),(ei,9),(kL,10),qF,(ml,4),qm,(nB,4),(c4,7),(nz,7),(8652864,4),(61218459648,7),(du,6),qI,(nC,6),(990101184,8),(53448281152,9),(dg,9),(aV,11),(mm,10),(14646775,10),(54774414579,10),(gg,11),(nI,12),(mn,11),(16777215,11),(lT,7)]
abbrev uv:=[(gu,12),(cH,12),(ed,12),qX,(bW,12),qW,q8,q9,(gv,12),(cS,8),(15445690,9),(nT,11),pY,(dl,11),qf,(ks,4),qg,qR,(579338240,4),(8915106,5),(mL,10)]
abbrev uw:=[(gu,12),(ed,12),(aV,12),qX,(oH,12),(56720624896,9),q4,(1039654720,11),qV,(gq,4),(50176122926,10),(c0,9),(771940352,6),(613416960,4),(gC,5),(477102080,5),(149760,4),(lr,4),(jS,5),(39738298405,7)]
abbrev ux:=[(ed,12),(aV,12),qX,(em,12),(fm,12),qY,qW,q9,(gv,12),ql,(63265546240,9),(cG,10),qu,(lw,9),(iq,8),qe,(783998976,8),qK,(ir,9),(671252520,5),qU]
abbrev uy:=[qH,(bW,12),(em,12),qY,qW,q8,q9,qn,(bX,11),(mE,11),(nR,11),(dc,9),qJ,(cF,9),qF,qG,(fu,9),(fz,8),qp,(lL,6),(mx,6),(ip,6),(lp,9),qL,(ku,6),(kt,8),qP,(cW,9),qq,qm,qO,(ik,8),(ep,9),(i8,6),(cO,10),qs,qg,(ei,9),pW,(b7,9),(mF,6),(c4,7),(bO,6),(eg,6),(45801802368,5),qf,(mG,7),(kv,6),(jz,6),(374867328,6),(62292471482,10),(gj,9),(nF,9),(ii,9),(gg,11),(fk,10),(dD,6),(dF,6),(dG,6),qE,pZ]
def uB (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (let d:=n % 128;if d<36 then (List.range 6).map (fun c=>(6*(d/6)+c,6*(d % 6)+c)) else if d<72 then (List.range 6).map (fun r=>(6*r+(d-36)/6,6*r+(d-36) % 6)) else ((List.range 36).filter (fun i=>i/6<(i % 6))).map (fun i=>(i,6*(i % 6)+i/6)))++uB (n/128)
set_option maxHeartbeats 0 in
lemma acb:((((((((d9 nj 134266880 15133057024 fo 0 0 3 []&&V (uB 4741) 218157069 nj a4 a4)&&d9 bS ev lG bA 0 0 5 [])&&((d9 lH 17582555136 10771046400 bA 0 0 4 []&&d9 iL ev 15133122560 aL aB 137376 6 [qv,(nj,4),(lH,5)])&&V (uB 1069701) c4 iL a4 a4))&&((V (uB 10336896919) ew bS a4 a4&&d9 nl 17179869312 10737419776 255 0 0 4 [])&&d9 aQ 17582522496 10770974208 bA 32 33 6 [(nl,5)]))&&((V (uB 0x957b40240b48) bF aQ pb oY&&ph.all (fun a=>pb.contains a))&&V (uB 0x957ba0240b48) du aQ pb oY))&&(((((d9 bB kn lI aI aM 579483813 9 rR&&d9 gx 805308544 33555456 255 0 0 4 [])&&V (uB 958601) lJ gx pe po)&&((V (uB 12202296470) gy gx pe po&&d9 nm 17179918336 12884967424 511 0 0 3 [])&&d9 bS ev lG bA 32 34 6 [(nm,4)]))&&((V (uB 0x996c1103cb9d) gz bS pe oX&&V (uB 10336995223) c7 bS pe oX)&&d9 b4 lK 58720832 aL aG 8788195 8 rS))&&((V (uB 38) 783813504 b4 pe pe&&V (uB 1836654512968) bG bS pc oU)&&V (uB 15680767048) ee bS pc oU)))&&(((((V (uB 858006) iM gx pc po&&V (uB 1802680650568) aR aQ pc oY)&&V (uB 11935958417) bM bS pc oX)&&((d9 gC 402702336 67174400 255 0 0 4 []&&V (uB 0xd5dc1123cb48) iN gC pc oU)&&V (uB 956310) gy gx pc po))&&((V (uB 0x58d5dc11440b9d) lL bS pc oX&&d9 dv 673745024 42082816 aL aG 8796385 8 rT)&&V (uB 0xb5ac11440b9d) dw bS pc oX))&&((d9 aS ex fp aE bH 37053155555 9 rU&&V (uB 775190) 9177280 gx pc po)&&V (uB 10030943048) 8788032 nl pc oY)))&&(((((V (uB 1284048685896) cE aQ pc oY&&V (uB 0xb19ba8224b48) bM bS oW oX)&&d9 gZ 671123584 45130850816 aL 32 32 7 [qw])&&((V (uB 0x265acdd41103cec8) hD gZ pc oW&&d9 dx 674007168 58864192 aI aM 562694436 9 rV)&&V (uB 0x957b41440b48) aU aQ pm oY))&&((V (uB 11935958417) bM bS oT a4&&pm.all (fun a=>oT.contains a))&&V (uB 8331) bG bS oT a4))&&((d9 aR 134267008 100672256 bA 0 0 5 []&&d9 aW iP 100803328 b6 aB 137313 7 [(bM,6),(bG,6),qj])&&V (uB 1069707) i5 iL oT a4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acc:((((((((d9 ko iP 117584704 fq aA 2144 8 [pT,(i5,7)]&&V (uB 10336995223) c7 bS pm oU)&&d9 b4 lK 58720832 aL 32 33 7 rn)&&((V (uB 1069839) fr gC pm oU&&V (uB 12189599005) ey nl oW oY)&&pA.all (fun a=>oW.contains a)))&&((d9 bG 671139840 67240704 bA 0 0 6 []&&d9 aW iP 100803328 b6 aB 141411 8 [qz,qA,(bM,6)])&&V (uB 12752948936) aS aS pB pc))&&((V (uB 93249672) da gC pr oU&&V (uB 972296) aY aR a4 a4)&&V (uB 110004381) aR aQ pr oY))&&(((((V (uB 859421) ey nl pr oY&&d9 aW iP 100803328 b6 aG 9312419 8 [pY,(aY,6),qx,qz])&&V (uB 972296) aW aW pK pr)&&((V (uB 12739167510) lJ gx oV po&&V (uB 0) aW aW oV pm)&&V (uB 1628887583560) i8 aQ oV oY))&&((oV.all (fun a=>a==kl||pA.contains a)&&d9 aS ex fp aE 32 32 9 rf)&&oV.all (fun a=>a==bH||pB.contains a)))&&((oV.all (fun a=>a==kj||pr.contains a)&&oV.all (fun a=>a==kk||pK.contains a))&&d9 aS ex fp aE aB 141412 9 [(lJ,5),pT,(i8,7)])))&&(((((V (uB 0x957b57628796) aU aR oZ oU&&V (uB 10031548310) cE aR oZ oU)&&V (uB 1284048670408) i5 gZ oZ oW)&&((d9 aZ cQ dy aI aB 137443 9 [pQ,qk,(i5,8)]&&V (uB 10336995223) c7 bS oT oU)&&V (uB 10031548310) cE aR oT oU))&&((V (uB 0x957b57628796) aU aR oT oU&&V (uB 1069839) fr gC oT oU)&&V (uB 0xb5ac11440b9d) dw bS a4 a4))&&((V (uB 1563653557149) fs bS oT a4&&d9 dz 538462336 109191424 b6 aB 137313 7 rW)&&V (uB 0x996c1103cb9d) gz bS oT oU)))&&(((((V (uB 1284038903702) bU aR oT oU&&d9 nn 17582522368 12952012544 fo 0 0 3 [])&&d9 ft 402702336 67176192 bA 0 0 4 [])&&((d9 dB ev 12952078080 aL aB 137376 6 [qv,(nn,4),(ft,5)]&&V (uB 0x996c1103cb9d) ja dB oT oU)&&d9 630610240 538200064 92410176 aL aA aA 6 [qB,pQ]))&&((d9 cF 538724480 125972800 aE bH 35996182688 8 rX&&d9 dx 674007168 58864192 aI aB 137250 8 [qk,qC,(ja,7)])&&ps.all (fun a=>pe.contains a)))&&((V (uB 136447895) ee bS pe oX&&V (uB 1629257483536) lM gx pm po)&&d9 bT jb kp aL aB hE 7 ro)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acd:((((((((V (uB 1284036102984) bU aQ po oY&&po.all (fun a=>pc.contains a))&&d9 jc 673480704 25300992 bA 0 0 5 [])&&((d9 bT jb kp aL 32 33 7 rp&&V (uB 136447895) ee bS oT a4)&&oT.all (fun a=>a==kf||ps.contains a)))&&((d9 aZ cQ dy aI aA ef 8 rq&&oT.all (fun a=>a==kg||pm.contains a))&&d9 aZ cQ dy aI 32 32 8 rb))&&((oT.all (fun a=>a==4032||po.contains a)&&d9 aZ cQ dy aI aA ef 8 rr)&&oT.all (fun a=>a==kl||(B 3519).contains a)))&&(((((d9 aZ cQ dy aI aG kq 8 rs&&V (uB 12752948936) aS aS pE pc)&&V (uB 2233939103432) dv b4 pg pe)&&((d9 aS ex fp aE 32 32 9 rt&&V (uB 12752948936) aS aS pL oV)&&V (uB 7441) kr nl oY oY))&&((pf.all (fun a=>oY.contains a)&&d9 lN 402653312 33555968 511 0 0 4 [])&&V (uB 952264) 167813760 lN pf pf))&&((d9 bC 402686080 33629696 bA aB 141474 7 rY&&V (uB 1525643494416) aY bC pk pf)&&V (uB 0xb1a41103cb48) aY aQ oX oY)))&&(((((V (uB 2233939103432) dv b4 oX oT&&oX.all (fun a=>a==bH||pE.contains a))&&oX.all (fun a=>a==kl||pg.contains a))&&((oX.all (fun a=>a==kj||pL.contains a)&&oX.all (fun a=>a==kk||pk.contains a))&&d9 aS ex fp aE 32 33 9 [(aY,8)]))&&((d9 aS ex fp aE aB 137442 9 [pU,(dw,6),(dv,8)]&&V (uB 2233939103432) dv b4 oW pe)&&V (uB 12752948936) aS aS oY oV))&&((V (uB 12752948936) aS aS oU oX&&V (uB 1318411325128) b4 dv o7 pc)&&V (uB 0) dz dz a4 oT)))&&(((((V (uB 1629258680214) i8 aR a4 a4&&V (uB 0x957b41440b48) aU aQ oV oY)&&V (uB 1284049487126) fr gx oV po)&&((V (uB 1629257483536) lM gx oV po&&V (uB 1284036102984) bU aQ pc oY)&&V (uB 10031548310) cE aR a4 a4))&&((V (uB 0x957b57628796) aU aR a4 a4&&V (uB 8331) bG bS a4 a4)&&V (uB 136447895) ee bS a4 a4))&&((a4.all (fun a=>a==kf||pe.contains a)&&a4.all (fun a=>a==kg||oV.contains a))&&a4.all (fun a=>a==4032||pc.contains a))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ace:((((((((a4.all (fun a=>a==kl||oW.contains a)&&V (uB 0x5acddc11440ec8) aW dz a4 oT)&&V (uB 10336995223) c7 bS a4 a4)&&((d9 a9 bI db cR aA ef 10 rZ&&d9 a9 bI db cR aA aA 10 [pR,(dx,10)])&&oV.all (fun a=>a==ki||pm.contains a)))&&((d9 a9 bI db cR aG 9840739 10 [qa,(ko,9),qC,qD]&&d9 a9 bI db cR 32 32 10 ra)&&a4.all (fun a=>a==ki||oT.contains a)))&&((oT.all (fun a=>a==ke||oZ.contains a)&&d9 a9 bI db cR 32 32 10 [(aZ,10)])&&d9 a9 bI db cR oN 0x8e18618a4964924 10 r3))&&(((((a4.all (fun a=>a==ke||oX.contains a)&&d9 a9 bI db cR 32 33 10 rt)&&a4.all (fun a=>a==kj||oY.contains a))&&((a4.all (fun a=>a==kk||oU.contains a)&&a4.all (fun a=>a==bH||o7.contains a))&&d9 a9 bI db cR 32 33 10 ru))&&((d9 a9 bI db cR jd 2513135868194 10 r4&&V (uB 37) fu bB pn ph)&&V (uB 755016) dw bS oU oX))&&((V (uB 1525655144605) aY aQ oU oY&&d9 ks 524320 8388610 15 0 0 3 [])&&V (uB 1321529085640) 613416960 ks oU pb)))&&(((((d9 cF 538724480 125972800 aE aB 153762 9 r5&&V (uB 4) dc cF oU oU)&&V (uB 111215760) ez dz a4 oT)&&((V (uB 1) bB aZ a4 a4&&V (uB 14350877840) kt dz a4 oT)&&V (uB 0x996c10428797) ku bS a4 a4))&&((V (uB 0x957b57604796) bF aR a4 a4&&V (uB 1284038903702) bU aR a4 a4)&&V (uB 0x4cb9a841040b48) 9320675 iL a4 a4))&&((d9 dc 1853600 8532295 aE aM 562702496 8 r6&&V (uB 0x4cb59bb1440ec8) dd dc a4 a4)&&V (uB 4737) fu aZ a4 a4)))&&(((((V (uB 11947509655) kv bS a4 a4&&V (uB 1284037953430) du aR a4 a4)&&V (uB 136349591) kx bS a4 a4)&&((V (uB 0xb19c10428797) 11012778 bS a4 a4&&V (uB 1629258532758) lO aR a4 a4)&&oT.all (fun a=>a==63||ph.contains a)))&&((d9 bD fv hH de 32 33 11 rc&&d9 bD fv hH de 32 32 11 rg)&&oY.all (fun a=>a==63||pn.contains a)))&&((d9 bD fv hH de 32 33 11 [(fu,10)]&&d9 bD fv hH de 32 33 11 ra)&&d9 bD fv hH de aA ef 11 [(dc,10),pR])))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acf:((((((((d9 bD fv hH de no 0x259659658a28e28e0 11 sc&&d9 np 943507616 130234207 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 rv)&&V (uB 1287015908503) df aQ oT oY)&&((V (uB 51) cG dc a4 a4&&ph.all (fun a=>oT.contains a))&&d9 lP 939573280 67305500 b6 0 0 7 []))&&((V (uB 4879) lQ lP oT oU&&d9 dC 941916192 29560857 aE 32 32 8 [(lQ,8)])&&V (uB 1) lR dC oT oT))&&((d9 191406 51360 140046 aL 0 0 6 []&&V (uB 0xb5a851044bc8) 10918505 191406 a4 a4)&&d9 je 941918240 29562457 aC aB hE 9 sd))&&(((((V (uB 1285136993096) jf ft oZ oU&&V (uB 955153) lS nn oZ oU)&&d9 hJ 939558912 16979520 aL aA 2209 6 rx)&&((V (uB 0x957347444ec8) fw hJ ph oZ&&V (uB 966792) lT hJ ph oZ)&&V (uB 124109000) hQ ks oT pb))&&((d9 cH hU hV aD bH 42489485604 11 se&&oZ.all (fun a=>oT.contains a))&&V (uB 0x6ae808b2258ec8) fx iL a4 a4))&&((d9 fa 671140000 49492927246 aT aB hE 9 [qG,pU,(fx,7)]&&V (uB 1318139889559) ky fa oT oU)&&V (uB 0xb5d410620848) dD aQ oZ oY)))&&(((((V (uB 11102489416) lU aQ oV oY&&V (uB 775190) jg b4 oV pe)&&d9 fb 942409856 62916160 hW aB 133410 9 [(lU,7),qD,(jg,9)])&&((V (uB 775190) fb fb pe oV&&V (uB 0x99a3b2058ec8) lV cF pm oU)&&d9 cH hU hV aD 32 33 11 ry))&&((d9 cH hU hV aD aM 612772002 11 sf&&d9 cH hU hV aD 32 33 11 rh)&&d9 cH hU hV aD 32 33 11 rz))&&((d9 cH hU hV aD aB 141540 11 [qI,qC,qJ]&&V (uB 96653000) fc aQ pa oY)&&px.all (fun a=>pa.contains a))))&&(((((V (uB 1596409106120) eg aQ pa oY&&V (uB 727432) lW nl oU oY)&&pG.all (fun a=>oU.contains a))&&((V (uB 0x5cd208b1e5cec8) 21474919680 nl pG oY&&d9 jh 17179885696 6442525952 fo aA 2210 7 sg)&&V (uB 99409295) ji jh (B 3551) pG))&&((V (uB 95241359) ji jh pI pG&&V (uB 96653000) 51552193536 nl pa oY)&&pa.all (fun a=>a==kj||px.contains a)))&&((d9 cS lX lY aL aA ef 8 [(fc,7),(eg,7)]&&pa.all (fun a=>a==kl||(B 3551).contains a))&&d9 cS lX lY aL 32 32 8 ri)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acg:((((((((pa.all (fun a=>a==bH||pI.contains a)&&d9 cS lX lY aL aB 137441 8 sh)&&V (uB 39) jj cS pa pa)&&((d9 cT 17985964160 37643879488 aE 32 32 9 rA&&V (uB 0x2f66ea085145cec8) fy cT oU pa)&&V (uB 0x5cd1dc10228b48) lZ cS oU pa))&&((d9 l4 17986750624 40915436822 aC aA 2144 10 [(fy,10),(lZ,9)]&&V (uB 38) hZ l4 oT oU)&&V (uB 0x4ab9dc10228b48) dg cS oT pa))&&((V (uB 11947608008) ia aQ oX oY&&d9 ma 806635520 96671040 aO 32 33 8 [(ia,7)])&&V (uB 0x12ae68ea0821e5cec8) fd ma oT oX))&&(((((V (uB 0x4abdabb043cec8) 57811619840 ma oT oX&&V (uB 0x4ab9a3a163cb9d) cU aR a4 a4)&&d9 eh nq nr aT aM 613554273 10 si)&&((V (uB 1) kz eh oT oT&&d9 aP dh di aI 32 32 9 rB)&&V (uB 0x5cd208b1e5cec8) fe aW pI pr))&&((V (uB 1594792086344) fs bS o7 oX&&pt.all (fun a=>o7.contains a))&&V (uB 776891) 55834578176 nl pt oY))&&((V (uB 12191810582) iM gC o7 oU&&V (uB 14244220616) ff gC pc oU)&&pt.all (fun a=>pc.contains a))))&&(((((V (uB 972296) dj bS pc oX&&V (uB 0xb1a3b8224816) mb bG pt pA)&&V (uB 0x5cd208b1e5cec8) fe aW o7 pm)&&((V (uB 1632377360072) 579340416 gx o7 po&&V (uB 1525911013398) md aR a4 a4)&&V (uB 773832) ff gx o7 po))&&((V (uB 0xb1aba822481d) ib aR a4 a4&&o7.all (fun a=>a==kh||pI.contains a))&&d9 fy ns nt aE 32 32 9 [(fe,9)]))&&((o7.all (fun a=>a==4032||pt.contains a)&&d9 fy ns nt aE bH 37087234338 9 sj)&&d9 fy ns nt aE jd 2444433180833 9 sk)))&&(((((V (uB 0x275eea08a225cec8) cT fy pc o7&&V (uB 7441) aQ bC pf pf)&&d9 nv 18119395456 45130712576 b6 32 32 8 [(aQ,8)])&&((V (uB 1526180365334) gy gC o7 oU&&V (uB 58) da gx pt po)&&d9 dk jk 41943552 fo aA 2210 7 [(gy,5),pY]))&&((d9 cV jk nx b6 32 32 8 [(dk,8)]&&V (uB 1594360874383) ji jh pw pG)&&d9 kF 18121492480 42962257408 b6 32 32 8 ri))&&((V (uB 124798920) bC aQ pc oY&&V (uB 136792008) 19327427712 nl po oY)&&V (uB 969672) aQ aQ po oY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ach:((((((((d9 ic 17582555264 10771047936 aL aB 137441 8 sn&&V (uB 0xb9abb165cec8) cS ic pM po)&&V (uB 1594359990173) eg aR a4 a4)&&((V (uB 969672) aQ aQ pc oY&&pc.all (fun a=>a==kj||pf.contains a))&&d9 aP dh di aI 32 32 9 [(nv,9)]))&&((pc.all (fun a=>a==bH||pt.contains a)&&d9 aP dh di aI 32 32 9 [(cV,9)])&&pc.all (fun a=>a==kl||pw.contains a)))&&((d9 aP dh di aI 32 32 9 [(kF,9)]&&pc.all (fun a=>a==km||pM.contains a))&&d9 aP dh di aI aG 9578659 9 [(eg,6),qb,pV,qM]))&&(((((V (uB 0x275eea085145cec8) cT cT oT pa&&d9 aP dh di aI 32 32 9 [(jg,9)])&&V (uB 7561) aP aP pe pc)&&((d9 dk jk 41943552 fo 0 0 5 []&&d9 cV jk nx b6 32 32 6 rC)&&V (uB 1563655786184) 681576960 gx oW po))&&((V (uB 12201397192) kG gx oW po&&V (uB 1802311667400) fz aW oW pm)&&V (uB 1596140670664) jl gx pd po))&&((V (uB 0x58d20882258ec8) dj bS pd oX&&V (uB 0xb1a3b8244b48) jm bS pd oX)&&V (uB 0xb9abb165cec8) cS ic pd po)))&&(((((d9 aP dh di aI aG 8530084 9 so&&V (uB 99534102) cV cV oY oW)&&V (uB 7561) cI aQ oY oY)&&((V (uB 1802680766152) jg dv oY pc&&d9 aP dh di aI aG 8530082 9 sp)&&V (uB 7561) cV cV o7 oW))&&((V (uB 0x5cd5d411644b9d) fc aR a4 a4&&V (uB 109824785) fe dz a4 oT)&&V (uB 1560014915613) fz dz a4 oT))&&((V (uB 1836771854365) cI aR a4 a4&&V (uB 107907101) aQ aR a4 a4)&&V (uB 1525804174237) me bS a4 a4)))&&(((((a4.all (fun a=>a==kh||pa.contains a)&&d9 aP dh di aI aG 8800546 9 sq)&&a4.all (fun a=>a==km||pd.contains a))&&((d9 aP dh di aI aG 9582753 9 sr&&d9 aP dh di aI ie 0x8e38e38e2861 9 ss)&&d9 fg jn jo aH 32 32 10 rh))&&((d9 fg jn jo aH aA aA 10 rD&&d9 fg jn jo aH 32 32 10 rE)&&d9 fg jn jo aH 32 32 10 rd))&&((V (uB 0x2e68ee081143cb48) fh cS oU pa&&d9 bN mf 47311945756 aE 32 32 9 rj)&&V (uB 4879) cW bN oT oU)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aci:((((((((V (uB 624513) 62174531136 bN oT oU&&d9 1056444288 943196288 113248000 hW 0 0 8 [])&&V (uB 38) fb 1056444288 oT oU)&&((d9 mg 17985194016 38722012436 fq 32 31 8 rj&&V (uB 4879) mh mg oT oU)&&d9 ny 17985437728 35463041041 ig 32 31 8 [(dg,9)]))&&((V (uB 1) 53448481856 ny oT oT&&V (uB 0xb59c10a2881d) f7 dc a4 a4)&&V (uB 8331) mi hJ oZ oZ))&&((d9 jp 18119428096 44040394304 aO aA ef 8 [(hJ,7),(mi,7)]&&V (uB 7441) jp jp pN oZ)&&V (uB 0xd5dc1123cb48) iN gC po oU))&&(((((V (uB 1630777233096) 42949839360 nl po oY&&V (uB 11935958417) bM bS po oX)&&d9 bJ cX f8 aE aM 580004128 9 st)&&((V (uB 6672) bC aR a4 a4&&V (uB 80420232) jq iL oT a4)&&V (uB 37) mj lH oT a4))&&((V (uB 11947608008) kH lH oT a4&&V (uB 1317606016401) hD iL oT a4)&&V (uB 10056910225) jf lH oT a4))&&((V (uB 955153) lS nn oT oU&&V (uB 122700817) mi hJ oT oT)&&V (uB 7441) nz hJ oT oT)))&&(((((V (uB 7441) bC aQ oY oY&&V (uB 0x58d20882258ec8) ga iL o7 a4)&&V (uB 47) 60129545728 nl o7 oY)&&((V (uB 1630881992392) iN gx o7 po&&V (uB 6672) bC aR oW oW)&&V (uB 95323153) kr nl oW oY))&&((d9 bV 402702464 100738816 aL aM 579479649 7 su&&V (uB 107318984) ic bV oV oW)&&V (uB 7441) ga gZ pd oW))&&((V (uB 0x58d20882258ec8) ga iL a4 a4&&d9 bJ cX f8 aE aA 2209 8 [(bC,7),pW])&&d9 bJ cX f8 aE aB 145633 8 sv)))&&(((((d9 bJ cX f8 aE 32 32 8 [(gZ,8)]&&d9 bJ cX f8 aE 32 32 8 [(ic,8)])&&d9 bJ cX f8 aE 32 32 8 [(ga,8)])&&((d9 bJ cX f8 aE aG 9316513 8 sw&&d9 dl cX kI aT 32 32 9 rF)&&oT.all (fun a=>a==kh||pN.contains a)))&&((d9 dl cX kI aT 32 31 9 [(bJ,10)]&&d9 dl cX kI aT mk 9722056372533411 9 sx)&&d9 dl cX kI aT 32 32 9 [(bJ,9)]))&&((V (uB 93241480) gb dl a4 a4&&V (uB 15590592200) jr ks oT pb)&&V (uB 8331) cJ aZ a4 a4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acj:((((((((V (uB 121818056) fi ks oT pb&&V (uB 37) kJ iL oT a4)&&d9 nA 17582522496 15133050624 kK 32 32 7 [qb])&&((d9 fj 268451968 100738304 fo 0 0 5 []&&V (uB 29) jh fj oU oU)&&V (uB 107907101) aQ aR oW oU))&&((V (uB 6557) 27917395584 fj oW oU&&d9 dB ev 12952078080 aL 32 32 7 rG)&&V (uB 0xd1dc12258ec8) bS bS pd oX))&&((d9 bE dm gc aO aA 2144 8 [(nA,8),(bC,7)]&&d9 bE dm gc aO bH 38143928482 8 sy)&&d9 bE dm gc aO aG 8530082 8 sA))&&(((((d9 bE dm gc aO 32 33 8 [(bC,7)]&&d9 bE dm gc aO 32 32 8 [(dB,8)])&&d9 bE dm gc aO 32 33 8 rG)&&((d9 bE dm gc aO aM 562702498 8 sB&&V (uB 0x265cea082163cb1d) ei bE a4 a4)&&V (uB 972296) kL dl a4 a4))&&((V (uB 15859027656) ml ks oT pb&&V (uB 37) nB nj a4 a4)&&V (uB 1069701) c4 iL oT a4))&&((V (uB 969672) 8652864 ks oT pb&&d9 654473664 536889472 117584192 kK 0 0 6 [])&&V (uB 0xa57b4762489d) 61218459648 654473664 oT oY)))&&(((((d9 162279 18592 143687 kK 0 0 5 []&&V (uB 0xb59c10a2881d) nC 162279 a4 a4)&&V (uB 0x5cd5d411440b9d) 14380416 iL a4 a4)&&((d9 14646720 1853568 12793152 fq 32 32 7 [(14380416,7)]&&V (uB 107729942) 990101184 14646720 a4 a4)&&V (uB 0x9573b8228b48) 53448281152 cS oT pa))&&((V (uB 0x4cb59c10a2881d) js dc a4 a4&&V (uB 1069707) cK aZ a4 a4)&&d9 jt nD 15137318656 aH aA aA 9 [(js,9),qf]))&&((d9 aV cL cM aD aB 137312 10 [(jt,10),(f7,9),qq]&&d9 14646775 1853600 12793175 aT 32 32 9 [(dc,9)])&&V (uB 51) mm 14646775 oT oT)))&&(((((V (uB 0x68ee0812258ec8) ge iL a4 a4&&d9 369190294 268451968 100738326 134217727 0 0 6 [])&&V (uB 29) 23622411670 369190294 oU oU)&&((d9 gf dm nE kM aG 9054368 9 sC&&V (uB 0x265cea082163cb1d) 54774414579 gf oT oU)&&V (uB 0x5cea082163cb1d) nF bE a4 a4))&&((V (uB 0xb9aba822c896) ii bE a4 a4&&d9 fk 17181460640 40814978326 aT aA aA 9 [(nF,9),(ii,9)])&&d9 ju nG nH jv aG 9578592 10 sD))&&((V (uB 51) gg ju a4 a4&&d9 nI bK 50583517023 0x1fffffffffffffffffffffffffffffffffffffffffffffff aA ef 11 [(gb,10),(kL,10)])&&V (uB 972296) dn bE a4 a4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ack:((((((((d9 mn ij 50583516992 nJ aA 2144 10 [(kL,10),qg]&&d9 16777215 3983520 12793695 oO 32 33 10 [qJ])&&V (uB 1) lT hJ oT oT)&&((V (uB 0x997351040b48) gz bS o7 oX&&V (uB 11128554952) 51539610624 ks o7 pb)&&V (uB 11129736904) ml ks o7 pb))&&((d9 cT 17985964160 37643879488 aE aG 9853026 9 sE&&V (uB 1769799306184) dE cT pc o7)&&d9 dE 806897792 113452288 aE aA 2210 9 [pU,(ia,7)]))&&((V (uB 10836838550) dE cT oY o7&&V (uB 0x5cd5d411644b9d) mo bV oY oW)&&d9 nK 538462336 40911380736 fq 32 32 8 [pZ]))&&(((((V (uB 122242504) gh ks oY pb&&V (uB 1387129982664) kN ez a4 a4)&&d9 dE 806897792 113452288 aE aA aA 8 [pZ,(kN,8)])&&((V (uB 109824785) fy dE a4 a4&&V (uB 0xb9a3a163cb9d) dF aR a4 a4)&&V (uB 0xb1aba822081d) dG aR a4 a4))&&((V (uB 1594628409238) dp aR a4 a4&&V (uB 12469847965) 23628088704 aR a4 a4)&&V (uB 11921179664) ia aR a4 a4))&&((V (uB 97420559) 374867328 aR a4 a4&&V (uB 1563653557149) fs bS a4 a4)&&V (uB 1525910997015) mb bS a4 a4)))&&(((((V (uB 0x956341040bc8) kO 191406 a4 a4&&V (uB 96653000) mq iL a4 a4)&&V (uB 1421233802952) 56720834560 191406 a4 a4)&&((d9 cY kT kU aC 32 32 10 rk&&d9 cY kT kU aC bH 41364629728 10 sF)&&d9 cY kT kU aC 0x20820820820820820820820820820820820 0x238e39249249249249249249248628618a2 10 sG))&&((d9 cY kT kU aC aB 141539 10 [(dw,7),pV,(kN,8)]&&V (uB 0xa17b4763cec8) ik ez a4 a4)&&d9 bW il im aJ aG 9324832 11 sH))&&((V (uB 1628719794973) dq cS oX pa&&oZ.all (fun a=>oX.contains a))&&V (uB 4) cF dc a4 a4)))&&(((((V (uB 10054812823) 834931776 aQ oT oY&&V (uB 0x957347428796) cZ aR a4 a4)&&d9 52626395185 17180131360 35446263825 134217727 0 0 6 [])&&((V (uB 2245542559944) kW 52626395185 oX o7&&V (uB 0x997351040b48) ja iL a4 a4)&&oX.all (fun a=>a==ki||oZ.contains a)))&&((d9 mr 807159936 130233664 aC mk 0x238e49248e1861 10 sI&&d9 mr 807159936 130233664 aC 32 32 10 rk)&&d9 bW il im aJ 32 32 11 [(mr,11)]))&&((V (uB 150472) cI aQ pe oY&&V (uB 1318139905949) nL aR a4 a4)&&V (uB 0x4ab9ac11440b48) cZ aQ oV oY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acl:((((((((V (uB 80420232) jq iL a4 a4&&V (uB 972296) gi ic oX po)&&V (uB 111182863) ej ks oX pb)&&((d9 dn 17985194112 40903058688 aO aB 153760 9 [(gi,9),pU,qh]&&V (uB 109824785) ii dn pa oX)&&d9 bW il im aJ aA ef 11 [qc,(ii,10)]))&&((d9 bW il im aJ 32 32 11 [(kz,11)]&&d9 bW il im aJ jd 2582979692832 11 sJ)&&d9 bW il im aJ aM 613304608 11 sK))&&((d9 bW il im aJ 32 32 11 [q2]&&V (uB 1563655671496) kY cS pd pa)&&V (uB 10834841288) jw ks pd pb))&&(((((d9 kZ 17585176704 10775242240 hW aB 153760 9 sL&&V (uB 1596390034205) la kZ oY pd)&&pn.all (fun a=>oY.contains a))&&((V (uB 15974371016) dr b4 pb oT&&pv.all (fun a=>pb.contains a))&&V (uB 0xb59c1042881d) lc nK oW oY))&&((pv.all (fun a=>oW.contains a)&&V (uB 0x2e66ea082163cb1d) gj bE a4 a4)&&V (uB 123749519) b7 bJ a4 a4))&&((V (uB 45) ms ks pb pb&&V (uB 5899) jh jh pF pG)&&V (uB 0xd1dc12258ec8) dB iL a4 a4)))&&(((((pF.all (fun a=>pc.contains a)&&V (uB 754973) fj jh pF pG)&&d9 bE dm gc aO aM 579746018 10 sM)&&((V (uB 0x5cd5d82165cec8) gj bE (B 3070) pF&&V (uB 5911) gk ks pb pb)&&V (uB 0xb9a3b042c89d) d0 aR a4 a4))&&((V (uB 12618944200) 36516134946 nl pb oY&&V (uB 0x58d1dc10244b48) nM iL a4 a4)&&V (uB 1802546333718) ld aR a4 a4))&&((pb.all (fun a=>a==kj||pn.contains a)&&d9 bX ek el aH 32 32 10 [(la,10)])&&pb.all (fun a=>a==kl||pv.contains a))))&&(((((d9 bX ek el aH aM 646322274 10 sN&&pb.all (fun a=>a==km||(B 3070).contains a))&&d9 bX ek el aH 32 31 10 [(gj,11)])&&((d9 bX ek el aH mk 0x248e59269a1862 10 sO&&a4.all (fun a=>a==63||pb.contains a))&&d9 bX ek el aH aB 145633 10 [(jg,9),qb,(cI,7)]))&&((d9 bX ek el aH 32 32 10 rd&&d9 bX ek el aH aB 145633 10 [(cS,9),(jm,7),pV])&&d9 ei 17180657824 37593547859 aO 32 37 9 [(hQ,4)]))&&((d9 hZ 17985964192 37643879507 aC 32 32 10 [(ei,10)]&&d9 em mt mu aD 32 32 11 [(hZ,11)])&&pb.all (fun a=>a==ki||ph.contains a))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acm:((((((((d9 em mt mu aD 32 32 11 rH&&d9 em mt mu aD 32 33 11 rE)&&V (uB 0xb1a410620848) ea aQ oX oY)&&((V (uB 12458148119) eb ks oX pb&&d9 cN 17179887776 40802395414 en aB 153954 9 [(ea,7),qi,qh])&&V (uB 10043294863) le cN pc oX))&&((d9 kz 17986504704 39825118528 aT 32 32 10 [(le,10)]&&V (uB 1) eh kz pb pc)&&V (uB 1598002745032) d0 aQ pa oY))&&((V (uB 5775) bY ks pb pb&&d9 eo gl 45130915866 aO aA 2340 8 rl)&&V (uB 124797585) eo eo pa pb))&&(((((V (uB 12215994519) fl ks pa pb&&d9 cO mv 45130917402 aC aG 10098787 10 sP)&&V (uB 1287015924881) bZ cO pb pa)&&((V (uB 93241480) bN bJ oX po&&V (uB 10055861391) cW bJ a4 a4)&&V (uB 93241480) bN bJ a4 a4))&&((V (uB 11934909583) ep bJ a4 a4&&V (uB 1525910881296) eq aR a4 a4)&&V (uB 0x95a3b0224816) df aR a4 a4))&&((d9 ec jx jy aH aG 9320672 9 sQ&&V (uB 8325) 66537902080 ec a4 a4)&&V (uB 1318139889558) 869007411 191406 a4 a4)))&&(((((V (uB 0x4cbddc10a28797) 55629840384 191406 a4 a4&&d9 mw 18122276896 46233813019 aC aG 9054240 9 sR)&&V (uB 44) lf mw a4 a4)&&((V (uB 0x95734163cb9d) mx aR a4 a4&&V (uB 8325) bO bS a4 a4)&&V (uB 0x95aba822481d) jz aR a4 a4))&&((V (uB 4879) jH bS a4 a4&&V (uB 15) gm bS a4 a4)&&V (uB 0xb1a3b0224816) ip aR a4 a4))&&((d9 cP lg lh en 0 0 7 []&&V (uB 0x4cd5d011644b48) jL iL a4 a4)&&d9 bT jb kp aL 32 32 6 [pQ])))&&(((((V (uB 65) iq bT a4 a4&&V (uB 10056909457) 688033833 lH a4 a4)&&V (uB 37) mj lH a4 a4)&&((d9 bP gl nN aO aA 2210 7 sS&&d9 gn li lj aD aA aA 11 [(eh,11),q3])&&d9 gn li lj aD 32 32 11 rI))&&((d9 gn li lj aD 32 33 11 [q4]&&d9 gn li lj aD 0x820820820820820820820820820820820820820820820820 0x8e49248e49259659659659659659659659658618628a28a2 11 sT)&&V (uB 1) er gn a4 a4))&&((d9 bZ lk ll aC aG 8796384 9 sU&&V (uB 124339330) cO bZ a4 a4)&&V (uB 124798920) bV ic oY po)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acn:((((((((d9 gp 673480736 25301001 b6 0 0 7 []&&V (uB 0xa16347404ec8) 460064448 gp pd pb)&&d9 ir 405569664 54605376 aE 32 32 8 [(460064448,8)])&&((V (uB 0x50b5dc10620796) my ir oY pd&&V (uB 124453892) ea aR a4 a4)&&d9 cA lm mz aC aG 9574497 10 sV))&&((V (uB 11947608008) dq ic oU po&&V (uB 0xb19c1082089d) ea aQ oU oY)&&V (uB 1527534076945) eq aQ oU oY))&&((d9 ds mA 100869398 aO aB hE 9 [qr,(ea,7),(eq,7)]&&d9 cA lm mz aC 32 32 10 rJ)&&pC.all (fun a=>oU.contains a)))&&(((((V (uB 0x255ecddc10828ec8) es cN oW oX&&V (uB 5647) gq ks pb pb)&&d9 aK bK bQ aJ 32 32 11 rK)&&((pb.all (fun a=>a==kk||pC.contains a)&&d9 aK bK bQ aJ 32 33 11 rL)&&d9 aK bK bQ aJ ie 0x9649e79e28a2 11 sW))&&((V (uB 0) bJ bJ pc po&&V (uB 972296) dt bJ a4 a4)&&d9 cB ij jP aC aG 8788192 10 sX))&&((V (uB 972296) cB cB oX pc&&V (uB 0x4ab9dc10228b48) dg cS pm pa)&&d9 973319808 939559040 33760768 b6 aA 2211 8 [pY,qp])))&&(((((V (uB 10055861391) lQ 973319808 pm pr&&V (uB 10054812817) 62174527488 973319808 pm pr)&&V (uB 4879) mB gC pm oU)&&((d9 kH 805308544 33760256 bA 0 0 5 []&&V (uB 1284037955272) nO kH pm pE)&&d9 ln 18119393312 44040192025 aL 32 33 7 [(nO,6)]))&&((d9 cW 18121752608 44052774937 aE bH 37121038433 10 sY&&V (uB 10055877647) bJ cW pr pm)&&V (uB 972296) gx gC oY oU))&&((pr.all (fun a=>oY.contains a)&&V (uB 724616) fj jh pr pG)&&d9 mC 939575424 100869888 hW aM 629545125 10 sZ)))&&(((((V (uB 972296) mC mC pK pr&&V (uB 1597998550728) nP gx pl po)&&V (uB 1596140670664) jl gx pl po)&&((d9 939753528 939556896 196632 bA 0 0 5 []&&V (uB 15) 954204216 939753528 pl pl)&&d9 it 18121490464 42962255896 b6 aB 141539 8 s3))&&((V (uB 121653143) mD it pA pl&&V (uB 1526072708808) gi bV oV oW)&&d9 iu gl 42949869592 b6 0 0 7 []))&&((V (uB 1) mD iu oV oV&&V (uB 11947542550) cC ks oV pb)&&V (uB 92342294) iv ks oV pb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aco:((((((((V (uB 136381718) jw ks oV pb&&V (uB 744714) da gx oV po)&&V (uB 5898) gx gx oV po)&&((V (uB 13813959496) 61069069824 jc oV oW&&V (uB 111509832) 61069295616 jc oV oW)&&V (uB 0x68ee0811e58ec8) 939757056 jc oV oW))&&((d9 cB ij jP aC 32 31 10 [(bJ,11)]&&d9 cB ij jP aC 32 31 10 [(mC,11)])&&d9 cB ij jP aC 32 33 10 [(mD,9)]))&&((d9 cB ij jP aC nQ 0x9249259669a68a28a2 10 s4&&d9 aK bK bQ aJ 32 32 11 re)&&V (uB 0x255cd608b225cec8) cU aQ pa oY))&&(((((d9 le 17181198336 39741232448 en 32 33 8 [(cU,7)]&&V (uB 10043311119) cN le pa pa)&&V (uB 136398231) gh ks pa pb)&&((V (uB 11947559063) eb ks pa pb&&d9 gf dm nE kM aB 153957 9 [qR,qi,qT])&&d9 aK bK bQ aJ aM 562702496 11 s5))&&((V (uB 0x5cd1dc11644ec8) bE dn pn oX&&d9 cB ij jP aC 32 32 10 [(bE,10)])&&V (uB 0) cB cB oY pn))&&((V (uB 972296) dG aQ oU oY&&V (uB 1563645053085) dD aQ oW oY)&&V (uB 1596253603229) d0 aQ pd oY)))&&(((((V (uB 1836641930056) bO bS o7 oX&&V (uB 972296) dq bV o7 oW)&&d9 aK bK bQ aJ aG 9062692 11 s7)&&((d9 aK bK bQ aJ aG 9578724 11 [(dD,7),qe,qs,qw]&&d9 aK bK bQ aJ aB 149796 11 [(bS,7),(d0,7),pV])&&d9 aK bK bQ aJ aB 137444 11 [pP,(dq,8),(cO,10)]))&&((d9 aK bK bQ aJ jd 2582911789219 11 s6&&V (uB 38) gr em a4 a4)&&V (uB 37) gt gn a4 a4))&&((V (uB 967810) mE bX a4 a4&&V (uB 38) nR fg a4 a4)&&V (uB 0x58d5dc11440b9d) lL bS a4 a4)))&&(((((V (uB 1594896861334) lp bE a4 a4&&V (uB 1594529926045) mF aR a4 a4)&&V (uB 1527534242760) 45801802368 lH a4 a4)&&((V (uB 0x4cd1dc10244b48) mG iL a4 a4&&V (uB 51) 62292471482 fk a4 a4)&&V (uB 12187517448) dD aR a4 a4))&&((V (uB 15705588887) ld aQ oY oY&&d9 50164067200 iP 49492927232 aO 32 32 8 rM)&&V (uB 12752864712) 14380470 50164067200 oY oV))&&((V (uB 15915663560) ks ks oY pb&&d9 647653798 538462368 109191430 hW aA 2336 8 [pZ,(ks,4)])&&d9 iw 806897824 113452310 aC aG 8788192 10 s8)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acp:((((((((d9 gu 807159968 130233687 aJ 32 32 11 rm&&V (uB 1802680766152) ix dx oY pc)&&V (uB 0xd20821258ec8) jQ dx oY pc)&&((d9 988524218 942180512 46343706 aH aA aA 10 [(ix,10),(jQ,10)]&&d9 cH hU hV aD 32 32 11 [(988524218,11)])&&d9 ed mH mI de aA 2146 11 [(bV,9),(ix,10)]))&&((d9 ga 17985177728 36540982272 aL 32 33 7 [(kH,6)]&&V (uB 122407697) mJ ga px pE)&&V (uB 0xb1a411244b9d) 41449687424 ga px pE))&&((V (uB 110004381) aR aQ oY oY&&px.all (fun a=>oY.contains a))&&V (uB 0x5ed5dc10a44ec8) nS hJ pa oT))&&(((((V (uB 0x58cdd411658ec8) gZ iL a4 a4&&d9 aX bI iy aD aM 613566691 11 s9)&&oY.all (fun a=>a==kh||px.contains a))&&((d9 aX bI iy aD 32 33 11 ra&&d9 gv 18123114624 49505576704 de bH 37103478944 11 ta)&&V (uB 0xb9aba1644b9d) cS bV oY oW))&&((V (uB 1628734309832) 15445690 50164067200 oY oV&&V (uB 1560014915613) f7 cF oY oU)&&d9 nT 17586454656 16227764032 aC 32 32 10 [(f7,10)]))&&((V (uB 93249672) da gC oY oU&&d9 jR 17985191968 39812534293 en 32 32 9 rj)&&d9 gb mf 48402468893 aT 32 32 10 [(jR,10)])))&&(((((V (uB 93241608) dl gb oY oU&&V (uB 1287169347272) 579338240 ks oY pb)&&V (uB 17456843720) 8915106 gx oY po)&&((d9 mK 805324928 117650752 ig 32 32 9 rN&&V (uB 972296) mL mK oY oU)&&d9 nU fv 50591839055 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 rv))&&((V (uB 0xd1dc12258ec8) cH cH pb oT&&d9 fk 17181460640 40814978326 aT 32 32 10 [qV])&&V (uB 869506) fk fk pb oX))&&((V (uB 1594911376785) 55834787892 jh pE pG&&V (uB 0xb9ac1022c897) mM jh (B 2039) pG)&&V (uB 0x255ecddc10240b9d) bF aQ o7 oY)))&&(((((d9 nV 17181442048 6446645248 511 0 0 4 []&&V (uB 1069701) 9699365 nV o7 pd)&&V (uB 99442049) 55834574900 nl o7 oY)&&((V (uB 1629257482385) 213044 nl o7 oY&&V (uB 78372225) 52613349425 nl o7 oY)&&o7.all (fun a=>a==ke||pE.contains a)))&&((d9 cP lg lh en 32 33 9 [(55834787892,8)]&&o7.all (fun a=>a==kf||(B 2039).contains a))&&d9 cP lg lh en 32 33 9 [(mM,8)]))&&((d9 cP lg lh en aM 613566754 9 tb&&V (uB 0x296aee0821e58ec8) cP cP pb o7)&&d9 ju nG nH jv aA 2144 11 [(fk,11),(cP,10)])))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acq:((((((((V (uB 51) gg ju pb pb&&V (uB 10031546511) iz jh pN pG)&&pJ.all (fun a=>pN.contains a))&&((V (uB 971401) jz aQ oT oY&&pJ.all (fun a=>oT.contains a))&&V (uB 121818056) fi ks (B 3775) pb))&&((pJ.all (fun a=>(B 3775).contains a)&&V (uB 122259585) nW hJ oU oT)&&pJ.all (fun a=>oU.contains a)))&&((V (uB 15) ep bN oU oU&&pG.all (fun a=>a==ki||pJ.contains a))&&d9 lf 18122801184 48414851101 aC aM 596535522 10 tc))&&(((((d9 lf 18122801184 48414851101 aC 32 32 10 [(ep,10)]&&V (uB 78323845) mw lf ph pG)&&V (uB 0x275acddc11440ec8) es cP oX o7)&&((d9 cO mv 45130917402 aC 32 32 10 rL&&V (uB 967810) lq cO pb oX)&&d9 iA nX nY aJ 32 32 11 [(mw,11)]))&&((d9 iA nX nY aJ 32 32 11 [(lq,11)]&&V (uB 38) gr em pb a4)&&V (uB 0xb99ba1440b9d) dp aQ pd oY))&&((pp.all (fun a=>pd.contains a)&&V (uB 1594359990422) dF aQ pd oY)&&V (uB 92652616) dG aQ oX oY)))&&(((((pp.all (fun a=>oX.contains a)&&V (uB 97305878) dp bC pl pf)&&V (uB 1836771854365) cI aR pl oW)&&((pl.all (fun a=>pd.contains a)&&d9 kO 17449893888 6547382272 aL aA aA 7 [qt,(dF,7)])&&V (uB 12458050967) jS nl pd oY))&&((V (uB 12458050961) 55834787840 nl pd oY&&V (uB 97437079) 53700198400 nl pd oY)&&pd.all (fun a=>a==ke||pp.contains a)))&&((d9 mN nZ n1 aO aB 141474 9 [qt,(dF,7),(dG,7)]&&pd.all (fun a=>a==kg||pl.contains a))&&d9 mN nZ n1 aO aM 562968802 9 td)))&&(((((d9 mN nZ n1 aO bH 37120788770 9 te&&V (uB 0x957358214896) fd mN oU pd)&&V (uB 0x255ed5dc10244ec8) gp 973319808 pv pr)&&((d9 bB kn lI aI 32 32 9 [(gp,9)]&&V (uB 10848584726) fd ma pb oX)&&V (uB 0xd1dc12258ec8) dC dC pb oT))&&((V (uB 44) lr ks pb pb&&V (uB 0x957347444ec8) fw hJ pb oT)&&V (uB 37) hQ ks pb pb))&&((d9 ec jx jy aH 32 32 10 rc&&d9 ec jx jy aH 32 32 10 rO)&&d9 ec jx jy aH no 0x239249a39a68618e3 10 tf)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acr:((((((((V (uB 37) 1056694334 ec pb pb&&d9 n2 673712288 45139100170 hW 32 32 8 [(dr,8)])&&V (uB 0x4cb59bb1440ec8) fa 14646775 pb oT)&&((V (uB 0xd1dc10244b48) oa iL a4 a4&&V (uB 1628868709192) lO aQ pb oY)&&V (uB 15947122760) ky 14646775 pb oT))&&((V (uB 0xb9a02143cb48) ob 14646720 a4 a4&&V (uB 15974371016) dr b4 o7 pe)&&V (uB 0xbddc10240b9d) 11182122 aQ o7 oY))&&((V (uB 86116552) iB ks o7 pb&&d9 mQ 673745056 42082826 hW aB 153760 9 tg)&&V (uB 967810) mQ mQ oW o7))&&(((((d9 784001966 674810016 109191950 cR 32 32 10 [(mQ,10)]&&d9 ed mH mI de 32 32 11 [(784001966,11)])&&V (uB 1802311667400) kZ mC pw pr)&&((V (uB 12457248840) jT gC pf oU&&V (uB 843025) 91520 nl pf oY)&&d9 mR 786560 4195392 511 0 0 3 []))&&((d9 lt 1851520 4273472 aL aB 145570 7 th&&V (uB 743816) mS lt pg pf)&&V (uB 65) iq bT oW oW))&&((pg.all (fun a=>oW.contains a)&&V (uB 82528456) jU ks oW pb)&&d9 cD lu lv aH aG 10102946 10 ti)))&&(((((V (uB 0xb9a3a1644ec8) fz aW pH pA&&d9 ds mA 100869398 aO 32 36 8 [(jw,4)])&&V (uB 1802311667400) lw ds oW oV)&&((V (uB 11008084168) bY ks o7 pb&&d9 my 939559072 33760794 aE 32 36 8 [pO])&&V (uB 0x52b9d410428816) ir my oW o7))&&((d9 gf dm nE kM aA 2401 9 [(ic,8),pS]&&V (uB 0xd1dc12258ec8) 33806219200 gf oW oV)&&V (uB 10590800840) 25776095232 ks oW pb))&&((V (uB 82529992) 167772800 ks oW pb&&V (uB 1561774525384) mT gx oW po)&&V (uB 94848200) jl gx oW po)))&&(((((V (uB 65) 426086400 jc oW oW&&d9 39738300736 1329152 39736971584 kK 0 0 6 [])&&V (uB 1317589141526) oc 39738300736 oW oU)&&((oW.all (fun a=>a==4032||pw.contains a)&&d9 aV cL cM aD 32 32 11 [(kZ,11)])&&oW.all (fun a=>a==ke||pg.contains a)))&&((d9 aV cL cM aD 32 32 11 rP&&oW.all (fun a=>a==kf||pH.contains a))&&d9 aV cL cM aD 32 34 11 [(fz,9)]))&&((d9 aV cL cM aD od 0x9259a69e78628a28a38e3 11 tj&&V (uB 6038) mJ gZ oW oW)&&d9 lx 673480704 44048715776 aL 0 0 6 [])))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acs:((((((((V (uB 15592606664) oe lH a4 a4&&d9 og jb 48410791936 aE aB 145504 8 [ql,(lx,7),(oe,5)])&&V (uB 37) 50176122880 og oW oW)&&((V (uB 82757832) iB ks oW pb&&d9 ly cQ 48410792768 aC aA 2400 9 [(og,9),(iB,4)])&&d9 aX bI iy aD bH 39217412322 11 tk))&&((d9 fm oh oi aD 32 32 11 [(mE,11)]&&V (uB 2010317473943) 63265546240 my oW o7)&&V (uB 6532) cG cF oW oU))&&((V (uB 1424454862280) gk ks o7 pb&&d9 bP gl nN aO aA 2340 8 rl)&&V (uB 7554) bP bP oW o7))&&(((((V (uB 37) 783998976 bT oW oW&&V (uB 124339330) dC my oW o7)&&V (uB 0xb60811044ec8) 671252520 gx oW po)&&((d9 922975735 mA 117650775 kM 32 32 10 rJ&&d9 1057226751 lm 117651295 nJ 32 32 11 [(922975735,11)])&&V (uB 1802311667400) 29451204315 1057226751 pa oU))&&((V (uB 37) 58888249398 jR oU oU&&V (uB 0x5cd1dc1143cb48) gi cS oU pa)&&d9 jV mU 40903058710 aT aA 2144 10 tm))&&((V (uB 0xb1a082258ec8) jW jV pa oU&&d9 ju nG nH jv 32 32 11 [(jW,11)])&&V (uB 51) gg ju pa pa)))&&(((((V (uB 0x5ad1d082258ec8) mV jV pa oU&&d9 fm oh oi aD 32 32 11 [(mV,11)])&&V (uB 12726470806) lp dn pa oX)&&((V (uB 1594359990422) jX ic pa po&&V (uB 51) mo cS pa pa)&&d9 oj 17183590528 49404913408 aC aG 10098784 10 tn))&&((d9 ok 17183590560 49404913438 aJ 32 32 11 [(oj,11)]&&d9 ko iP 117584704 fq 32 32 8 rM)&&V (uB 0xb9a3a1644ec8) lc ko pa oY))&&((V (uB 1070597) j7 ks pa pb&&d9 mW dm 16223647583 0x3ffffffffffffffffffffffffffff 32 32 10 [(gf,10)])&&V (uB 0xd1dc12258ec8) mW mW pa oU)))&&(((((V (uB 124339330) bZ cO pa pa&&d9 aX bI iy aD 32 31 10 rg)&&V (uB 1069701) fi ks pa pb)&&((V (uB 0x2c6aea082165cec8) ol iL a4 a4&&V (uB 0x5cd608b225cec8) dF aQ pa oY)&&V (uB 93242511) on bJ a4 a4))&&((d9 47983020844 671139872 47311880972 fq 32 32 7 [(fx,7)]&&V (uB 15) 47994374956 47983020844 pa pa)&&V (uB 94996362) 38177343715 47983020844 pa pa))&&((V (uB 8331) cJ aZ oZ oZ&&d9 oo 17585979392 14046793757 aC 32 32 10 [(cJ,10)])&&d9 oq 17585979392 14046795613 nJ 32 32 11 [(oo,11)])))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma act:((((((((V (uB 1) bB aZ oZ oZ&&d9 766958445 674547744 92410701 aH 32 32 10 rc)&&d9 os 942983200 96671581 aD 32 32 11 [(766958445,11)])&&((d9 aX bI iy aD 32 32 11 rg&&V (uB 93241480) fh ic oZ po)&&V (uB 972296) gi ic oZ po))&&((V (uB 0x99dc10240ec8) ot 52626395185 oX o7&&V (uB 1525655161032) j8 cS pd pa)&&d9 c0 270286976 121713984 aO 32 32 9 [(j8,9)]))&&((V (uB 29) gw c0 pd pd&&d9 jW 17181722752 41888724288 aT 32 32 10 [(gw,10)])&&V (uB 0xb9a3b8228848) jV jW oX pd))&&(((((d9 lz mU 41993581911 oP ie 0x9249248a18a2 11 tp&&d9 lz mU 41993581911 oP 32 32 11 [(jV,11)])&&V (uB 971394) bP eo oX pb)&&((V (uB 1527802528840) j9 iL a4 a4&&d9 kc 405569664 54605403 aT aA 2208 9 [(ir,9),(j9,7)])&&V (uB 1802680650568) iC kc oX pd))&&((V (uB 0x4eb19c10240ec8) ou 52626395185 oX o7&&V (uB 1317606016401) hD iL a4 a4)&&V (uB 0x4ecddc10240ec8) mX 52626395185 oX o7))&&((d9 kd mv 46221440603 jv ie 0x9249248628a1 11 tq&&V (uB 8325) mY oo oZ oZ)&&d9 lA 270024832 104932630 ig 0 0 8 [])))&&(((((V (uB 11920345160) mL lA oZ pn&&d9 520222687 402702464 117520223 oQ 32 32 9 [(mL,9)])&&V (uB 0xa57b4822489d) ov 654473664 oT oY)&&((V (uB 1388472977480) 56908533813 52626395185 pa o7&&d9 59056029175 17179887776 41876141399 oQ aB hE 9 tr)&&V (uB 859409) ow 59056029175 oX pa))&&((d9 494260253 406110208 88150045 aE 0 0 8 []&&V (uB 1) 494262080 494260253 oZ oZ)&&d9 494262109 406110208 88151901 aT 32 32 9 [(494262080,9)]))&&((V (uB 0x9d9bb8240ec8) ox 52626395185 oX o7&&V (uB 0x50b9aba8224796) 15179328 654473664 oT oY)&&V (uB 109430856) c0 ds oV oU)))&&(((((V (uB 12356587208) iE bT oY oV&&V (uB 1286900911816) 306708480 ks oY pb)&&d9 mZ 406372480 104933120 aI aB 153696 9 ts)&&((V (uB 755016) mZ mZ oV oY&&d9 cD lu lv aH aA aA 10 [(c0,10),(mZ,10)])&&V (uB 0x4ad40891e58ec8) dg bV oV oW))&&((V (uB 0x285ed1dc10244ec8) dC my oV o7&&V (uB 0x52b9aba1644ec8) 62174760960 my oV o7)&&V (uB 15) it iu oV oV))&&((V (uB 0x58d1dc11e58ec8) 973316154 lx oV oW&&d9 iu gl 42949869592 b6 0 0 6 [])&&V (uB 11919084360) oy lx oV oW)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acu:((((((((V (uB 11922344776) 63250341888 lx oV oW&&d9 eo gl 45130915866 aO aG 8788065 8 tu)&&V (uB 37) bP eo oV oV)&&((d9 bZ lk ll aC aM 562698338 10 tv&&V (uB 124339330) cO bZ oV oV)&&d9 503441310 402702464 100738846 en 32 36 8 [(jU,4)]))&&((V (uB 107318984) 29444126400 503441310 oV oW&&V (uB 8325) fw lx oW oW)&&d9 kc 405569664 54605403 aT aA 2208 9 [(ir,9),(fw,7)]))&&((V (uB 1802680650568) iC kc oV oW&&V (uB 13814304456) 64340627195 kc oV oW)&&d9 kd mv 46221440603 jv aM 562440352 11 tw))&&(((((V (uB 37) lq bZ oV oV&&V (uB 1069700) jr ks oV pb)&&d9 oz 17985962016 37643878419 aO aA 2336 8 [(dg,8),(jr,4)])&&((V (uB 10592733384) bY ks oW pb&&V (uB 82758600) 10488320 ks oW pb)&&d9 67612180542 18119393312 49492787230 ig 32 32 7 [(oy,7)]))&&((V (uB 0x28770428b225cec8) 426088025 67612180542 oW oV&&d9 je 941918240 29562457 aC aG 8804704 9 tx)&&V (uB 0xd1dc12258ec8) 1005563963 je oV oW))&&((V (uB 0xd5d052258ec8) 64356331520 je oV oW&&V (uB 80420113) 990097467 67612180542 oV oV)&&V (uB 4908) 64340623419 67612180542 oV oV)))&&(((((V (uB 80420226) 64340865024 67612180542 oV oV&&d9 oA gl 46221439003 kM aM 562436128 9 ty)&&d9 iA nX nY aJ bH 35995920416 11 tz)&&((V (uB 0x9973a821059d) 54760836339 nA pd oY&&d9 59055803895 17179871392 41875932503 0xfffffffffff 32 32 8 [(54760836339,8)])&&V (uB 17540957256) 357913941 59055803895 oV pd))&&((d9 ix 942147744 46138906 aI 32 32 9 rQ&&V (uB 0xa17bb8244ec8) jQ ix oV o7)&&V (uB 0x58d40891e58ec8) lZ bV oV oW))&&((V (uB 0xb1a811058ec8) jR 503441310 oV oW&&d9 eh nq nr aT aM 562706595 10 tA)&&V (uB 37) 58902405174 eh oV oV)))&&(((((V (uB 0x265cd5d411644b9d) jj bV oY oW&&d9 nd 17181706368 41888515392 fq 32 32 8 [(jj,8)])&&V (uB 0xb9a3b8228848) mg nd oV oY)&&((V (uB 0x99a3b2058ec8) lV cF oV oU&&d9 hZ 17985964192 37643879507 aC 32 32 10 rz)&&V (uB 38) l4 hZ oV oV))&&((V (uB 1921) kF iu oV oV&&V (uB 0x50bda3b8244ec8) lR my oV o7)&&V (uB 5647) jm bS pe oX))&&((V (uB 12356587208) iE bT pe oW&&V (uB 1594529959624) jX bV pe oW)&&V (uB 15) gm bS pe oX)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acv:((((((((d9 jt nD 15137318656 aH aG 9316515 10 tB&&d9 oB nD 15137318686 oO 32 32 11 [(jt,11)])&&d9 oC lK 46229619264 aE 32 32 9 ru)&&((d9 aX bI iy aD aA 2146 11 tC&&V (uB 10055861391) cW bJ pe po)&&d9 bZ lk ll aC 32 32 10 [(cW,10)]))&&((V (uB 11934909583) ep bJ pe po&&d9 gn li lj aD aA 2144 11 [q3,(ep,10)])&&d9 mK 805324928 117650752 ig 32 32 8 [(dq,8)]))&&((V (uB 109430856) lA mK pe o7&&V (uB 1563640891287) nf bS pe oX)&&V (uB 0xb9a3a1644ec8) kY bV pe oW))&&(((((V (uB 0x99735165cec8) jj ic pd po&&d9 nd 17181706368 41888515392 fq 32 32 9 rA)&&V (uB 0x4ab9dc11440b48) mh nd pe pd)&&((V (uB 10056909065) 838864050 jc o7 oW&&d9 iC 939559072 50542171 aT aB 145765 9 tD)&&V (uB 1802311667400) kc iC pe o7))&&((V (uB 11947509655) kv bS pe oX&&d9 ng 673974432 58720843 aI 32 32 9 rQ)&&V (uB 15974371016) ng ng pe o7))&&((d9 oD 673974432 46229619275 aC 32 32 10 [(ng,10)]&&V (uB 1594911443094) 920346678 mN oU pd)&&d9 iw 806897824 113452310 aC aA aA 10 [q5,(920346678,10)])))&&(((((d9 ed mH mI de 32 32 11 rm&&V (uB 10293659848) ej ks oU pb)&&V (uB 1321260650184) 340787200 ks oU pb)&&((V (uB 1321260551880) cC ks oU pb&&d9 cD lu lv aH aB 153957 9 tE)&&pk.all (fun a=>oU.contains a)))&&((d9 c0 270286976 121713984 aO 32 36 8 [qh]&&V (uB 29) gw c0 oU oU)&&V (uB 0x255cee08b225cec8) kJ gZ oX oW))&&((d9 31625170973 ev 14042599453 en 32 32 8 [(kJ,8)]&&V (uB 1) oE 31625170973 oX oX)&&pk.all (fun a=>oX.contains a))))&&(((((V (uB 12458148118) cC ks oX pb&&d9 lC 786560 4273216 fo 32 32 4 [(mR,4)])&&V (uB 5640) nh lC pk pf)&&((py.all (fun a=>pe.contains a)&&V (uB 12457248840) j8 bV pe oW)&&V (uB 1594529959624) jX bV py oW))&&((V (uB 1525804174280) jT gx oU po&&py.all (fun a=>oU.contains a))&&V (uB 10322365384) j7 ks oU pb))&&((V (uB 10309864392) ni 191406 a4 a4&&d9 oF 17450156160 7637906752 aT aB 141664 9 [(gw,9),pS,(ni,7)])&&V (uB 10322364616) eb ks oU pb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acw:((((((((V (uB 12356587208) iE bT a4 a4&&V (uB 8331) 22554170688 39738300736 oU oU)&&oU.all (fun a=>a==4032||pF.contains a))&&((d9 aV cL cM aD 32 32 11 [(bE,11)]&&oU.all (fun a=>a==ke||pk.contains a))&&d9 aV cL cM aD ie 0x9a79e78a28a1 11 tF))&&((oU.all (fun a=>a==kf||py.contains a)&&d9 aV cL cM aD aM 664418532 11 tG)&&d9 aV cL cM aD od 0x9249279e79e18a28a28a2 11 tH))&&((V (uB 841622) mq gZ oU oW&&d9 oG ex 49501315840 aH aA 2208 10 [pR,(mq,8)])&&d9 aX bI iy aD 32 32 11 [(oG,11)]))&&(((((d9 eh nq nr aT aA aA 10 [(fd,10),(jR,10)]&&d9 oH 17987026976 42006163479 jv 32 32 11 rI)&&V (uB 0xb9a3b8228b48) 56720624896 cS oU pa)&&((V (uB 1) 1039654720 ec oU oU&&V (uB 111756418) cN cP oU o7)&&V (uB 15917662408) gq ks oU pb))&&((V (uB 0xd5d0b2258ec8) oI iL a4 a4&&V (uB 10) 40359055360 39738300736 oU oU)&&d9 ly cQ 48410792768 aC aB hE 9 tI))&&((V (uB 4737) 50176122926 ly oU oU&&d9 14159232 1575040 12584192 65535 0 0 5 [])&&V (uB 12201396246) 771940352 14159232 oU oU)))&&(((((V (uB 15) 477102080 gC oU oU&&V (uB 124356808) 149760 ks oU pb)&&V (uB 15917760712) lr ks oU pb)&&((V (uB 972297) jS nl oU oY&&V (uB 1) 39738298405 39738300736 oU oU)&&V (uB 854045) fj jh pp pG))&&((V (uB 0x4ab99ba1440b9d) cZ aQ pd oY&&V (uB 10565618589) lU aQ pp oY)&&d9 c0 270286976 121713984 aO aM 646854882 10 tJ))&&((V (uB 1594630506568) ds c0 pL pp&&V (uB 37) fn gb oU oU)&&V (uB 972296) dt bJ oX po)))&&(((((V (uB 1) ge dB oX oX&&d9 lD ev 12952078108 ig 32 32 8 [(ge,8)])&&V (uB 8325) bO bS oX oX)&&((V (uB 1321528987336) iv ks oU pb&&V (uB 8331) bG bS oX oX)&&V (uB 0xb5d410620848) dD aQ oX oY))&&((d9 cA lm mz aC aB 145633 10 [qr,(dD,7),pP]&&pg.all (fun a=>oX.contains a))&&d9 dd 671140000 100803342 aE aG kq 9 tK))&&((d9 fa 671140000 49492927246 aT 32 32 10 [(dd,10)]&&V (uB 93241480) bN bJ oZ po)&&V (uB 5775) bY ks pC pb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acx:((((((((pC.all (fun a=>pb.contains a)&&V (uB 971394) eo bP oZ pC)&&V (uB 0x5cee08b225cec8) iL gZ oX oW)&&((V (uB 2005542355144) 771940398 gZ oX oW&&d9 fn mf 49492992030 aT aM 579475552 10 tL)&&V (uB 0) fn fn oX oZ))&&((V (uB 99533071) bY ks oX pb&&V (uB 972296) gC gx oX po)&&V (uB 12470731031) fl ks oX pb))&&((d9 ds mA 100869398 aO 32 32 9 rN&&d9 jf 671123456 16912960 bA 0 0 5 [])&&V (uB 1596119568072) ft jf oX oW))&&(((((V (uB 99434774) iv ks oX pb&&V (uB 99434767) gq ks oX pb)&&V (uB 12740232207) iB ks oX pb)&&((d9 aK bK bQ aJ 32 33 12 [(ds,11)]&&d9 aK bK bQ aJ nQ 0xa25a28a289639228a1 12 tM)&&d9 aK bK bQ aJ od 0xa27a24964965a228a1861 12 tN))&&((d9 aK bK bQ aJ 0x20820820820820820820820820 0x28a28968a26965a238a28a1861 12 tO&&V (uB 1285661164687) 61218463296 cN pc oX)&&V (uB 97534103) gh ks pc pb))&&((d9 jW 17181722752 41888724288 aT aG 9857248 10 tP&&V (uB 51) mV jW pc pc)&&V (uB 775190) jQ dx pc pc)))&&(((((V (uB 1802311667400) lE cA pc oY&&V (uB 93241480) fh ic oX po)&&V (uB 0x957ba023cec8) c4 gZ oX oW)&&((d9 gb mf 48402468893 aT aM 579475552 10 tQ&&V (uB 93241608) dl gb pc oX)&&V (uB 0x50bda3b8244ec8) 1005567680 988524218 pc oY))&&((d9 oJ 674007168 46229762624 aC 32 32 10 ry&&d9 fm oh oi aD oN 0x9218618628628a2 12 tR)&&V (uB 5640) c0 c0 pM pp))&&((V (uB 6557) lw c0 pp pp&&V (uB 1284034807062) aU bC pB pf)&&V (uB 0xbdac11440b48) 613564416 lN pB pf)))&&(((((V (uB 80545814) mB gC pl oU&&V (uB 0x957411440b48) 289738752 nl pl oY)&&V (uB 1596140572360) 26172555264 gx pl po)&&((V (uB 0x99a3b8244b48) jH bS pl oX&&d9 lF 17584914432 9684717568 b6 aG 8796387 8 tS)&&V (uB 8325) gp lF pB pl))&&((V (uB 15680766280) kx bS pB oX&&pB.all (fun a=>o7.contains a))&&d9 bB kn lI aI aM 596515170 10 tT))&&((V (uB 8325) cJ bB pl pB&&d9 cD lu lv aH 32 32 10 [(c0,10)])&&V (uB 0x997350428b48) ku bS o7 oX)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acy:((((((((V (uB 0x4abd9bb8240b9d) bU aQ o7 oY&&V (uB 1594779405128) nf bS o7 oX)&&d9 dc 1853600 8532295 aE aG kq 9 tU)&&((V (uB 0xb59c10a2881d) f7 dc pd o7&&d9 lE 17585438848 11865765440 aC aA 2081 10 [(kY,9),(f7,10)])&&V (uB 0x255ecddc11440b9d) aU aQ o7 oY))&&((V (uB 93241480) fx gZ o7 oW&&V (uB 10055861391) jL gZ o7 oW)&&d9 mY kn 48410791949 aC aM 579483875 10 tV))&&((V (uB 1065611) 31632774976 mY pd o7&&V (uB 0x4cb59c10a2881d) js dc pd o7)&&V (uB 1320018807624) ew bS o7 oX))&&(((((d9 bB kn lI aI aG kq 9 [pX,(ew,7),pP,qa]&&V (uB 1069701) cK bB pd o7)&&V (uB 0x95aba063cb48) c4 dB o7 oX)&&((d9 788721711 671137824 117583887 ig 32 32 8 [(c4,8)]&&V (uB 8325) 33806217216 788721711 pd o7)&&V (uB 0x99a3b8244b48) jH bS pd oX))&&((V (uB 10859204296) jr ks pd pb&&V (uB 12469848214) mF aQ pd oY)&&V (uB 656456) fl ks pd pb))&&((V (uB 84837576) fi ks pd pb&&V (uB 1388469948104) cC ks pd pb)&&V (uB 1802680683336) gm bS pd oX)))&&(((((pd.all (fun a=>a==4032||pM.contains a)&&d9 aV cL cM aD 32 33 12 [(c0,11)])&&d9 aV cL cM aD 32 33 12 [(lw,11)])&&((d9 aV cL cM aD 32 33 12 [(cJ,11)]&&d9 aV cL cM aD oR 0x968a28965a289638a28a1861 12 tW)&&V (uB 0x95734820458f) iz jh ph pG))&&((V (uB 0xb99ba1440b9d) 5858688 lH a4 a4&&V (uB 10578299805) nh nn pp oU)&&V (uB 0x4cb5a3a1040b9d) lC nn pp oU))&&((d9 lt 1851520 4273472 aL aB 141473 6 tX&&V (uB 0x275cd5d011644b1d) ln lt ph pp)&&d9 cW 18121752608 44052774937 aE aM 596535522 10 tY)))&&(((((V (uB 12752864712) ez aW pn pr&&V (uB 1628734309832) kt aW pn pr)&&V (uB 0x5cea0821440b9d) j9 gZ oY oW)&&((d9 511305630 406372480 104933150 aC aB 137377 10 tZ&&pn.all (fun a=>pb.contains a))&&d9 ed mH mI de jd 2509897607331 12 ua))&&((V (uB 7561) dk dk pH pt&&pH.all (fun a=>oW.contains a))&&V (uB 10336896919) ew bS pe oX))&&((pH.all (fun a=>pe.contains a)&&d9 732871403 674007200 58864203 aH aB 149603 11 ub)&&V (uB 11934909583) ip bC py pf)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acz:((((((((d9 gu 807159968 130233687 aJ aG 9578660 12 uc&&V (uB 51) cG dc o7 o7)&&V (uB 4) cF dc o7 o7)&&((V (uB 37) fu bB o7 o7&&V (uB 1) aZ bB o7 o7)&&V (uB 1836654512968) bG bS o7 oX))&&((d9 bD fv hH de ie 0x9658a28a28a3 12 ud&&(B 2046).all (fun a=>o7.contains a))&&V (uB 0x4ad40891e58ec8) dg bV pl oW))&&((V (uB 15) iu it pl pl&&d9 bZ lk ll aC jd 2648426821990 11 ue)&&V (uB 1287284409489) cO bZ pA pl))&&(((((V (uB 0x4cb9a82165cec8) ei bE (B 3070) pF&&V (uB 0xd1dc12258ec8) bE bE px pF)&&V (uB 0x265cea082163cb1d) ei bE pN pF)&&((V (uB 12471797149) d0 bC pD pf&&V (uB 1525643494416) da gC pw oU)&&V (uB 969672) aQ aQ pw oY))&&((V (uB 12455944331) 60129775104 jh pw pG&&d9 oK 17181179904 5372903424 511 0 0 4 [])&&V (uB 1285662196881) 174720 oK pw pu))&&((d9 bM 671123584 33694208 bA aA 2210 7 [(174720,5),pY]&&d9 bJ cX f8 aE aG 9054437 10 uf)&&V (uB 2010315376791) b7 bJ pu pw)))&&((((((B 3031).all (fun a=>pu.contains a)&&V (uB 0xb5a410224897) 60144222264 jh (B 3038) pG)&&(B 3023).all (fun a=>pl.contains a))&&((V (uB 122356808) kG gC pf oU&&V (uB 38) 5768576 mR pf pf)&&V (uB 859421) ey nl pf oY))&&((V (uB 6557) 369100160 nl pf oY&&V (uB 11935958088) me bS pf oX)&&d9 511182720 406323328 104859392 b6 bH 36030003491 8 ug))&&((V (uB 111905547) 63265308672 511182720 pD pf&&pD.all (fun a=>a==kf||(B 3031).contains a))&&pD.all (fun a=>a==63||(B 3038).contains a))))&&(((((d9 b7 oL oM aE 32 33 9 [(60144222264,8)]&&pD.all (fun a=>a==kg||(B 3023).contains a))&&d9 b7 oL oM aE 32 32 9 [(it,9)])&&((d9 b7 oL oM aE 32 32 9 [(63265308672,9)]&&V (uB 0xd20882258ec8) ff gC pD oU)&&V (uB 1596140571549) eg bC pD pf))&&((V (uB 12350312136) 51552190512 nl pD oY&&d9 bX ek el aH bH 41399490789 11 uh)&&V (uB 10055861391) df bC ps pf))&&((V (uB 10068444360) 289669137 nl ps oY&&V (uB 77745096) 35995779072 nl ps oY)&&V (uB 9951350472) lF 511182720 ps pf)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acA:((((((((V (uB 1285273307208) fw lt ps pf&&V (uB 1288760871752) gp 511182720 ps pf)&&V (uB 0x4ad41092058ec8) lx lt ps pf)&&((V (uB 1271598010056) 35442130977 nl ps oY&&d9 bZ lk ll aC ie 0x9a38a38a69a3 11 ui)&&V (uB 37) lq bZ (B 3959) ps))&&((V (uB 11932960840) mT gC pf oU&&V (uB 6672) aR bC pf pf)&&V (uB 51) mS lt pf pf))&&((V (uB 662801) 45760 nl pf oY&&d9 112320 32896 79424 4095 32 32 5 [(45760,5)])&&V (uB 859408) 58240 lN pf pf))&&(((((d9 124800 49280 75520 32767 32 32 5 [(58240,5)]&&V (uB 6672) 251659200 112320 pf pf)&&d9 238551936 137887872 100664064 bA 32 32 5 [(kG,5)])&&((V (uB 1066952) 302064768 nl pc oY&&pf.all (fun a=>pc.contains a))&&d9 cD lu lv aH 0x20820820820820820820 0x269a59a59658a38e38e6 11 uj))&&((V (uB 0xb19bb8210410) ea bC pk pf&&V (uB 93241480) eq bC pk pf)&&d9 jV mU 40903058710 aT aG 10369251 11 uk))&&((V (uB 1562162299920) dD bC pg pf&&V (uB 1802680650568) lP lF pg pl)&&V (uB 0xd1dc1023cb48) 1006882560 lF pg pl)))&&(((((d9 cA lm mz aC aM 663627939 11 ul&&V (uB 0x2e690410b1e5cec8) la mC pI pr)&&V (uB 0x69041092258ec8) la mC (B 2039) pr)&&((V (uB 0xb9a3a1644ec8) kZ mC (B 3551) pr&&V (uB 0x957b48204897) iz jh pu pG)&&V (uB 1288760872648) 18258067473 nl pu oY))&&((V (uB 12725536919) mM jh pu pG&&V (uB 1529279041224) 21480079380 nl pu oY)&&V (uB 10029548951) 52626194432 nl pu oY))&&((V (uB 12458050967) jS nl pu oY&&V (uB 0x95733742c896) cU aQ pu oY)&&V (uB 10031743176) bF aR pu oW)))&&(((((d9 14110773 1327136 12783637 kK 32 32 6 [qm]&&d9 cP lg lh en mk 0x238e59658a5962 10 um)&&V (uB 0x50b9a3b8228848) cN cP pE pu)&&((V (uB 1388352621384) 61218459705 cP pv pu&&V (uB 0x296aee0821e58ec8) cP cP pG pu)&&V (uB 0xa1a3a043cb48) cP cP pC pu))&&((i2 cW 10 14 ph&&i2 ed 12 14 pn)&&i2 cP 10 14 pC))&&((i2 61218459705 10 14 pv&&i2 ei 10 14 (B 3070))&&i2 bD 12 14 (B 2046))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma acB:((((((((d9 b6 h6 et eu 0x20820820820820820820820820820 0x278e69259e7aa49258e38a28a28a1 14 uo&&i2 fm 12 14 po)&&i2 cD 11 14 pf)&&((i2 bE 10 14 pF&&i2 kZ 10 14 pw)&&i2 c0 10 14 pM))&&((i2 bD 12 14 pt&&i2 fm 12 14 pc)&&d9 b6 h6 et eu oR 0x9e79e79249e49238a28a28a2 14 up))&&(i2 ds 10 14 pL&&i2 jV 11 14 pk))&&(((((i2 cA 11 14 pg&&i2 c0 10 14 pp)&&i2 cN 10 14 pE)&&((i2 aK 12 14 oX&&i2 bZ 11 14 ps)&&i2 lq 11 14 (B 3959)))&&((i2 gu 12 14 py&&i2 732871403 11 14 pH)&&i2 cP 10 14 pu))&&(i2 la 10 14 (B 2039)&&d9 b6 h6 et eu no 0x239e49269e58a28a2 14 uq)))&&(((((i2 cW 10 14 pm&&i2 mC 10 14 pr)&&i2 mC 10 14 pK)&&((i2 cO 11 14 pA&&i2 cJ 10 14 pl)&&i2 bB 10 14 pB))&&((d9 b6 h6 et eu nQ 0x9668e58e49628a28a2 14 ur&&i2 ei 10 14 pN)&&i2 bE 10 14 px))&&(i2 cP 10 14 pG&&i2 kZ 10 14 (B 3551))))&&(((((i2 bX 11 14 pD&&i2 la 10 14 pI)&&d9 b6 h6 et eu 0x820820820820820820820820820820820820 0x9aa9a69679ea8e78e3aa58a28a28a28a28a2 14 ut)&&((d9 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 0x278e38a39249239659a89e89ea9e7aa8aa59259e79aa964aa49659659659649248e38e38a1 14 uu&&d9 b6 h6 et eu oS 0x24a6aaa5aa58e98e59a28a28a28a28a2 14 uv)&&d9 b6 h6 et eu 0x820820820820820820820820820820 0x9e9aaaa69aa8964aa48e49628a28a2 14 uw))&&((d9 b6 h6 et eu oS 0x24a659669a69659259a28a28a28a28a2 14 ux&&i2 aV 12 14 pd)&&i2 bD 12 14 o7))&&(d9 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x269a8a28923965964a28a27969a289e8968965964a259a8a259659a8a25a28a289a59659659638e38e28a28a28a2 14 uy&&d9 b6 h6 et eu 0 0 14 [])))=true:=by decide +kernel
abbrev acC:=(N (G (G acb)))
abbrev acD:=(N (O (E (G acb))))
abbrev acE:=(N (O (H (E acb))))
abbrev acF:=(O (O (E (E acb))))
abbrev acG:=(O (O (H (F acc))))
abbrev acH:=(N (O (H (F acc))))
abbrev acI:=(O (O (E (F acc))))
abbrev acJ:=(N (O (E (F acc))))
abbrev acK:=(N (H (E acc)))
abbrev acL:=(N (O (G (G acd))))
abbrev acM:=(O (O (F (G acd))))
abbrev acN:=(O (O (H (G acd))))
abbrev acO:=(N (O (H (G acd))))
abbrev acP:=(N (H (G acd)))
abbrev acQ:=(O (O (E (G acd))))
abbrev acR:=(N (O (E (G acd))))
abbrev acS:=(O (O (G (F acd))))
abbrev acT:=(O (O (F (H acd))))
abbrev acU:=(N (O (F (H acd))))
abbrev acV:=(O (O (E (E acd))))
abbrev acW:=(N (O (E (E acd))))
abbrev acX:=(N (E (E acd)))
abbrev acY:=(O (O (G (G ace))))
abbrev acZ:=(N (O (H (G ace))))
abbrev ac0:=(N (H (G ace)))
abbrev ac1:=(O (O (E (G ace))))
abbrev ac2:=(O (O (G (F ace))))
abbrev ac3:=(N (G (F ace)))
abbrev ac4:=(O (O (F (F ace))))
abbrev ac5:=(N (O (F (F ace))))
abbrev ac6:=(N (O (F (G acf))))
abbrev ac7:=(N (O (H (F acf))))
abbrev ac8:=(N (E (H acf)))
abbrev ac9:=(N (O (F (F acg))))
abbrev ada:=(N (O (H (F acg))))
abbrev adb:=(O (O (F (F ach))))
abbrev adc:=(N (O (F (F ach))))
abbrev ade:=(O (O (G (E ach))))
abbrev adf:=(N (G (E ach)))
abbrev adg:=(O (O (H (E ach))))
abbrev adh:=(N (O (F (E aci))))
abbrev adi:=(O (O (E (E aci))))
abbrev adj:=(O (O (F (H ack))))
abbrev adk:=(N (O (E (H ack))))
abbrev adl:=(N (G (F acl)))
abbrev adm:=(N (O (F (F acl))))
abbrev adn:=(O (O (H (F acl))))
abbrev ado:=(O (O (G (H acl))))
abbrev adp:=(O (O (E (H acl))))
abbrev adq:=(N (E (H acl)))
abbrev adr:=(N (O (F (E acl))))
abbrev ads:=(O (O (H (E acl))))
abbrev adt:=(N (E (E acl)))
abbrev adu:=(O (O (G (G acm))))
abbrev adv:=(O (O (F (F acn))))
abbrev adw:=(N (O (E (G aco))))
abbrev adx:=(O (O (G (G acp))))
abbrev ady:=(O (O (E (F acq))))
abbrev adz:=(O (O (G (H acq))))
abbrev adA:=(N (O (E (H acq))))
abbrev adB:=(O (O (E (E acq))))
abbrev adC:=(N (O (E (E acq))))
abbrev adD:=(O (O (E (F acr))))
abbrev adE:=(O (O (H (E acr))))
abbrev adF:=(N (O (E (G acs))))
abbrev adG:=(N (F (H acv)))
abbrev adH:=(N (E (H acv)))
abbrev adI:=(O (O (F (E acv))))
abbrev adJ:=(N (O (H (E acv))))
abbrev adK:=(O (O (E (E acv))))
abbrev adL:=(N (O (H (E acw))))
lemma uz:U nj a4 3:=e0 (O (O (G (G acb)))) a6 (by decide +kernel)
lemma uC:U bS a4 5:=e0 acC a6 (by decide +kernel)
lemma uD:U lH a4 4:=e0 (O (O (F (G acb)))) a6 (by decide +kernel)
lemma uE:U iL a4 6:=e0 (N (O (F (G acb)))) (I uC (I uz (I uD a6))) (by decide +kernel)
lemma uF:U c4 a4 6:=a3 (N (F (G acb))) uE
lemma uG:U ew a4 5:=a3 (O (O (H (G acb)))) uC
lemma uH:U nl oY 4:=e0 (N (O (H (G acb)))) a6 (by decide +kernel)
lemma uI:U aQ oY 6:=e0 (N (H (G acb))) (I uH a6) (by decide +kernel)
lemma uJ:U bF pb 6:=a3 (O (O (E (G acb)))) uI
lemma uL:U du pb 6:=a3 (N (E (G acb))) uI
lemma uM:U du ph 6:=a8 acD uL
lemma uN:U bB ph 9:=e0 (O (O (G (F acb)))) (I (b8 4030 (d4 (a3 (N (O (G (G acb)))) uz))) (I (b8 4030 (d4 uF)) (I (b8 4030 (d4 uG)) (I (a8 acD uJ) (I uM a6))))) (by decide +kernel)
lemma uO:U gx po 4:=e0 (N (O (G (F acb)))) a6 (by decide +kernel)
lemma uS:U nm oX 3:=e0 (N (O (F (F acb)))) a6 (by decide +kernel)
lemma uT:U bS oX 6:=e0 (N (F (F acb))) (I uS a6) (by decide +kernel)
lemma uU:U gz pe 6:=a3 (O (O (H (F acb)))) uT
lemma uV:U c7 pe 6:=a3 (N (O (H (F acb)))) uT
lemma uW:U b4 pe 8:=e0 (N (H (F acb))) (I (a3 (N (G (F acb))) uO) (I (a3 (O (O (F (F acb)))) uO) (I uU (I uV a6)))) (by decide +kernel)
lemma uX:U 783813504 pe 8:=a3 (O (O (E (F acb)))) uW
lemma uY:U bS oU 5:=e0 acC a6 (by decide +kernel)
lemma vb:U aR pc 6:=a3 (N (O (G (H acb)))) uI
lemma vd:U gC oU 4:=e0 (O (O (F (H acb)))) a6 (by decide +kernel)
lemma vh:U dv pc 8:=e0 (N (O (H (H acb)))) (I (a3 (N (G (H acb))) uT) (I (a3 (N (O (F (H acb)))) vd) (I (a3 (N (F (H acb))) uO) (I (a3 (O (O (H (H acb)))) uT) a6)))) (by decide +kernel)
lemma vi:U dw pc 6:=a3 (N (H (H acb))) uT
lemma vj:U aS pc 9:=e0 (O (O (E (H acb)))) (I (a3 (N (O (E (F acb)))) uY) (I (a3 (N (E (F acb))) uY) (I (a3 (O (O (G (H acb)))) uO) (I vb (I vh (I vi a6)))))) (by decide +kernel)
lemma vk:U 9177280 pc 4:=a3 (N (O (E (H acb)))) uO
lemma vm:U cE pc 6:=a3 (O (O (G (E acb)))) uI
lemma vn:U bM oW 6:=a3 (N (O (G (E acb)))) uT
lemma vo:U gZ oW 7:=e0 (N (G (E acb))) (I vn a6) (by decide +kernel)
lemma vq:U dx pc 9:=e0 (N (O (F (E acb)))) (I vk (I (a3 (N (E (H acb))) uH) (I vh (I vm (I (a3 (O (O (F (E acb)))) vo) a6))))) (by decide +kernel)
lemma vr:U aU pm 6:=a3 (N (F (E acb))) uI
lemma vu:U bG oT 5:=a3 (N (H (E acb))) uC
lemma vw:U aR a4 5:=e0 acF a6 (by decide +kernel)
lemma vx:U aW pm 7:=e0 (N (O (E (E acb)))) (I (a8 acE (a3 (O (O (H (E acb)))) uC)) (I (a8 acE vu) (I (b8 4015 (d4 vw)) a6))) (by decide +kernel)
lemma vy:U i5 oT 6:=a3 (N (E (E acb))) uE
lemma vA:U ko pm 8:=e0 (O (O (G (G acc)))) (I vx (I (a8 acE vy) a6)) (by decide +kernel)
lemma vC:U b4 pm 7:=e0 (N (G (G acc))) (I (a3 (N (O (G (G acc)))) uY) a6) (by decide +kernel)
lemma vD:U fr pm 4:=a3 (O (O (F (G acc)))) vd
lemma vE:U ey oW 4:=a3 (N (O (F (G acc)))) uH
lemma vG:U bG pA 6:=e0 (O (O (H (G acc)))) a6 (by decide +kernel)
lemma vI:U bM pA 5:=fun hb=>(a8 (N (F (G acc))) vn) (S8 hb (by decide) (le_refl 1))
lemma vJ:U aW pA 8:=e0 (N (O (H (G acc)))) (I (a8 (N (F (G acc))) vE) (I vG (I vI a6))) (by decide +kernel)
lemma vL:U da pr 4:=a3 (O (O (E (G acc)))) vd
lemma vM:U aY a4 5:=a3 (N (O (E (G acc)))) vw
lemma vO:U ey pr 4:=a3 (O (O (G (F acc)))) uH
lemma vQ:U aW pr 8:=e0 (N (O (G (F acc)))) (I vL (I (b8 3951 (d4 vM)) (I (a3 (N (E (G acc))) uI) (I vO a6)))) (by decide +kernel)
lemma vT:U aW oV 7:=a3 (N (O (F (F acc)))) vx
lemma vW:a5 aS pA 9 []:=d5 acH (I vJ a6) (by decide +kernel)
lemma vX:a5 aS pr 9 [bH,kl]:=d5 acH (I vQ a6) (by decide +kernel)
lemma vY:a5 aS pK 9 [kj,bH,kl]:=d5 acH (I (a3 (N (G (F acc))) vQ) a6) (by decide +kernel)
lemma vZ:a5 aS oV 9 [kk,kj,bH,kl]:=d5 (N (E (F acc))) (I (a3 (O (O (F (F acc)))) uO) (I vT (I (a3 (N (F (F acc))) uI) a6))) (by decide +kernel)
lemma vV:U aS oV 9:=m2 (d7 kl acG vW (d7 bH (N (H (F acc))) (n9 [kl] (a3 (N (H (G acc))) vj)) (d7 kj acI vX (d7 kk acJ vY vZ))))
lemma wc:U aR oU 5:=e0 acF a6 (by decide +kernel)
lemma wd:U aU oZ 5:=a3 (O (O (G (H acc)))) wc
set_option maxHeartbeats 0 in
lemma wg:U aZ oZ 9:=e0 (O (O (F (H acc)))) (I wd (I (a3 (N (O (G (H acc)))) wc) (I (a3 (N (G (H acc))) vo) a6))) (by decide +kernel)
lemma wh:U c7 oT 5:=a3 (N (O (F (H acc)))) uY
lemma wi:U cE oT 5:=a3 (N (F (H acc))) wc
lemma wj:U aU oT 5:=a3 (O (O (H (H acc)))) wc
lemma wl:U b4 oT 7:=e0 (N (G (G acc))) (I wh a6) (by decide +kernel)
lemma wm:U dw a4 5:=a3 (N (H (H acc))) uC
lemma wo:U dz oT 7:=e0 (N (O (E (H acc)))) (I (b8 4031 (d4 wm)) (I (a3 (O (O (E (H acc)))) uC) (I (b8 4031 (d4 vM)) a6))) (by decide +kernel)
lemma wq:U bU oT 5:=a3 (O (O (G (E acc)))) wc
lemma wr:U nn oU 3:=e0 (N (O (G (E acc)))) a6 (by decide +kernel)
lemma wt:U ft oU 4:=e0 (N (G (E acc))) a6 (by decide +kernel)
lemma wu:U dB oU 6:=e0 (O (O (F (E acc)))) (I uY (I wr (I wt a6))) (by decide +kernel)
lemma wv:U ja oT 6:=a3 (N (O (F (E acc)))) wu
lemma ww:U 630610240 oT 6:=e0 (N (F (E acc))) (I wq (I wj a6)) (by decide +kernel)
lemma wx:U cF oT 8:=e0 (O (O (H (E acc)))) (I wo (I (a3 (N (E (H acc))) uY) (I wq (I wj (I wv (I ww a6)))))) (by decide +kernel)
lemma wy:U dx oT 8:=e0 (N (O (H (E acc)))) (I wi (I wl (I wv a6))) (by decide +kernel)
lemma wA:U ee pe 6:=a3 (O (O (E (E acc)))) uT
lemma wD:U bT pm 7:=e0 (N (E (E acc))) (I vr (I vD (I (a3 (N (O (E (E acc)))) uO) a6))) (by decide +kernel)
lemma wG:U jc (B 3519) 5:=e0 (N (G (G acd))) a6 (by decide +kernel)
lemma wH:U bT (B 3519) 7:=e0 acM (I wG a6) (by decide +kernel)
lemma wK:a5 aZ ps 8 []:=d5 acN (I (a8 acK uV) (I (a8 acK wA) a6)) (by decide +kernel)
lemma wL:a5 aZ pm 8 [kf]:=d5 acP (I wD a6) (by decide +kernel)
lemma wM:a5 aZ po 8 [kg,kf]:=d5 acR (I (a3 (O (O (G (G acd)))) uI) (I (a8 acL vm) a6)) (by decide +kernel)
lemma wN:a5 aZ (B 3519) 8 [4032,kg,kf]:=d5 acP (I wH a6) (by decide +kernel)
lemma wO:a5 aZ oT 8 [kl,4032,kg,kf]:=d5 acS (I wi (I wj (I vu (I (a3 (N (O (F (G acd)))) uC) a6)))) (by decide +kernel)
lemma wJ:U aZ oT 8:=m2 (d7 kf (N (F (G acd))) wK (d7 kg acO wL (d7 4032 acQ wM (d7 kl (N (E (G acd))) wN wO))))
lemma wR:U aS pg 9:=e0 (O (O (F (F acd)))) (I (a3 (N (G (F acd))) uW) a6) (by decide +kernel)
lemma wV:U lN pf 4:=e0 (N (O (H (F acd)))) a6 (by decide +kernel)
lemma wX:U bC pf 7:=e0 (O (O (E (F acd)))) (I (a8 (O (O (H (F acd)))) (a3 (N (F (F acd))) uH)) (I wV (I (a3 (N (H (F acd))) wV) a6))) (by decide +kernel)
lemma wY:U aY pk 7:=a3 (N (O (E (F acd)))) wX
lemma wZ:U aY oX 6:=a3 (N (E (F acd))) uI
lemma xC:a5 aS pk 9 [kj,kl,bH]:=d5 (N (F (H acd))) (I wY a6) (by decide +kernel)
lemma xD:a5 aS oX 9 [kk,kj,kl,bH]:=d5 (O (O (H (H acd)))) (I wZ (I (b8 4091 (d4 wm)) (I (a3 (O (O (G (H acd)))) wl) a6))) (by decide +kernel)
lemma xB:U aS oX 9:=m2 (d7 bH (N (O (G (H acd)))) (n9 [] (a3 (N (O (G (F acd)))) vj)) (d7 kl (N (G (H acd))) (n9 [bH] wR) (d7 kj acT (n9 [kl,bH] (a3 (N (O (F (F acd)))) vV)) (d7 kk acU xC xD))))
lemma xE:U dv oW 8:=a3 (N (O (H (H acd)))) uW
lemma xF:U aS oY 9:=a3 (N (H (H acd))) vV
lemma xG:U aS oU 9:=a3 (O (O (E (H acd)))) xB
lemma xI:U dz a4 7:=a3 (N (E (H acd))) wo
lemma xJ:U i8 a4 5:=a3 (O (O (G (E acd)))) vw
lemma xK:U aU oV 6:=a3 (N (O (G (E acd)))) uI
lemma xL:U fr oV 4:=a3 (N (G (E acd))) uO
lemma xN:U bT oV 7:=e0 (N (E (E acc))) (I xK (I xL (I (a3 (O (O (F (E acd)))) uO) a6))) (by decide +kernel)
lemma xO:U bU pc 6:=a3 (N (O (F (E acd)))) uI
lemma xP:U jc oW 5:=e0 (N (G (G acd))) a6 (by decide +kernel)
lemma xQ:U bT oW 7:=e0 acM (I xP a6) (by decide +kernel)
lemma xR:U cE a4 5:=a3 (N (F (E acd))) vw
lemma xS:U aU a4 5:=a3 (O (O (H (E acd)))) vw
lemma xW:a5 aZ pe 8 []:=d5 acN (I uV (I wA a6)) (by decide +kernel)
lemma xX:a5 aZ oV 8 [kf]:=d5 acP (I xN a6) (by decide +kernel)
lemma xY:a5 aZ pc 8 [kg,kf]:=d5 acR (I xO (I vm a6)) (by decide +kernel)
lemma xZ:a5 aZ oW 8 [4032,kg,kf]:=d5 acP (I xQ a6) (by decide +kernel)
lemma ym:a5 aZ a4 8 [kl,4032,kg,kf]:=d5 acS (I xR (I xS (I (a3 (N (O (H (E acd)))) uC) (I (a3 (N (H (E acd))) uC) a6)))) (by decide +kernel)
lemma xV:U aZ a4 8:=m2 (d7 kf acV xW (d7 kg acW xX (d7 4032 acX xY (d7 kl acY xZ ym))))
lemma yn:U aW a4 7:=a3 (N (O (G (G ace)))) wo
lemma yq:a5 a9 pe 10 []:=d5 (O (O (F (G ace)))) (I uW (I uX a6)) (by decide +kernel)
lemma yr:a5 a9 pc 10 [kf]:=d5 (N (O (F (G ace)))) (I vj (I vq a6)) (by decide +kernel)
lemma yu:a5 a9 pm 10 [4032,kf]:=d5 (O (O (H (G ace)))) (I vr (I vA (I vC (I vD a6)))) (by decide +kernel)
lemma yv:a5 a9 oV 10 [ki,4032,kf]:=d5 acZ (I vV a6) (by decide +kernel)
lemma yw:a5 a9 oZ 10 [kg,4032,kf]:=d5 (N (O (E (G ace)))) (I wg a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma yx:a5 a9 oT 10 [ke,kg,4032,kf]:=d5 (N (E (G ace))) (I wh (I wi (I wj (I (a3 (N (O (H (H acc)))) vd) (I (b8 4031 (d4 vw)) (I wl (I wx (I wy (I wJ (I vy a6)))))))))) (by decide +kernel)
lemma yy:a5 a9 oX 10 [ki,kg,4032,kf]:=d5 acZ (I xB a6) (by decide +kernel)
lemma yz:a5 a9 oW 10 [ke,ki,kg,4032,kf]:=d5 (N (O (G (F ace)))) (I xE a6) (by decide +kernel)
lemma yA:a5 a9 oY 10 [kl,ke,ki,kg,4032,kf]:=d5 acZ (I xF a6) (by decide +kernel)
lemma yB:a5 a9 oU 10 [kj,kl,ke,ki,kg,4032,kf]:=d5 acZ (I xG a6) (by decide +kernel)
lemma yC:a5 a9 o7 10 [kk,kj,kl,ke,ki,kg,4032,kf]:=d5 (N (F (F ace))) (I (a3 (N (O (E (H acd)))) vh) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma yD:a5 a9 a4 10 [bH,kk,kj,kl,ke,ki,kg,4032,kf]:=d5 (O (O (H (F ace)))) (I xI (I xJ (I xV (I vw (I yn (I xR (I (a3 (N (G (G ace))) uC) a6))))))) (by decide +kernel)
lemma yp:U a9 a4 10:=m2 (d7 kf acV yq (d7 4032 acX yr (d7 kg acW (d7 ki (N (F (G ace))) yu yv) (d7 ki ac0 (d7 ke ac1 yw yx) (d7 ke ac2 yy (d7 kl acY yz (d7 kj ac3 yA (d7 kk ac4 yB (d7 bH ac5 yC yD)))))))))
lemma yE:U fu pn 9:=a3 (N (O (H (F ace)))) uN
lemma yG:U aY oU 6:=a3 (O (O (E (F ace)))) uI
lemma yH:U ks pb 3:=e0 (N (O (E (F ace)))) a6 (by decide +kernel)
lemma yI:U 613416960 oU 3:=a3 (N (E (F ace))) yH
set_option maxHeartbeats 0 in
lemma yJ:U cF oU 9:=e0 (O (O (G (H ace)))) (I (a3 (N (H (F ace))) uT) (I yG (I yI a6))) (by decide +kernel)
lemma yK:U dc oU 9:=a3 (N (O (G (H ace)))) yJ
lemma yL:U ez a4 7:=a3 (N (G (H ace))) wo
lemma yM:U bB a4 8:=a3 (O (O (F (H ace)))) xV
lemma yN:U kt a4 7:=a3 (N (O (F (H ace)))) wo
lemma yO:U ku a4 5:=a3 (N (F (H ace))) uC
lemma yP:U bF a4 5:=a3 (O (O (H (H ace)))) vw
lemma yQ:U bU a4 5:=a3 (N (O (H (H ace)))) vw
lemma yS:U dc a4 8:=e0 (O (O (E (H ace)))) (I yL (I yO (I yP (I yQ (I (a3 (N (H (H ace))) uE) a6))))) (by decide +kernel)
lemma yT:U dd a4 8:=a3 (N (O (E (H ace)))) yS
lemma yU:U fu a4 8:=a3 (N (E (H ace))) xV
lemma yV:U kv a4 5:=a3 (O (O (G (E ace)))) uC
lemma yW:U du a4 5:=a3 (N (O (G (E ace)))) vw
lemma yX:U kx a4 5:=a3 (N (G (E ace))) uC
lemma zB:a5 bD ph 11 []:=d5 (O (O (H (E ace)))) (I uN a6) (by decide +kernel)
lemma zC:a5 bD oT 11 [63]:=d5 (N (O (H (E ace)))) (I (b8 4031 (d4 yp)) a6) (by decide +kernel)
lemma zD:a5 bD pn 11 [ki]:=d5 (O (O (E (E ace)))) (I yE a6) (by decide +kernel)
lemma zE:a5 bD oY 11 [63,ki]:=d5 (N (O (E (E ace)))) (I xF a6) (by decide +kernel)
lemma zF:a5 bD oU 11 [kj,ki]:=d5 (N (E (E ace))) (I yK (I xG a6)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma zG:a5 bD a4 11 [kk,kj,ki]:=d5 (O (O (G (G acf)))) (I yp (I yL (I yM (I yN (I yT (I yU (I yV (I yW (I yX (I (a3 (O (O (F (E ace)))) uC) (I (a3 (N (O (F (E ace)))) vw) a6))))))))))) (by decide +kernel)
lemma zA:U bD a4 11:=m2 (d7 ki ac0 (d7 63 (N (F (E ace))) zB zC) (d7 kj ac3 (d7 63 (N (H (E ace))) zD zE) (d7 kk ac4 zF zG)))
lemma zH:U np oT 12:=e0 (N (O (G (G acf)))) (I (b8 4031 (d4 zA)) a6) (by decide +kernel)
lemma zI:U df oT 6:=a3 (N (G (G acf))) uI
lemma zJ:U cG a4 8:=a3 (O (O (F (G acf)))) yS
lemma zK:U df ph 6:=a8 ac6 zI
lemma zL:U lP oU 7:=e0 (N (F (G acf))) a6 (by decide +kernel)
lemma zN:U dC oT 8:=e0 (N (O (H (G acf)))) (I (a3 (O (O (H (G acf)))) zL) a6) (by decide +kernel)
lemma zP:U 191406 a4 6:=e0 (O (O (E (G acf)))) a6 (by decide +kernel)
lemma zR:U je oT 9:=e0 (N (E (G acf))) (I (a3 (N (H (G acf))) zN) (I zI (I (b8 4031 (d4 (a3 (N (O (E (G acf)))) zP))) a6))) (by decide +kernel)
lemma zV:U hJ oZ 6:=e0 (N (G (F acf))) (I (a3 (O (O (G (F acf)))) wt) (I (a3 (N (O (G (F acf)))) wr) a6)) (by decide +kernel)
lemma zZ:U hQ ph 3:=a8 ac6 (a3 (N (F (F acf))) yH)
set_option maxHeartbeats 0 in
lemma Aa:a5 cH ph 11 []:=d5 (O (O (H (F acf)))) (I uM (I zK (I (a8 ac6 zR) (I (a3 (O (O (F (F acf)))) zV) (I (a3 (N (O (F (F acf)))) zV) (I zZ a6)))))) (by decide +kernel)
lemma z7:U cH ph 11:=m2 Aa
lemma Ae:U fx a4 6:=a3 (N (H (F acf))) uE
lemma Af:U fa oU 9:=e0 (O (O (E (F acf)))) (I (b8 3839 (d4 yT)) (I yG (I (b8 3839 (d4 Ae)) a6))) (by decide +kernel)
lemma Bs:U jg oV 8:=a3 (N (O (G (H acf)))) uW
lemma B2:U fb oV 9:=e0 (N (G (H acf))) (I (a3 (O (O (G (H acf)))) uI) (I xL (I Bs a6))) (by decide +kernel)
lemma B5:U fb pe 9:=a3 (O (O (F (H acf)))) B2
lemma Cr:a5 cH po 11 [63]:=d5 (N (F (H acf))) (I (a8 acL vq) a6) (by decide +kernel)
lemma Cw:a5 cH oZ 11 [4032,63]:=d5 (O (O (H (H acf)))) (I (b8 4027 (d4 zJ)) (I (a8 ac7 zN) (I (a8 ac7 wy) (I (a8 ac7 (a3 (N (O (E (F acf)))) Af)) (I (a3 (N (E (F acf))) uI) a6))))) (by decide +kernel)
lemma CE:a5 cH ps 11 [ke,4032,63]:=d5 (N (O (H (H acf)))) (I (a8 acK B5) a6) (by decide +kernel)
lemma CF:a5 cH pm 11 [kf,ke,4032,63]:=d5 (N (H (H acf))) (I (a3 (N (O (F (H acf)))) yJ) a6) (by decide +kernel)
lemma CG:a5 cH oT 11 [kg,kf,ke,4032,63]:=d5 (O (O (E (H acf)))) (I zI (I wl (I (b8 4031 (d4 zJ)) a6))) (by decide +kernel)
lemma Cq:U cH oT 11:=m2 (d7 63 (N (F (E ace))) (n9 [] z7) (d7 4032 acQ Cr (d7 ke ac1 Cw (d7 kf (N (F (G acd))) CE (d7 kg acO CF CG)))))
lemma CH:U fc pa 6:=a3 (N (O (E (H acf)))) uI
lemma CJ:U eg pa 6:=a3 (O (O (G (E acf)))) uI
lemma CL:U lW oU 4:=a3 (N (O (G (E acf)))) uH
lemma CO:U jh pG 7:=e0 (N (O (F (E acf)))) (I (a8 (N (G (E acf))) CL) (I (a3 (O (O (F (E acf)))) uH) a6)) (by decide +kernel)
lemma CT:a5 cS px 8 []:=d5 (O (O (E (E acf)))) (I (a8 ac8 CH) (I (a8 ac8 CJ) a6)) (by decide +kernel)
lemma CU:a5 cS (B 3551) 8 [kj]:=d5 (N (E (E acf))) (I (a3 (N (F (E acf))) CO) a6) (by decide +kernel)
lemma CV:a5 cS pI 8 [kl,kj]:=d5 (N (E (E acf))) (I (a3 (O (O (H (E acf)))) CO) a6) (by decide +kernel)
lemma CW:a5 cS pa 8 [bH,kl,kj]:=d5 (N (O (G (G acg)))) (I CH (I (a3 (N (O (H (E acf)))) uH) (I CJ a6))) (by decide +kernel)
lemma CS:U cS pa 8:=m2 (d7 kj (N (H (E acf))) CT (d7 kl (N (O (E (E acf)))) CU (d7 bH (O (O (G (G acg)))) CV CW)))
lemma CY:U cT pa 9:=e0 (O (O (F (G acg)))) (I (a3 (N (G (G acg))) CS) a6) (by decide +kernel)
lemma C8:U l4 oU 10:=e0 (O (O (H (G acg)))) (I (a3 (N (O (F (G acg)))) CY) (I (a3 (N (F (G acg))) CS) a6)) (by decide +kernel)
lemma Dc:U dg oT 8:=a3 (N (H (G acg))) CS
lemma De:U ia oX 6:=a3 (O (O (E (G acg)))) uI
lemma Df:U ma oX 8:=e0 (N (O (E (G acg)))) (I De a6) (by decide +kernel)
lemma Di:U cU a4 5:=a3 (N (O (G (F acg)))) vw
set_option maxHeartbeats 0 in
lemma Dj:U eh oT 10:=e0 (N (G (F acg))) (I Dc (I (a3 (N (E (G acg))) Df) (I (a3 (O (O (G (F acg)))) Df) (I (b8 4031 (d4 yP)) (I (b8 4031 (d4 Di)) a6))))) (by decide +kernel)
lemma Dk:U kz oT 10:=a3 (O (O (F (F acg)))) Dj
lemma Dl:U aP pa 9:=e0 ac9 (I CS a6) (by decide +kernel)
lemma Dn:U fs o7 6:=a3 (O (O (H (F acg)))) uT
lemma Dq:U iM o7 4:=a3 (O (O (E (F acg)))) vd
lemma Ds:U ff pc 4:=a3 (N (O (E (F acg)))) vd
lemma Du:U dj pc 6:=a3 (O (O (G (H acg)))) uT
lemma Dx:U fe o7 7:=a3 (N (G (H acg))) vx
lemma Dz:U md a4 5:=a3 (N (O (F (H acg)))) vw
lemma DA:U ff o7 4:=a3 (N (F (H acg))) uO
lemma DB:U ib a4 5:=a3 (O (O (H (H acg)))) vw
lemma DD:a5 fy pI 9 []:=d5 (N (H (H acg))) (I (a3 (N (F (F acg))) vQ) a6) (by decide +kernel)
lemma DE:a5 fy pt 9 [kh]:=d5 (N (O (E (H acg)))) (I (a8 ada Dn) (I (a3 (N (H (F acg))) uH) (I (a8 ada Dq) (I (a8 (N (E (F acg))) Ds) (I (a8 (N (E (F acg))) Du) (I (a3 (N (O (G (H acg)))) vG) a6)))))) (by decide +kernel)
lemma DF:a5 fy o7 9 [4032,kh]:=d5 (N (E (H acg))) (I Dx (I Dn (I Dq (I (a3 (O (O (F (H acg)))) uO) (I (b8 2047 (d4 Dz)) (I DA (I (b8 2047 (d4 DB)) a6))))))) (by decide +kernel)
lemma DC:U fy o7 9:=m2 (d7 kh (N (O (H (H acg)))) DD (d7 4032 (O (O (E (H acg)))) DE DF))
lemma DG:U cT pc 9:=a3 (O (O (G (E acg)))) DC
lemma DI:U nv pf 8:=e0 (N (G (E acg))) (I (a3 (N (O (G (E acg)))) wX) a6) (by decide +kernel)
lemma DM:U dk pt 7:=e0 (N (F (E acg))) (I (a8 ada (a3 (O (O (F (E acg)))) vd)) (I (a3 (N (O (F (E acg)))) uO) a6)) (by decide +kernel)
lemma DN:U cV pt 8:=e0 (O (O (H (E acg)))) (I DM a6) (by decide +kernel)
lemma DP:U kF pw 8:=e0 (N (H (E acg))) (I (a3 (N (O (H (E acg)))) CO) a6) (by decide +kernel)
lemma DQ:U bC pc 6:=a3 (O (O (E (E acg)))) uI
lemma DU:U ic po 8:=e0 (O (O (G (G ach)))) (I (a8 acL DQ) (I (a3 (N (O (E (E acg)))) uH) (I (a3 (N (E (E acg))) uI) a6))) (by decide +kernel)
lemma DW:U eg a4 5:=a3 (N (G (G ach))) vw
lemma DX:U aQ pc 6:=a3 (O (O (F (G ach)))) uI
lemma DZ:a5 aP pf 9 []:=d5 (N (F (G ach))) (I DI a6) (by decide +kernel)
lemma D0:a5 aP pt 9 [kj]:=d5 (N (O (H (G ach)))) (I DN a6) (by decide +kernel)
lemma D1:a5 aP pw 9 [bH,kj]:=d5 (O (O (E (G ach)))) (I DP a6) (by decide +kernel)
lemma Ea:a5 aP pM 9 [kl,bH,kj]:=d5 ac9 (I (a3 (N (O (G (G ach)))) DU) a6) (by decide +kernel)
lemma Eb:a5 aP pc 9 [km,kl,bH,kj]:=d5 (N (E (G ach))) (I (b8 4093 (d4 DW)) (I DX (I Du (I Ds a6)))) (by decide +kernel)
lemma DY:U aP pc 9:=m2 (d7 kj (N (O (F (G ach)))) DZ (d7 bH (O (O (H (G ach)))) D0 (d7 kl (N (H (G ach))) D1 (d7 km (N (O (E (G ach)))) Ea Eb))))
lemma Ec:U cT oT 9:=a3 (O (O (G (F ach)))) CY
lemma Ed:U aP oV 9:=e0 (N (O (G (F ach)))) (I Bs a6) (by decide +kernel)
lemma Ef:U dk oW 5:=e0 adb a6 (by decide +kernel)
lemma Eg:U cV oW 6:=e0 adc (I Ef a6) (by decide +kernel)
lemma Ej:U fz oW 7:=a3 (N (O (H (F ach)))) vx
lemma El:U dj pd 6:=a3 (O (O (E (F ach)))) uT
lemma Em:U jm pd 6:=a3 (N (O (E (F ach)))) uT
lemma En:U cS pd 8:=a3 (N (E (F ach))) DU
lemma Eo:U aP pd 9:=e0 (O (O (G (H ach)))) (I (a3 (N (H (F ach))) uO) (I El (I Em (I En a6)))) (by decide +kernel)
lemma Eq:U cI oY 6:=a3 (N (G (H ach))) uI
lemma Er:U jg oY 8:=a3 (O (O (F (H ach)))) vh
lemma Es:U aP oY 9:=e0 (N (O (F (H ach)))) (I (a3 (N (O (G (H ach)))) Eg) (I Eq (I uI (I Er a6)))) (by decide +kernel)
lemma Eu:U fc a4 5:=a3 (O (O (H (H ach)))) vw
lemma Ev:U fe a4 7:=a3 (N (O (H (H ach)))) wo
lemma Ew:U fz a4 7:=a3 (N (H (H ach))) wo
lemma Ey:U dk a4 5:=e0 adb a6 (by decide +kernel)
lemma Ez:U cV a4 6:=e0 adc (I Ey a6) (by decide +kernel)
lemma EA:U cI a4 5:=a3 (O (O (E (H ach)))) vw
lemma EB:U aQ a4 5:=a3 (N (O (E (H ach)))) vw
lemma EE:a5 aP oW 9 [kf,kg,kh,4032]:=d5 (N (O (G (E ach)))) (I Eg (I (a3 (N (F (F ach))) uO) (I (a3 (O (O (H (F ach)))) uO) (I Ej a6)))) (by decide +kernel)
lemma EF:a5 aP o7 9 [kj,km,kl,kf,kg,kh,4032]:=d5 (O (O (F (E ach)))) (I Dx (I (a3 (N (F (H ach))) Eg) (I (b8 2047 (d4 Eu)) (I DA a6)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma EG:a5 aP a4 9 [bH,kj,km,kl,kf,kg,kh,4032]:=d5 (N (O (F (E ach)))) (I Ev (I Ew (I Ez (I Eu (I EA (I Ey (I EB (I (a3 (N (E (H ach))) uC) a6)))))))) (by decide +kernel)
lemma ED:U aP a4 9:=m2 (d7 4032 acX (n9 [] DY) (d7 kh ade (n9 [4032] Dl) (d7 kg acW (n9 [kh,4032] Ed) (d7 kf acV (n9 [kg,kh,4032] (a3 (N (G (F ach))) DY)) (d7 kl acY EE (d7 km adf (n9 [kl,kf,kg,kh,4032] Eo) (d7 kj ac3 (n9 [km,kl,kf,kg,kh,4032] Es) (d7 bH ac5 EF EG))))))))
lemma EI:a5 fg oV 10 []:=d5 (N (F (E ach))) (I B2 a6) (by decide +kernel)
lemma EJ:a5 fg pa 10 [kg]:=d5 adg (I CY (I Dl a6)) (by decide +kernel)
lemma EK:a5 fg pe 10 [kh,kg]:=d5 (N (F (E ach))) (I B5 a6) (by decide +kernel)
lemma EL:a5 fg pc 10 [kf,kh,kg]:=d5 adg (I DG (I DY a6)) (by decide +kernel)
lemma EM:a5 fg oT 10 [4032,kf,kh,kg]:=d5 (N (O (H (E ach)))) (I Ec a6) (by decide +kernel)
lemma EN:a5 fg a4 10 [ki,4032,kf,kh,kg]:=d5 (N (H (E ach))) (I ED a6) (by decide +kernel)
lemma EH:U fg a4 10:=m2 (d7 kg acW EI (d7 kh ade EJ (d7 kf acV EK (d7 4032 acX EL (d7 ki ac0 EM EN)))))
lemma EO:U fh oU 8:=a3 (O (O (E (E ach)))) CS
lemma EP:U bN oU 9:=e0 (N (O (E (E ach)))) (I EO a6) (by decide +kernel)
lemma ES:U 1056444288 oU 8:=e0 (N (O (G (G aci)))) a6 (by decide +kernel)
lemma EU:U mg oU 8:=e0 (O (O (F (G aci)))) (I EO a6) (by decide +kernel)
lemma EW:U ny oT 8:=e0 (N (F (G aci))) (I Dc a6) (by decide +kernel)
lemma EY:U f7 a4 8:=a3 (N (O (H (G aci)))) yS
lemma Fa:U jp oZ 8:=e0 (O (O (E (G aci)))) (I zV (I (a3 (N (H (G aci))) zV) a6)) (by decide +kernel)
lemma Fg:U bJ po 9:=e0 (N (G (F aci))) (I DU (I (a3 (N (E (G aci))) vd) (I (a8 acL Du) (I (a3 (O (O (G (F aci)))) uH) (I (a3 (N (O (G (F aci)))) uT) a6))))) (by decide +kernel)
lemma Fh:U bC a4 5:=a3 (O (O (F (F aci)))) vw
lemma Fi:U jq oT 6:=a3 (N (O (F (F aci)))) uE
lemma Fo:U hJ oT 6:=e0 (N (G (F acf))) (I (a3 (N (H (F aci))) uD) (I (a3 (O (O (E (F aci)))) wr) a6)) (by decide +kernel)
lemma Fq:U nz oT 6:=a3 (N (E (F aci))) Fo
lemma Fr:U bC oY 6:=a3 (O (O (G (H aci)))) uI
lemma Fs:U aQ oY 5:=fun hb=>uI (S8 hb (by decide) (le_refl 1))
lemma Fw:U aR oW 5:=e0 acF a6 (by decide +kernel)
lemma Fy:U ft oW 4:=e0 (N (G (E acc))) a6 (by decide +kernel)
lemma FA:U bV oW 7:=e0 (O (O (H (H aci)))) (I Fw (I (a3 (N (O (F (H aci)))) Fw) (I Fy (I vE (I (a3 (N (F (H aci))) uH) a6))))) (by decide +kernel)
lemma FB:U ic oV 7:=a3 (N (O (H (H aci)))) FA
lemma FF:a5 bJ oY 8 []:=d5 (N (O (E (H aci)))) (I Fr (I Fs a6)) (by decide +kernel)
lemma FG:a5 bJ o7 8 [kj]:=d5 (N (E (H aci))) (I (a3 (N (O (G (H aci)))) uE) (I (a3 (N (G (H aci))) uH) (I (a3 (O (O (F (H aci)))) uO) a6))) (by decide +kernel)
lemma FH:a5 bJ oW 8 [bH,kj]:=d5 (O (O (G (E aci)))) (I vo a6) (by decide +kernel)
lemma FI:a5 bJ oV 8 [kl,bH,kj]:=d5 (N (O (G (E aci)))) (I FB a6) (by decide +kernel)
lemma FJ:a5 bJ pd 8 [kg,kl,bH,kj]:=d5 (N (G (E aci))) (I (a3 (N (H (H aci))) vo) a6) (by decide +kernel)
lemma FK:a5 bJ a4 8 [km,kg,kl,bH,kj]:=d5 (O (O (F (E aci)))) (I (a3 (O (O (E (H aci)))) uE) (I EB (I Fh (I uD a6)))) (by decide +kernel)
lemma FE:U bJ a4 8:=m2 (d7 kj ac3 FF (d7 bH ac5 FG (d7 kl acY FH (d7 kg acW FI (d7 km adf FJ FK)))))
lemma FM:a5 dl oZ 9 []:=d5 adh (I Fa a6) (by decide +kernel)
lemma FN:a5 dl pN 9 [ke]:=d5 adh (I (a3 (N (O (E (G aci)))) Fa) a6) (by decide +kernel)
lemma FO:a5 dl po 9 [kh,ke]:=d5 (O (O (H (E aci)))) (I Fg a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma FP:a5 dl oT 9 [4032,kh,ke]:=d5 (N (O (H (E aci)))) (I (b8 4031 (d4 Fh)) (I Fi (I (b8 4031 (d4 EB)) (I (a3 (N (F (F aci))) uD) (I (a3 (O (O (H (F aci)))) uD) (I (a3 (N (O (H (F aci)))) uE) (I Fo (I (a3 (N (O (E (F aci)))) Fo) (I Fq a6))))))))) (by decide +kernel)
lemma FQ:a5 dl a4 9 [ki]:=d5 (N (H (E aci))) (I FE a6) (by decide +kernel)
lemma FL:U dl a4 9:=m2 (d7 ki ac0 (d7 ke ac1 FM (d7 kh (N (F (E aci))) FN (d7 4032 acQ FO FP))) FQ)
lemma FU:U cJ a4 8:=a3 (N (E (E aci))) xV
lemma FX:U nA oY 7:=e0 (N (G (G acj))) (I uI a6) (by decide +kernel)
lemma FY:U fj oU 5:=e0 (O (O (F (G acj)))) a6 (by decide +kernel)
lemma F1:U bS oW 5:=e0 acC a6 (by decide +kernel)
lemma F3:U dB oX 7:=e0 (N (O (H (G acj)))) (I uT a6) (by decide +kernel)
lemma F4:U bS pd 6:=a3 (N (H (G acj))) uT
lemma F6:a5 bE oY 8 []:=d5 (O (O (E (G acj)))) (I FX (I Fr a6)) (by decide +kernel)
lemma Ga:a5 bE oU 8 [kj]:=d5 (N (O (E (G acj)))) (I wc (I FY (I (a3 (N (O (F (G acj)))) FY) (I vd (I wu (I CL a6)))))) (by decide +kernel)
lemma Gb:a5 bE oW 8 [kk,kj]:=d5 (N (E (G acj))) (I (a3 (N (F (G acj))) wc) (I F1 (I (a3 (O (O (H (G acj)))) FY) (I FA a6)))) (by decide +kernel)
lemma Gc:a5 bE pc 8 [kl,kk,kj]:=d5 (O (O (G (F acj)))) (I DQ a6) (by decide +kernel)
lemma Gd:a5 bE oX 8 [4032,kl,kk,kj]:=d5 (N (O (G (F acj)))) (I F3 a6) (by decide +kernel)
lemma Ge:a5 bE pd 8 [ke,4032,kl,kk,kj]:=d5 (N (G (F acj))) (I F4 a6) (by decide +kernel)
lemma Gf:a5 bE a4 8 [km,ke,4032,kl,kk,kj]:=d5 (O (O (F (F acj)))) (I vw (I uC (I EB (I Fh (I uE a6))))) (by decide +kernel)
lemma F5:U bE a4 8:=m2 (d7 kj ac3 F6 (d7 kk ac4 Ga (d7 kl acY Gb (d7 4032 acX Gc (d7 ke ac2 Gd (d7 km adf Ge Gf))))))
lemma Gg:U ei a4 8:=a3 (N (O (F (F acj)))) F5
lemma Gh:U kL a4 9:=a3 (N (F (F acj))) FL
lemma Gm:U 654473664 oY 6:=e0 (N (O (E (F acj)))) a6 (by decide +kernel)
lemma Go:U 162279 a4 5:=e0 (O (O (G (H acj)))) a6 (by decide +kernel)
lemma Gr:U 14646720 a4 7:=e0 (O (O (F (H acj)))) (I (a3 (N (G (H acj))) uE) a6) (by decide +kernel)
lemma Gu:U js a4 8:=a3 (O (O (H (H acj)))) yS
lemma Gv:U cK a4 8:=a3 (N (O (H (H acj)))) xV
lemma Gw:U jt a4 9:=e0 (N (H (H acj))) (I Gu (I Gv a6)) (by decide +kernel)
lemma Gx:U aV a4 10:=e0 (O (O (E (H acj)))) (I Gw (I EY (I FU a6))) (by decide +kernel)
lemma Gy:U 14646775 oT 9:=e0 (N (O (E (H acj)))) (I (b8 4031 (d4 yS)) a6) (by decide +kernel)
lemma Gz:U mm oT 9:=a3 (N (E (H acj))) Gy
lemma GA:U ge a4 6:=a3 (O (O (G (E acj)))) uE
lemma GB:U 369190294 oU 6:=e0 (N (O (G (E acj)))) a6 (by decide +kernel)
lemma GE:U gf oU 9:=e0 (O (O (F (E acj)))) (I (b8 3839 (d4 F5)) (I (b8 3839 (d4 GA)) (I (a3 (N (G (E acj))) GB) (I GB a6)))) (by decide +kernel)
lemma GG:U nF a4 8:=a3 (N (F (E acj))) F5
lemma GH:U ii a4 8:=a3 (O (O (H (E acj)))) F5
lemma GI:U fk a4 9:=e0 (N (O (H (E acj)))) (I GG (I GH a6)) (by decide +kernel)
lemma GJ:U ju a4 10:=e0 (N (H (E acj))) (I GI (I Gg (I yL (I Di a6)))) (by decide +kernel)
lemma GK:U gg a4 10:=a3 (O (O (E (E acj)))) GJ
lemma GM:U nI oT 11:=e0 (N (O (E (E acj)))) (I (b8 4031 (d4 (a3 adi FL))) (I (b8 4031 (d4 Gh)) a6)) (by decide +kernel)
lemma GN:U dn a4 8:=a3 (N (E (E acj))) F5
lemma GO:U mn a4 10:=e0 (O (O (G (G ack)))) (I Gh (I GN a6)) (by decide +kernel)
lemma GP:U 16777215 oT 10:=e0 (N (O (G (G ack)))) (I (b8 4031 (d4 zJ)) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma GU:U cT o7 9:=e0 (O (O (H (G ack)))) (I (a3 (O (O (F (G ack)))) uT) (I Dx (I (a3 (N (O (F (G ack)))) yH) (I (a3 (N (F (G ack))) yH) a6)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma GW:U dE oX 9:=e0 (N (H (G ack))) (I wZ (I De a6)) (by decide +kernel)
lemma GX:U dE oY 9:=a3 (O (O (E (G ack)))) GU
lemma GZ:U nK oY 8:=e0 (N (E (G ack))) (I (b8 3967 (d4 xI)) a6) (by decide +kernel)
lemma Ha:U gh oY 3:=a3 (O (O (G (F ack)))) yH
lemma Hb:U kN a4 7:=a3 (N (O (G (F ack)))) yL
lemma Hc:U dE a4 8:=e0 (N (G (F ack))) (I xI (I Hb a6)) (by decide +kernel)
lemma He:U dF a4 5:=a3 (N (O (F (F ack)))) vw
lemma Hf:U dG a4 5:=a3 (N (F (F ack))) vw
lemma Hl:U 374867328 a4 5:=a3 (O (O (E (F ack)))) vw
lemma Hs:a5 cY pc 10 []:=d5 adj (I (a3 (N (O (H (G ack)))) GU) a6) (by decide +kernel)
lemma Ht:a5 cY oX 10 [4032]:=d5 adj (I GW a6) (by decide +kernel)
lemma Hu:a5 cY oY 10 [ke,4032]:=d5 (N (O (F (H ack)))) (I GX (I Eq (I (a3 (N (O (E (G ack)))) FA) (I (b8 3967 (d4 GN)) (I GZ (I Ha a6)))))) (by decide +kernel)
abbrev Hv:=v9 aC 0x20820820820820820820820820820820820 0x238e39249249249249249249248628618a2 10 [kj,ke,4032] cY (k6 cY kT sG a4)
abbrev Hw:=Hv.flatMap (fun s=>q0 cY aC 0x20820820820820820820820820820820820 9 (true,s))
abbrev Hx:=Ch cY kT kU aC 0x20820820820820820820820820820820820 9
set_option maxHeartbeats 0 in
lemma Hy:Hw.all (Hx)=true:=by decide +kernel
abbrev Hz:=t4 cY kT kU aC 0x20820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HA:Hv.all (Hz)=true:=Jj cY kT kU aC 0x20820820820820820820820820820820820 7 Hv (by decide +kernel) Hy
lemma HB:a5 cY a4 10 [kj,ke,4032]:=d5 (N (F (H ack))) (I xI (I Ev (I GH (I GN (I Hb (I (a3 (O (O (F (F ack)))) Hc) (I He (I Hf (I (a3 (O (O (H (F ack)))) vw) (I DB (I vM (I (a3 (N (O (H (F ack)))) vw) (I (a3 (N (H (F ack))) vw) (I Eu (I xJ (I EA (I Hl (I Dz (I (a3 (N (O (E (F ack)))) uC) (I (a3 (N (E (F ack))) uC) (I (a3 (O (O (G (H ack)))) zP) (I (a3 (N (O (G (H ack)))) uE) (I (a3 (N (G (H ack))) zP) a6))))))))))))))))))))))) HA
lemma Hr:U cY a4 10:=m2 (d7 4032 acX Hs (d7 ke ac2 Ht (d7 kj ac3 Hu HB)))
set_option maxHeartbeats 0 in
lemma HC:U cY pc 10:=e0 (O (O (H (H ack)))) (I vi (I Du (I (b8 4093 (d4 Hb)) a6))) (by decide +kernel)
lemma HD:U ik a4 7:=a3 (N (O (H (H ack)))) yL
set_option maxHeartbeats 0 in
lemma HE:U bW pc 11:=e0 (N (H (H ack))) (I HC (I xO (I Du (I (b8 4093 (d4 HD)) a6)))) (by decide +kernel)
lemma HF:U dq oX 8:=a3 (O (O (E (H ack)))) CS
lemma HG:U dq oZ 8:=a8 adk HF
lemma HH:U cF a4 8:=a3 (N (E (H ack))) yS
lemma HL:U cZ a4 5:=a3 (N (O (G (E ack)))) vw
lemma HM:U 52626395185 o7 6:=e0 (N (G (E ack))) a6 (by decide +kernel)
lemma HO:U kW oZ 6:=a8 adk (a3 (O (O (F (E ack)))) HM)
set_option maxHeartbeats 0 in
lemma HR:a5 mr oZ 10 []:=d5 (O (O (H (E ack)))) (I HG (I (b8 4027 (d4 HH)) (I (a8 adk Df) (I (a8 ac7 (a3 (O (O (G (E ack)))) uI)) (I (b8 4027 (d4 HL)) (I (b8 4027 (d4 yQ)) (I wd (I HO (I (b8 4027 (d4 (a3 (N (O (F (E ack)))) uE))) a6))))))))) (by decide +kernel)
lemma HS:a5 mr oX 10 [ki]:=d5 (N (O (H (E ack)))) (I GW a6) (by decide +kernel)
lemma HQ:U mr oX 10:=m2 (d7 ki (N (F (E ack))) HR HS)
lemma HT:U bW oX 11:=e0 (N (H (E ack))) (I HQ a6) (by decide +kernel)
lemma HW:U cZ oV 6:=a3 (N (E (E ack))) uI
lemma HZ:U ej oX 3:=a3 (N (G (G acl))) yH
lemma Ia:U dn oX 9:=e0 (O (O (F (G acl)))) (I (a3 (N (O (G (G acl)))) DU) (I wZ (I HZ a6))) (by decide +kernel)
lemma Ic:U bW pa 11:=e0 (N (F (G acl))) (I CY (I (a3 (N (O (F (G acl)))) Ia) a6)) (by decide +kernel)
lemma Ie:a5 bW oT 11 []:=d5 (O (O (H (G acl)))) (I Dk a6) (by decide +kernel)
lemma Id:U bW oT 11:=m2 Ie
lemma Ig:a5 bW pe 11 [ke,4032]:=d5 (N (O (H (G acl)))) (I (b8 4087 (d4 Hr)) (I uU (I (a3 (O (O (E (E ack)))) uI) (I (b8 4087 (d4 Di)) (I (b8 4087 (d4 HL)) (I (b8 4087 (d4 yQ)) (I (b8 4087 (d4 (a3 (N (O (E (E ack)))) vw))) a6))))))) (by decide +kernel)
lemma Ih:a5 bW oV 11 [kf,ke,4032]:=d5 (N (H (G acl))) (I (b8 4079 (d4 Hr)) (I HW (I xK (I (b8 4079 (d4 HD)) (I (b8 4079 (d4 (a3 (O (O (G (G acl)))) uE))) a6))))) (by decide +kernel)
lemma Ii:a5 bW a4 11 [ki,kh,kg,kf,ke,4032]:=d5 (O (O (E (G acl)))) (I Hr a6) (by decide +kernel)
lemma If:U bW a4 11:=m2 (d7 4032 acX (n9 [] HE) (d7 ke ac2 (n9 [4032] HT) (d7 kf acV Ig (d7 kg acW Ih (d7 kh ade (n9 [kg,kf,ke,4032] Ic) (d7 ki ac0 (n9 [kh,kg,kf,ke,4032] Id) Ii))))))
lemma Ij:U kY pd 8:=a3 (N (O (E (G acl)))) CS
lemma Ik:U jw pd 3:=a3 (N (E (G acl))) yH
lemma Il:U kZ pd 9:=e0 (O (O (G (F acl)))) (I Ij (I Em (I Ik a6))) (by decide +kernel)
lemma IA:U dr pb 7:=a3 (O (O (F (F acl)))) wl
lemma IE:U gj a4 8:=a3 (N (O (H (F acl)))) F5
lemma IF:U b7 a4 8:=a3 (N (H (F acl))) FE
lemma IG:U ms pb 3:=a3 (O (O (E (F acl)))) yH
set_option maxHeartbeats 0 in
lemma IN:U bE pF 10:=e0 (N (G (H acl))) (I (a3 (N (O (E (F acl)))) CO) (I (b8 3837 (d4 (a3 (N (E (F acl))) uE))) (I (a8 ado DX) (I (a8 ado vb) (I (a3 (N (O (G (H acl)))) CO) a6))))) (by decide +kernel)
lemma IQ:U gk pb 3:=a3 (N (O (F (H acl)))) yH
lemma IR:U d0 a4 5:=a3 (N (F (H acl))) vw
lemma IW:a5 bX pn 10 []:=d5 (N (O (E (H acl)))) (I (a8 adl (a3 (N (O (G (F acl)))) Il)) a6) (by decide +kernel)
lemma IX:a5 bX pv 10 [kj]:=d5 (O (O (G (E acl)))) (I (a8 adm IA) (I (a8 adn (a3 (N (F (F acl))) GZ)) (I (b8 3582 (d4 IE)) (I (b8 3582 (d4 IF)) (I (a8 adm IG) a6))))) (by decide +kernel)
lemma IY:a5 bX (B 3070) 10 [kl,kj]:=d5 (N (G (E acl))) (I (a3 (O (O (F (H acl)))) IN) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma IZ:a5 bX pb 10 [km,kl,kj]:=d5 (O (O (F (E acl)))) (I IA (I (b8 4094 (d4 IE)) (I (b8 4094 (d4 IF)) (I IQ (I IG (I (b8 4094 (d4 IR)) (I (a3 (O (O (H (H acl)))) uH) (I (b8 4094 (d4 (a3 (N (O (H (H acl)))) uE))) (I (b8 4094 (d4 (a3 (N (H (H acl))) vw))) a6))))))))) (by decide +kernel)
lemma IV:U bX pb 10:=m2 (d7 kj adp IW (d7 kl adq IX (d7 km (N (O (G (E acl)))) IY IZ)))
lemma I4:a5 bX oY 10 [63]:=d5 (N (F (E acl))) (I Er (I uI (I Eq a6))) (by decide +kernel)
lemma I5:a5 bX oW 10 [kj,63]:=d5 ads (I (b8 3583 (d4 ED)) a6) (by decide +kernel)
lemma I6:a5 bX pd 10 [kl,kj,63]:=d5 (N (O (H (E acl)))) (I En (I Em (I El a6))) (by decide +kernel)
lemma I7:a5 bX o7 10 [km,kl,kj,63]:=d5 ads (I (b8 2047 (d4 ED)) a6) (by decide +kernel)
lemma I8:a5 bX a4 10 [bH,km,kl,kj,63]:=d5 ads (I ED a6) (by decide +kernel)
lemma I3:U bX a4 10:=m2 (d7 63 adr (n9 [] IV) (d7 kj ac3 I4 (d7 kl acY I5 (d7 km adf I6 (d7 bH ac5 I7 I8)))))
set_option maxHeartbeats 0 in
lemma I9:U ei ph 9:=e0 (N (H (E acl))) (I zZ a6) (by decide +kernel)
lemma JA:U hZ ph 10:=e0 (O (O (E (E acl)))) (I I9 a6) (by decide +kernel)
lemma JB:U em ph 11:=e0 (N (O (E (E acl)))) (I JA a6) (by decide +kernel)
lemma JD:a5 em pb 11 [ki]:=d5 adu (I IV a6) (by decide +kernel)
lemma JC:U em pb 11:=m2 (d7 ki adt (n9 [] JB) JD)
lemma JF:a5 em oT 11 [63]:=d5 (N (O (G (G acm)))) (I Ec a6) (by decide +kernel)
lemma JG:a5 em a4 11 [ki,63]:=d5 adu (I I3 a6) (by decide +kernel)
lemma JE:U em a4 11:=m2 (d7 63 adr (n9 [] JC) (d7 ki ac0 JF JG))
lemma JH:U ea oX 6:=a3 (N (G (G acm))) uI
lemma JI:U eb oX 3:=a3 (O (O (F (G acm)))) yH
set_option maxHeartbeats 0 in
lemma JJ:U cN oX 9:=e0 (N (O (F (G acm)))) (I JH (I JI (I HZ a6))) (by decide +kernel)
lemma JK:U le pc 9:=a3 (N (F (G acm))) JJ
lemma JL:U kz pc 10:=e0 (O (O (H (G acm)))) (I JK a6) (by decide +kernel)
lemma JN:U d0 pa 6:=a3 (N (H (G acm))) uI
lemma JO:U bY pb 3:=a3 (O (O (E (G acm)))) yH
lemma JP:U eo pb 8:=e0 (N (O (E (G acm)))) (I JO (I IQ a6)) (by decide +kernel)
lemma JR:U fl pa 3:=a3 (O (O (G (F acm)))) yH
set_option maxHeartbeats 0 in
lemma JS:U cO pa 10:=e0 (N (O (G (F acm)))) (I JN (I (a3 (N (E (G acm))) JP) (I (b8 4063 (d4 FE)) (I JR a6)))) (by decide +kernel)
lemma JU:U bN oX 9:=a3 (O (O (F (F acm)))) Fg
lemma JV:U cW a4 8:=a3 (N (O (F (F acm)))) FE
lemma JW:U bN a4 8:=a3 (N (F (F acm))) FE
lemma JX:U ep a4 8:=a3 (O (O (H (F acm)))) FE
lemma JY:U eq a4 5:=a3 (N (O (H (F acm)))) vw
lemma JZ:U df a4 5:=a3 (N (H (F acm))) vw
lemma J0:U ec a4 9:=e0 (O (O (E (F acm)))) (I yM (I HL (I JY (I JZ a6)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma J4:U mw a4 9:=e0 (N (O (G (H acm)))) (I JV (I IF (I (a3 (N (E (F acm))) zP) (I (a3 (O (O (G (H acm)))) zP) a6)))) (by decide +kernel)
lemma J6:U mx a4 5:=a3 (O (O (F (H acm)))) vw
lemma Kb:U bO a4 5:=a3 (N (O (F (H acm)))) uC
lemma KA:U jz a4 5:=a3 (N (F (H acm))) vw
lemma KD:U ip a4 5:=a3 (N (H (H acm))) vw
lemma KE:U cP a4 7:=e0 (O (O (E (H acm)))) a6 (by decide +kernel)
lemma KF:U jL a4 6:=a3 (N (O (E (H acm)))) uE
lemma KG:U bT a4 6:=e0 (N (E (H acm))) (I xS a6) (by decide +kernel)
lemma KK:U bP a4 7:=e0 (O (O (F (E acm)))) (I (a3 (N (O (G (E acm)))) uD) (I (a3 (N (G (E acm))) uD) a6)) (by decide +kernel)
lemma KM:a5 gn pb 11 []:=d5 (N (O (F (E acm)))) (I (a3 (N (O (H (G acm)))) JL) (I (a3 (N (G (F acm))) JS) a6)) (by decide +kernel)
lemma KN:a5 gn oT 11 [63]:=d5 (N (F (E acm))) (I Dj a6) (by decide +kernel)
lemma KO:a5 gn oX 11 [ki,63]:=d5 (O (O (H (E acm)))) (I JU a6) (by decide +kernel)
abbrev KP:=v9 aD 0x820820820820820820820820820820820820820820820820 0x8e49248e49259659659659659659659659658618628a28a2 11 [ke,ki,63] gn (k6 gn li sT a4)
abbrev KQ:=KP.flatMap (fun s=>q0 gn aD 0x820820820820820820820820820820820820820820820820 10 (true,s))
abbrev KR:=Ch gn li lj aD 0x820820820820820820820820820820820820820820820820 10
set_option maxHeartbeats 0 in
lemma KS:KQ.all (KR)=true:=by decide +kernel
abbrev KT:=t4 gn li lj aD 0x820820820820820820820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KU:KP.all (KT)=true:=Jj gn li lj aD 0x820820820820820820820820820820820820820820820820 8 KP (by decide +kernel) KS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KV:a5 gn a4 11 [ke,ki,63]:=d5 (N (O (H (E acm)))) (I yM (I FU (I JV (I JW (I JX (I J0 (I (a3 (N (O (E (F acm)))) J0) (I (a3 (N (G (H acm))) J4) (I yP (I Di (I yW (I uC (I JZ (I J6 (I Kb (I KA (I (a3 (O (O (H (H acm)))) uC) (I xS (I yX (I Hf (I (a3 (N (O (H (H acm)))) uC) (I uG (I HL (I KD (I DB (I GA (I Ae (I KE (I KF (I (a3 (O (O (G (E acm)))) KG) (I KG (I KK a6)))))))))))))))))))))))))))))))) KU
lemma KL:U gn a4 11:=m2 (d7 63 adr KM (d7 ki ac0 KN (d7 ke ac2 KO KV)))
lemma KW:U er a4 11:=a3 (N (H (E acm))) KL
lemma KX:U bZ a4 9:=e0 (O (O (E (E acm)))) (I JV (I yW (I J6 (I KK a6)))) (by decide +kernel)
lemma KY:U cO a4 9:=a3 (N (O (E (E acm)))) KX
lemma KZ:U bV oY 8:=a3 (N (E (E acm))) DU
lemma K2:U gp pb 7:=e0 (O (O (G (G acn)))) a6 (by decide +kernel)
lemma K4:U ir pd 8:=e0 (N (G (G acn))) (I (a3 (N (O (G (G acn)))) K2) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Li:U cA oY 10:=e0 (N (F (G acn))) (I KZ (I (b8 3967 (d4 yT)) (I (a3 (O (O (F (G acn)))) K4) (I (b8 3967 (d4 (a3 (N (O (F (G acn)))) vw))) a6)))) (by decide +kernel)
lemma Lj:U cA pn 10:=a8 adl Li
lemma Lk:U dq oU 8:=a3 (O (O (H (G acn)))) DU
lemma Lm:U ea oU 6:=a3 (N (O (H (G acn)))) uI
lemma Ln:U eq oU 6:=a3 (N (H (G acn))) uI
lemma Lo:U ds oU 9:=e0 (O (O (E (G acn)))) (I Lk (I Lm (I Ln a6))) (by decide +kernel)
lemma Lp:U cA oU 10:=e0 (N (O (E (G acn)))) (I Lo a6) (by decide +kernel)
lemma Lr:U es oW 9:=a3 (O (O (G (F acn)))) JJ
lemma Lv:a5 aK pn 11 []:=d5 (N (G (F acn))) (I Lj a6) (by decide +kernel)
lemma Lw:a5 aK pC 11 [kj]:=d5 (N (G (F acn))) (I (a8 (N (E (G acn))) Lp) a6) (by decide +kernel)
lemma Lx:a5 aK pv 11 [kk,kj]:=d5 (N (O (F (F acn)))) (I (a8 adn Lr) a6) (by decide +kernel)
abbrev Ly:=v9 aJ ie 0x9649e79e28a2 11 [kl,kk,kj] aK (k6 aK bK sW pb)
abbrev Lz:=Ly.flatMap (fun s=>q0 aK aJ ie 10 (true,s))
abbrev LA:=Ch aK bK bQ aJ ie 10
set_option maxHeartbeats 0 in
lemma LB:Lz.all (LA)=true:=by decide +kernel
abbrev LC:=t4 aK bK bQ aJ ie 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LD:Ly.all (LC)=true:=Jj aK bK bQ aJ ie 8 Ly (by decide +kernel) LB
lemma LE:a5 aK pb 11 [kl,kk,kj]:=d5 (N (F (F acn))) (I (b8 4094 (d4 yT)) (I JP (I (b8 4094 (d4 JW)) (I IQ (I (a3 (N (O (G (F acn)))) yH) (I JO (I (b8 4094 (d4 GA)) (I (b8 4094 (d4 JY)) a6)))))))) LD
lemma Lu:U aK pb 11:=m2 (d7 kj adp Lv (d7 kk adv Lw (d7 kl adq Lx LE)))
lemma LG:U dt a4 8:=a3 (N (O (H (F acn)))) FE
lemma LH:U cB pc 10:=e0 (N (H (F acn))) (I (a3 (O (O (H (F acn)))) Fg) (I vb (I (b8 4093 (d4 LG)) (I (b8 4093 (d4 GN)) a6)))) (by decide +kernel)
lemma LK:U 973319808 pr 8:=e0 (N (E (F acn))) (I vL (I (b8 3951 (d4 Fh)) a6)) (by decide +kernel)
lemma LO:U kH pE 5:=e0 (O (O (F (H acn)))) a6 (by decide +kernel)
lemma LP:U nO pm 5:=a3 (N (O (F (H acn)))) LO
lemma LQ:U ln pm 7:=e0 (N (F (H acn))) (I LP a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma LR:U cW pm 10:=e0 (O (O (H (H acn)))) (I (a3 (N (O (E (F acn)))) CS) (I (a3 (O (O (G (H acn)))) LK) (I (a3 (N (O (G (H acn)))) LK) (I (a3 (N (G (H acn))) vd) (I LP (I LQ a6)))))) (by decide +kernel)
lemma LW:U mC pr 10:=e0 (N (E (H acn))) (I (a8 (O (O (E (H acn)))) (a3 (N (H (H acn))) vd)) (I (a3 (N (O (E (H acn)))) CO) (I LK (I vQ (I vO a6))))) (by decide +kernel)
lemma LX:U mC pK 10:=a3 (O (O (G (E acn)))) LW
lemma LY:U nP pl 4:=a3 (N (O (G (E acn)))) uO
lemma L0:U 939753528 pl 5:=e0 (O (O (F (E acn)))) a6 (by decide +kernel)
lemma Ma:U it pl 8:=e0 (N (F (E acn))) (I LY (I (a3 (N (G (E acn))) uO) (I (a3 (N (O (F (E acn)))) L0) a6))) (by decide +kernel)
lemma Md:U iu oV 7:=e0 (N (H (E acn))) a6 (by decide +kernel)
lemma Mf:U cC oV 3:=a3 (N (O (E (E acn)))) yH
lemma Mh:U jw oV 3:=a3 (O (O (G (G aco)))) yH
lemma Mo:a5 cB pr 10 []:=d5 (O (O (H (G aco)))) (I (a3 (N (O (H (H acn)))) LR) a6) (by decide +kernel)
lemma Mp:a5 cB pK 10 [kj]:=d5 (N (O (H (G aco)))) (I LX a6) (by decide +kernel)
lemma Mq:a5 cB pA 10 [kk,kj]:=d5 (N (H (G aco))) (I (a3 (O (O (H (E acn)))) Ma) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Mr:a5 cB oV 10 [kl,kk,kj]:=d5 (O (O (E (G aco)))) (I vT (I FB (I (a3 (N (O (H (E acn)))) FA) (I (a3 (O (O (E (E acn)))) Md) (I Mf (I (a3 (N (E (E acn))) yH) (I Mh (I (a3 (N (O (G (G aco)))) uO) (I (a3 (N (G (G aco))) uO) (I (a3 (O (O (F (G aco)))) xP) (I (a3 (N (O (F (G aco)))) xP) (I (a3 (N (F (G aco))) xP) a6)))))))))))) (by decide +kernel)
lemma Mn:U cB oV 10:=m2 (d7 kj acI Mo (d7 kk acJ Mp (d7 kl acG Mq Mr)))
lemma Ms:U aK oV 11:=e0 adw (I Mn a6) (by decide +kernel)
lemma Mt:U cU pa 6:=a3 (N (E (G aco))) uI
lemma Mu:U le pa 8:=e0 (O (O (G (F aco)))) (I Mt a6) (by decide +kernel)
lemma Mv:U cN pa 8:=a3 (N (O (G (F aco)))) Mu
lemma Mw:U gh pa 3:=a3 (N (G (F aco))) yH
lemma Mx:U eb pa 3:=a3 (O (O (F (F aco)))) yH
lemma My:U gf pa 9:=e0 (N (O (F (F aco)))) (I Mw (I Mx (I JR a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Mz:U aK pa 11:=e0 (N (F (F aco))) (I JS (I (b8 4063 (d4 JW)) (I (b8 4063 (d4 LG)) (I Mv (I My a6))))) (by decide +kernel)
lemma MB:U cB pn 10:=e0 (N (O (H (F aco)))) (I (a3 (O (O (H (F aco)))) Ia) a6) (by decide +kernel)
lemma MG:U bO o7 6:=a3 (O (O (G (H aco)))) uT
lemma MH:U dq o7 7:=a3 (N (O (G (H aco)))) FA
lemma MJ:a5 aK pc 11 [63]:=d5 adw (I LH a6) (by decide +kernel)
lemma MK:a5 aK oX 11 [4032,63]:=d5 adw (I (a3 (O (O (E (F acn)))) LH) a6) (by decide +kernel)
lemma ML:a5 aK oY 11 [kh,kg,ke,4032,63]:=d5 adw (I (a3 (N (H (F aco))) MB) a6) (by decide +kernel)
lemma MM:a5 aK oU 11 [kj,kh,kg,ke,4032,63]:=d5 (N (G (H aco))) (I Lm (I (a3 (O (O (E (F aco)))) uI) (I Ln (I (b8 3839 (d4 F5)) a6)))) (by decide +kernel)
lemma MN:a5 aK oW 11 [kk,kj,kh,kg,ke,4032,63]:=d5 (O (O (F (H aco)))) (I (a3 (N (O (E (F aco)))) uI) (I FA (I (b8 3583 (d4 JW)) (I vn a6)))) (by decide +kernel)
lemma MO:a5 aK pd 11 [kl,kk,kj,kh,kg,ke,4032,63]:=d5 (N (O (F (H aco)))) (I F4 (I (a3 (N (E (F aco))) uI) (I El a6))) (by decide +kernel)
lemma MP:a5 aK o7 11 [km,kl,kk,kj,kh,kg,ke,4032,63]:=d5 (N (F (H aco))) (I MG (I MH (I (b8 2047 (d4 KY)) a6))) (by decide +kernel)
abbrev MQ:=v9 aJ jd 2582911789219 11 [bH,km,kl,kk,kj,kh,kg,ke,4032,63] aK (k6 aK bK s6 a4)
abbrev MR:=MQ.flatMap (fun s=>q0 aK aJ jd 10 (true,s))
abbrev MS:=Ch aK bK bQ aJ jd 10
set_option maxHeartbeats 0 in
lemma MT:MR.all (MS)=true:=by decide +kernel
abbrev MU:=t4 aK bK bQ aJ jd 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MV:MQ.all (MU)=true:=Jj aK bK bQ aJ jd 8 MQ (by decide +kernel) MT
lemma MW:a5 aK a4 11 [bH,km,kl,kk,kj,kh,kg,ke,4032,63]:=d5 (O (O (H (H aco)))) (I yn (I JW (I F5 (I GN (I KY (I IR (I EB a6))))))) MV
lemma MI:U aK a4 11:=m2 (d7 63 adr (n9 [] Lu) (d7 4032 acX MJ (d7 ke ac2 MK (d7 kg acW (n9 [ke,4032,63] Ms) (d7 kh ade (n9 [kg,ke,4032,63] Mz) (d7 kj ac3 ML (d7 kk ac4 MM (d7 kl acY MN (d7 km adf MO (d7 bH ac5 MP MW))))))))))
lemma MX:U gr a4 11:=a3 (N (O (H (H aco)))) JE
lemma MY:U gt a4 11:=a3 (N (H (H aco))) KL
lemma MZ:U mE a4 10:=a3 (O (O (E (H aco)))) I3
lemma Na:U nR a4 10:=a3 (N (O (E (H aco)))) EH
lemma Nc:U lp a4 8:=a3 (O (O (G (E aco)))) F5
lemma Ng:U mG a4 6:=a3 (O (O (F (E aco)))) uE
lemma Nk:U 50164067200 oV 8:=e0 (N (O (H (E aco)))) (I vT a6) (by decide +kernel)
lemma Nm:U ks oY 3:=a3 (O (O (E (E aco)))) yH
lemma Nn:U 647653798 oY 8:=e0 (N (O (E (E aco)))) (I (b8 3967 (d4 xI)) (I Nm a6)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma No:U iw oY 10:=e0 (N (E (E aco))) (I GX (I (a3 (O (O (H (E aco)))) uI) (I (a3 (N (H (E aco))) Nk) (I Nn a6)))) (by decide +kernel)
lemma Np:U gu oY 11:=e0 adx (I No a6) (by decide +kernel)
lemma Nq:U ix oY 9:=a3 (N (O (G (G acp)))) vq
lemma Ns:U 988524218 oY 10:=e0 (O (O (F (G acp)))) (I Nq (I (a3 (N (G (G acp))) vq) a6)) (by decide +kernel)
lemma Nt:U cH oY 11:=e0 (N (O (F (G acp)))) (I Ns a6) (by decide +kernel)
lemma Nu:U ed oY 11:=e0 (N (F (G acp))) (I KZ (I Nq a6)) (by decide +kernel)
lemma Nv:U ga pE 7:=e0 (O (O (H (G acp)))) (I LO a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma NE:a5 aX px 11 []:=d5 (N (O (G (F acp)))) (I (a3 (N (O (H (G acp)))) Nv) (I (a3 (N (H (G acp))) Nv) (I (a8 (N (O (E (G acp)))) (a3 (O (O (E (G acp)))) uI)) (I (a8 ac8 (a3 (N (E (G acp))) Fo)) (I (b8 3935 (d4 (a3 (O (O (G (F acp)))) uE))) a6))))) (by decide +kernel)
lemma ND:U aX px 11:=m2 NE
lemma NH:a5 aX oY 11 [kh]:=d5 (O (O (F (F acp)))) (I xF a6) (by decide +kernel)
lemma NF:U aX oY 11:=m2 (d7 kh (N (G (F acp))) (n9 [] ND) NH)
set_option maxHeartbeats 0 in
lemma NI:U gv a4 11:=e0 (N (O (F (F acp)))) (I Na (I Gv (I GH (I LG (I yn (I Nc a6)))))) (by decide +kernel)
lemma NM:U nT oY 10:=e0 (N (H (F acp))) (I (a3 (N (O (H (F acp)))) yJ) a6) (by decide +kernel)
lemma NO:U jR oU 9:=e0 (N (O (E (F acp)))) (I EO a6) (by decide +kernel)
lemma NP:U gb oU 10:=e0 (N (E (F acp))) (I NO a6) (by decide +kernel)
lemma NT:U mK oU 9:=e0 (O (O (F (H acp)))) (I Lk a6) (by decide +kernel)
lemma NV:U nU pb 12:=e0 (N (F (H acp))) (I (b8 4094 (d4 zA)) a6) (by decide +kernel)
lemma NX:U fk oX 10:=e0 (N (O (H (H acp)))) (I JJ a6) (by decide +kernel)
lemma NY:U fk pb 10:=a3 (N (H (H acp))) NX
lemma N8:U bF o7 6:=a3 (N (E (H acp))) uI
lemma N9:U nV pd 4:=e0 (O (O (G (E acp)))) a6 (by decide +kernel)
lemma Of:a5 cP pE 9 []:=d5 (O (O (H (E acp)))) (I (a3 (O (O (E (H acp)))) CO) a6) (by decide +kernel)
lemma Og:a5 cP (B 2039) 9 [ke]:=d5 (N (H (E acp))) (I (a3 (N (O (E (H acp)))) CO) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Oh:a5 cP o7 9 [kf,ke]:=d5 (O (O (E (E acp)))) (I N8 (I (a3 (N (O (G (E acp)))) N9) (I (a3 (N (G (E acp))) uH) (I (a3 (O (O (F (E acp)))) uH) (I (a3 (N (O (F (E acp)))) uH) a6))))) (by decide +kernel)
lemma Oe:U cP o7 9:=m2 (d7 ke (N (F (E acp))) Of (d7 kf (N (O (H (E acp)))) Og Oh))
lemma Oi:U cP pb 9:=a3 (N (O (E (E acp)))) Oe
lemma Oj:U ju pb 11:=e0 (N (E (E acp))) (I NY (I Oi a6)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ox:a5 lf pJ 10 []:=d5 (N (E (G acq))) (I (a8 (N (G (G acq))) (a3 (N (O (G (G acq)))) CO)) (I (a8 (N (O (F (G acq)))) (a3 (O (O (F (G acq)))) uI)) (I (a8 (O (O (H (G acq)))) (a3 (N (F (G acq))) yH)) (I (b8 3743 (d4 KF)) (I (a8 (N (H (G acq))) (a3 (N (O (H (G acq)))) Fo)) a6))))) (by decide +kernel)
lemma Oy:a5 lf pG 10 [ki]:=d5 (O (O (G (F acq)))) (I (a8 (N (G (E acf))) (a3 (O (O (E (G acq)))) EP)) a6) (by decide +kernel)
lemma Ow:U lf pG 10:=m2 (d7 ki (N (O (E (G acq)))) Ox Oy)
lemma OA:U es oX 9:=a3 (N (G (F acq))) Oe
lemma OB:U cO oX 10:=e0 (O (O (F (F acq)))) (I OA a6) (by decide +kernel)
lemma OE:a5 iA ph 11 []:=d5 (N (F (F acq))) (I (a3 (N (O (G (F acq)))) Ow) a6) (by decide +kernel)
lemma OF:a5 iA pb 11 [ki]:=d5 (O (O (H (F acq)))) (I (a3 (N (O (F (F acq)))) OB) a6) (by decide +kernel)
lemma OD:U iA pb 11:=m2 (d7 ki adt OE OF)
lemma OH:U dp pd 6:=a3 (N (H (F acq))) uI
lemma OI:U dp pp 6:=a8 ady OH
lemma OJ:U dF pd 6:=a3 (N (O (E (F acq)))) uI
lemma OO:U dp pl 6:=fun hb=>(a3 (N (O (G (H acq)))) wX) (S8 hb (by decide) (le_refl 1))
lemma OR:U kO pl 7:=e0 (N (O (F (H acq)))) (I OO (I (a8 (O (O (F (H acq)))) OJ) a6)) (by decide +kernel)
lemma OW:a5 mN pp 9 []:=d5 (O (O (E (H acq)))) (I OI (I (a8 ady OJ) (I (a8 adz (a3 (N (E (F acq))) uI)) a6))) (by decide +kernel)
lemma OX:a5 mN pl 9 [ke]:=d5 (N (E (H acq))) (I OO (I (b8 3055 (d4 DB)) (I (b8 3055 (d4 Hf)) (I (a3 (N (G (H acq))) Fw) (I OR a6))))) (by decide +kernel)
lemma OY:a5 mN pd 9 [kg,ke]:=d5 (O (O (G (E acq)))) (I OH (I (a3 (N (F (H acq))) uH) (I N9 (I (a3 (O (O (H (H acq)))) uH) (I (a3 (N (O (H (H acq)))) uH) (I OJ a6)))))) (by decide +kernel)
lemma OV:U mN pd 9:=m2 (d7 ke (N (H (H acq))) OW (d7 kg adA OX OY))
lemma OZ:U fd oU 9:=a3 (N (O (G (E acq)))) OV
lemma O2:U bB pv 9:=e0 (O (O (F (E acq)))) (I (a3 (N (G (E acq))) LK) a6) (by decide +kernel)
lemma O5:U lr pb 3:=a3 (O (O (H (E acq)))) yH
lemma O9:a5 ec ph 10 []:=d5 adB (I uN a6) (by decide +kernel)
lemma Pa:a5 ec pC 10 [ki]:=d5 adC (I (a8 (N (E (G acn))) OZ) a6) (by decide +kernel)
lemma Pb:a5 ec pv 10 [kk,ki]:=d5 adB (I O2 a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Pc:a5 ec pb 10 [kl,kk,ki]:=d5 (N (E (E acq))) (I uJ (I uL (I (a3 (N (O (F (E acq)))) Df) (I (a3 (N (F (E acq))) zN) (I O5 (I JO (I (a3 (N (O (H (E acq)))) Fo) (I (a3 (N (H (E acq))) yH) (I (b8 4094 (d4 JY)) (I (b8 4094 (d4 KD)) (I (b8 4094 (d4 uF)) a6))))))))))) (by decide +kernel)
lemma O8:U ec pb 10:=m2 (d7 ki adt O9 (d7 kk adv Pa (d7 kl adq Pb Pc)))
lemma Pe:U n2 pb 8:=e0 (N (O (G (G acr)))) (I IA a6) (by decide +kernel)
lemma Pk:U dr o7 8:=a3 (N (O (H (G acr)))) uW
lemma Pm:U iB o7 3:=a3 (O (O (E (G acr)))) yH
lemma Pn:U mQ o7 9:=e0 (N (O (E (G acr)))) (I Pk (I (a3 (N (H (G acr))) uI) (I Pm a6))) (by decide +kernel)
lemma Pp:U 784001966 oW 10:=e0 (O (O (G (F acr)))) (I (a3 (N (E (G acr))) Pn) a6) (by decide +kernel)
lemma Pq:U ed oW 11:=e0 (N (O (G (F acr)))) (I Pp a6) (by decide +kernel)
lemma Pr:U kZ pw 10:=a3 (N (G (F acr))) LW
lemma Ps:U jT pf 4:=a3 (O (O (F (F acr)))) vd
lemma Pu:U mR pf 3:=e0 (N (F (F acr))) a6 (by decide +kernel)
lemma Pv:U lt pf 7:=e0 (O (O (H (F acr)))) (I Ps (I (a3 (N (O (F (F acr)))) uH) (I Pu a6))) (by decide +kernel)
lemma Px:U iq oW 7:=a3 (N (H (F acr))) xQ
lemma Pz:U bV pg 7:=a8 adD FA
lemma PA:U jU oW 3:=a3 (N (O (E (F acr)))) yH
lemma PB:U jU pg 3:=a8 adD PA
lemma PC:U cD pg 10:=e0 (N (E (F acr))) (I (a3 (N (O (H (F acr)))) Pv) (I (a8 adD Px) (I Pz (I PB a6)))) (by decide +kernel)
lemma PE:U ds oV 8:=e0 (N (O (G (H acr)))) (I Mh a6) (by decide +kernel)
lemma PF:U lw oW 8:=a3 (N (G (H acr))) PE
lemma PG:U bY o7 3:=a3 (O (O (F (H acr)))) yH
lemma PH:U my o7 8:=e0 (N (O (F (H acr)))) (I PG a6) (by decide +kernel)
lemma PI:U ir oW 8:=a3 (N (F (H acr))) PH
lemma PJ:U gf oV 9:=e0 (O (O (H (H acr)))) (I FB (I Mf a6)) (by decide +kernel)
lemma PQ:U 39738300736 oU 6:=e0 (N (O (G (E acr)))) a6 (by decide +kernel)
lemma PS:U oc oW 6:=a3 (N (G (E acr))) PQ
lemma PU:a5 aV pw 11 []:=d5 (N (O (F (E acr)))) (I Pr a6) (by decide +kernel)
lemma PV:a5 aV pg 11 [4032]:=d5 adE (I PC a6) (by decide +kernel)
lemma PW:a5 aV pH 11 [ke,4032]:=d5 (N (H (E acr))) (I (a3 (O (O (G (H acr)))) vJ) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma PX:a5 aV oW 11 [kf,ke,4032]:=d5 (O (O (E (E acr)))) (I Px (I Ej (I FA (I PF (I (b8 3583 (d4 FU)) (I PI (I (b8 3583 (d4 Gv)) (I (a3 (N (O (H (H acr)))) PJ) (I (a3 (N (H (H acr))) yH) (I (a3 (O (O (E (H acr)))) yH) (I (a3 (N (O (E (H acr)))) uO) (I (a3 (N (E (H acr))) uO) (I (a3 (O (O (G (E acr)))) xP) (I PS a6)))))))))))))) (by decide +kernel)
lemma PT:U aV oW 11:=m2 (d7 4032 (O (O (F (E acr)))) PU (d7 ke (N (F (E acr))) PV (d7 kf (N (O (H (E acr)))) PW PX)))
lemma PZ:U lx oW 6:=e0 (N (E (E acr))) a6 (by decide +kernel)
lemma P1:U og oW 8:=e0 (N (O (G (G acs)))) (I xQ (I PZ (I (b8 3583 (d4 (a3 (O (O (G (G acs)))) uD))) a6))) (by decide +kernel)
lemma P4:U ly oW 9:=e0 (N (O (F (G acs)))) (I P1 (I (a3 (O (O (F (G acs)))) yH) a6)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma P6:U aX oW 11:=e0 (N (F (G acs))) (I xE (I (a3 (N (O (E (E acr)))) vo) (I vo (I (a3 (N (G (G acs))) P1) (I P4 (I PS a6)))))) (by decide +kernel)
lemma P8:U fm oW 11:=e0 (O (O (H (G acs)))) (I (b8 3583 (d4 MZ)) a6) (by decide +kernel)
lemma Qb:U cG oW 9:=a3 (N (H (G acs))) yJ
lemma Qd:U bP o7 8:=e0 adF (I PG (I (a3 (O (O (E (G acs)))) yH) a6)) (by decide +kernel)
lemma Qg:U dC oW 8:=a3 (N (O (G (F acs)))) PH
lemma Qi:U 922975735 oU 10:=e0 (O (O (F (F acs)))) (I Lo a6) (by decide +kernel)
lemma Qj:U 1057226751 oU 11:=e0 (N (O (F (F acs)))) (I Qi a6) (by decide +kernel)
lemma Qn:U jV oU 10:=e0 (N (H (F acs))) (I (a3 (O (O (H (F acs)))) NO) (I (a3 (N (O (H (F acs)))) CS) a6)) (by decide +kernel)
lemma Qp:U ju pa 11:=e0 (N (O (E (F acs)))) (I (a3 (O (O (E (F acs)))) Qn) a6) (by decide +kernel)
lemma Qs:U fm pa 11:=e0 (N (O (G (H acs)))) (I (a3 (O (O (G (H acs)))) Qn) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Qw:U oj pa 10:=e0 (N (F (H acs))) (I (a3 (N (G (H acs))) Ia) (I (a3 (O (O (F (H acs)))) DU) (I (a3 (N (O (F (H acs)))) CS) (I Mx a6)))) (by decide +kernel)
lemma Qx:U ok pa 11:=e0 (O (O (H (H acs)))) (I Qw a6) (by decide +kernel)
lemma Qy:U ko oY 8:=e0 (N (O (H (H acs)))) (I (b8 3967 (d4 yn)) a6) (by decide +kernel)
lemma QB:U mW oU 10:=e0 (N (O (E (H acs)))) (I GE a6) (by decide +kernel)
lemma QE:U aX a4 10:=e0 (N (O (G (E acs)))) (I yp a6) (by decide +kernel)
lemma QJ:U 47983020844 pa 7:=e0 (O (O (H (E acs)))) (I (b8 4063 (d4 Ae)) a6) (by decide +kernel)
lemma QN:U oo oZ 10:=e0 (N (O (E (E acs)))) (I (a3 (O (O (E (E acs)))) wg) a6) (by decide +kernel)
lemma QO:U oq oZ 11:=e0 (N (E (E acs))) (I QN a6) (by decide +kernel)
lemma QQ:U 766958445 oZ 10:=e0 (N (O (G (G act)))) (I (a3 (O (O (G (G act)))) wg) a6) (by decide +kernel)
lemma QR:U os oZ 11:=e0 (N (G (G act))) (I QQ a6) (by decide +kernel)
lemma QS:U aX oX 11:=e0 (O (O (F (G act)))) (I (b8 4091 (d4 yp)) a6) (by decide +kernel)
lemma QU:U fh oZ 8:=a3 (N (O (F (G act)))) DU
lemma Rc:U c0 pd 9:=e0 (N (H (G act))) (I (a3 (N (O (H (G act)))) CS) a6) (by decide +kernel)
lemma Rd:U gw pd 9:=a3 (O (O (E (G act)))) Rc
lemma Re:U jW pd 10:=e0 (N (O (E (G act)))) (I Rd a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Rh:a5 lz oZ 11 []:=d5 (O (O (G (F act)))) (I HG (I QU (I (a8 adk JJ) (I (a3 (N (F (G act))) DU) (I (a8 adk wZ) (I HO (I (a8 adk De) (I (a8 adk (a3 (O (O (H (G act)))) HM)) a6)))))))) (by decide +kernel)
lemma Ri:a5 lz oX 11 [ki]:=d5 (N (O (G (F act)))) (I (a3 (N (E (G act))) Re) a6) (by decide +kernel)
lemma Rg:U lz oX 11:=m2 (d7 ki (N (F (E ack))) Rh Ri)
lemma Rl:U bP oX 8:=a3 (N (G (F act))) JP
lemma Ro:U kc pd 9:=e0 (N (O (F (F act)))) (I K4 (I (b8 3071 (d4 (a3 (O (O (F (F act)))) uE))) a6)) (by decide +kernel)
lemma Rv:U mX oZ 6:=a8 adk (a3 (N (H (F act))) HM)
set_option maxHeartbeats 0 in
lemma Rx:a5 kd oZ 11 []:=d5 (O (O (E (F act)))) (I (a8 adk OA) (I (a8 adk Rl) (I Fa (I (a8 adk (a3 (N (F (F act))) Ro)) (I (a8 adk (a3 (O (O (H (F act)))) HM)) (I (b8 4027 (d4 (a3 (N (O (H (F act)))) uE))) (I zV (I Rv a6)))))))) (by decide +kernel)
lemma Rw:U kd oZ 11:=m2 Rx
lemma RA:U lA pn 8:=e0 (N (E (F act))) a6 (by decide +kernel)
lemma RC:U 520222687 oZ 9:=e0 (N (O (G (H act)))) (I (a3 (O (O (G (H act)))) RA) a6) (by decide +kernel)
lemma RG:U 59056029175 pa 9:=e0 (N (O (F (H act)))) (I Mv (I JN (I (a3 (O (O (F (H act)))) HM) a6))) (by decide +kernel)
lemma RJ:U 494260253 oZ 8:=e0 (O (O (H (H act)))) a6 (by decide +kernel)
lemma RL:U 494262109 oZ 9:=e0 (N (H (H act))) (I (a3 (N (O (H (H act)))) RJ) a6) (by decide +kernel)
lemma RT:U mZ oY 9:=e0 (N (G (E act))) (I KZ (I (a3 (O (O (G (E act)))) xN) (I (a3 (N (O (G (E act)))) yH) a6))) (by decide +kernel)
lemma RV:U cD oV 10:=e0 (N (O (F (E act)))) (I (a3 (N (E (H act))) Lo) (I (a3 (O (O (F (E act)))) RT) a6)) (by decide +kernel)
lemma RW:U aV oV 11:=e0 adE (I RV a6) (by decide +kernel)
lemma RX:U dg oV 7:=a3 (N (F (E act))) FA
lemma Sc:U iu oV 6:=e0 (N (O (E (E act)))) a6 (by decide +kernel)
lemma Sd:U oy oV 6:=a3 (N (E (E act))) PZ
lemma Sf:U eo oV 8:=e0 (N (O (G (G acu)))) (I (a3 (O (O (E (E act)))) PZ) (I Sc (I Sd (I (a3 (O (O (G (G acu)))) PZ) a6)))) (by decide +kernel)
lemma Sg:U bP oV 8:=a3 (N (G (G acu))) Sf
set_option maxHeartbeats 0 in
lemma Sh:U bZ oV 10:=e0 (O (O (F (G acu)))) (I RX (I (a3 (O (O (H (E act)))) PH) (I (a3 (N (O (H (E act)))) PH) (I (a3 (N (H (E act))) Md) (I Sg a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Sj:U 503441310 oW 8:=e0 (N (F (G acu))) (I PA a6) (by decide +kernel)
lemma Sm:U kc oW 9:=e0 (N (H (G acu))) (I PI (I (a3 (N (O (H (G acu)))) PZ) a6)) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Sp:U kd oV 11:=e0 (N (E (G acu))) (I (a3 (N (O (F (G acu)))) Sh) (I (a3 (O (O (H (G acu)))) Sj) (I Sg (I (a3 (O (O (E (G acu)))) Sm) (I (a3 (N (O (E (G acu)))) Sm) a6))))) (by decide +kernel)
lemma Ss:U oz oV 8:=e0 (N (G (F acu))) (I RX (I (a3 (N (O (G (F acu)))) yH) a6)) (by decide +kernel)
lemma Sv:U 67612180542 oV 7:=e0 (N (F (F acu))) (I Sd a6) (by decide +kernel)
lemma Sx:U je oW 9:=e0 (N (O (H (F acu)))) (I Qg (I (a3 (O (O (F (F acu)))) yH) (I (a3 (N (O (F (F acu)))) yH) (I (a3 (O (O (H (F acu)))) Sv) a6)))) (by decide +kernel)
lemma SD:U oA oV 9:=e0 (N (O (G (H acu)))) (I Sg (I Sf (I (a3 (N (O (E (F acu)))) Sv) (I (a3 (N (E (F acu))) Sv) (I (a3 (O (O (G (H acu)))) Sv) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma SE:U iA oV 11:=e0 (N (G (H acu))) (I Sh (I (a3 (O (O (G (F acu)))) Sh) (I Ss (I (a3 (N (H (F acu))) Sx) (I (a3 (O (O (E (F acu)))) Sx) (I SD a6)))))) (by decide +kernel)
lemma SG:U 59055803895 pd 8:=e0 (N (O (F (H acu)))) (I (a3 (O (O (F (H acu)))) FX) a6) (by decide +kernel)
lemma SI:U ix o7 9:=e0 (O (O (H (H acu)))) (I Pk a6) (by decide +kernel)
lemma SN:U eh oV 10:=e0 (N (O (E (H acu)))) (I HW (I RX (I xK (I (a3 (N (H (H acu))) FA) (I (a3 (O (O (E (H acu)))) Sj) a6))))) (by decide +kernel)
lemma SQ:U nd oY 8:=e0 (N (O (G (E acu)))) (I (a3 (O (O (G (E acu)))) FA) a6) (by decide +kernel)
lemma ST:U hZ oV 10:=e0 (N (O (F (E acu)))) (I (a3 (O (O (F (E acu)))) yJ) a6) (by decide +kernel)
lemma Ta:U gm pe 6:=a3 (N (E (E acu))) uT
lemma Tb:U jt pe 10:=e0 (O (O (G (G acv)))) (I (a3 (N (H (E acu))) uT) (I (a3 (O (O (E (E acu)))) xQ) (I (a3 (N (O (E (E acu)))) FA) (I Ta a6)))) (by decide +kernel)
lemma Tc:U oB pe 11:=e0 (N (O (G (G acv)))) (I Tb a6) (by decide +kernel)
lemma Td:U oC pe 9:=e0 (N (G (G acv))) (I uW a6) (by decide +kernel)
lemma Te:U aX pe 11:=e0 (O (O (F (G acv)))) (I uX (I Td a6)) (by decide +kernel)
lemma Tg:U bZ pe 10:=e0 (N (F (G acv))) (I (a3 (N (O (F (G acv)))) Fg) a6) (by decide +kernel)
lemma Ti:U gn pe 11:=e0 (N (O (H (G acv)))) (I Tg (I (a3 (O (O (H (G acv)))) Fg) a6)) (by decide +kernel)
lemma Tj:U mK o7 8:=e0 (N (H (G acv))) (I MH a6) (by decide +kernel)
lemma To:U nd pd 9:=e0 (N (O (G (F acv)))) (I (a3 (O (O (G (F acv)))) DU) a6) (by decide +kernel)
lemma Tr:U iC o7 9:=e0 (N (O (F (F acv)))) (I PG (I Pm (I (a3 (O (O (F (F acv)))) xP) a6))) (by decide +kernel)
lemma Tu:U ng o7 9:=e0 (N (O (H (F acv)))) (I Pk a6) (by decide +kernel)
lemma Tw:U oD pe 10:=e0 (O (O (E (F acv)))) (I (a3 (N (H (F acv))) Tu) a6) (by decide +kernel)
lemma Ty:U iw oU 10:=e0 (N (E (F acv))) (I Lo (I (a3 (N (O (E (F acv)))) OV) a6)) (by decide +kernel)
lemma Tz:U gu oU 11:=e0 adx (I Ty a6) (by decide +kernel)
lemma TA:U ed oU 11:=e0 (O (O (G (H acv)))) (I Ty a6) (by decide +kernel)
lemma TB:U ej oU 3:=a3 (N (O (G (H acv)))) yH
lemma TC:U 340787200 oU 3:=a3 (N (G (H acv))) yH
lemma TD:U cC oU 3:=a3 (O (O (F (H acv)))) yH
lemma TE:U cD oU 9:=e0 (N (O (F (H acv)))) (I TB (I TC (I TD a6))) (by decide +kernel)
lemma TG:U c0 oU 8:=e0 (O (O (H (H acv)))) (I TB a6) (by decide +kernel)
lemma TH:U gw oU 8:=a3 (N (O (H (H acv)))) TG
lemma TJ:U kJ oX 7:=a3 (N (H (H acv))) vo
lemma TK:U 31625170973 oX 8:=e0 (O (O (E (H acv)))) (I TJ a6) (by decide +kernel)
lemma TN:U ej pk 3:=a8 adG TB
lemma TO:U cC oX 3:=a3 (O (O (G (E acv)))) yH
lemma TP:U cC pk 3:=a8 adH TO
lemma TQ:U eb pk 3:=a8 adH JI
lemma TR:U lC pf 4:=e0 (N (O (G (E acv)))) (I Pu a6) (by decide +kernel)
lemma TV:U j8 py 7:=a8 adI (a3 (N (O (F (E acv)))) FA)
lemma TZ:U j7 oU 3:=a3 (N (H (E acv))) yH
lemma Ub:U oF oU 9:=e0 (N (O (E (E acv)))) (I TH (I TD (I (b8 3839 (d4 (a3 adK zP))) a6))) (by decide +kernel)
lemma Ug:a5 aV pF 11 []:=d5 (O (O (F (G acw)))) (I IN a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Uh:a5 aV pk 11 [4032]:=d5 (N (F (G acw))) (I (a8 adG TE) (I (a8 adG TH) (I (a8 adH (a3 (N (O (E (H acv)))) TK)) (I (b8 3835 (d4 Gv)) (I TN (I TP (I TQ (I (a3 (N (G (E acv))) TR) a6)))))))) (by decide +kernel)
lemma Ui:a5 aV py 11 [ke,4032]:=d5 (N (O (H (G acw)))) (I (a8 adI Ta) (I TV (I (a3 (N (F (E acv))) FA) (I (a8 adJ (a3 (O (O (H (E acv)))) uO)) (I (a8 adJ TZ) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Uj:a5 aV oU 11 [kf,ke,4032]:=d5 (N (H (G acw))) (I TG (I (b8 3839 (d4 FU)) (I (b8 3839 (d4 F5)) (I TH (I (b8 3839 (d4 Gu)) (I (b8 3839 (d4 Gv)) (I Ub (I TZ (I TC (I (a3 (N (E (E acv))) yH) (I TD (I (b8 3839 (d4 (a3 (O (O (G (G acw)))) KG))) (I (b8 3839 (d4 (a3 adK zP))) (I (a3 (N (O (G (G acw)))) PQ) a6)))))))))))))) (by decide +kernel)
lemma Uf:U aV oU 11:=m2 (d7 4032 (N (G (G acw))) Ug (d7 ke (N (O (F (G acw)))) Uh (d7 kf (O (O (H (G acw)))) Ui Uj)))
abbrev Um:=v9 aH aA 2208 10 [] oG (k6 oG ex [pR,(mq,8)] oU)
abbrev Un:=Um.flatMap (fun s=>q0 oG aH aA 9 (true,s))
abbrev Uo:=Ch oG ex 49501315840 aH aA 9
set_option maxHeartbeats 0 in
lemma Up:Un.all (Uo)=true:=by decide +kernel
abbrev Uq:=t4 oG ex 49501315840 aH aA 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Um.all (Uq)=true:=Jj oG ex 49501315840 aH aA 7 Um (by decide +kernel) Up
lemma Ul:U oG oU 10:=e0 (N (O (E (G acw)))) (I xG (I (a3 (O (O (E (G acw)))) vo) a6)) Ur
lemma Ut:a5 aX oU 11 []:=d5 (N (E (G acw))) (I Ul a6) (by decide +kernel)
lemma Us:U aX oU 11:=m2 Ut
lemma Uu:U eh oU 10:=e0 (O (O (G (F acw)))) (I OZ (I NO a6)) (by decide +kernel)
lemma Uv:U oH oU 11:=e0 (N (O (G (F acw)))) (I Uu a6) (by decide +kernel)
lemma Ux:U ec oU 10:=e0 adC (I OZ a6) (by decide +kernel)
lemma Uz:U cN oU 9:=a3 (N (O (F (F acw)))) Oe
lemma UA:U gq oU 3:=a3 (N (F (F acw))) yH
lemma UD:U ly oU 9:=e0 (N (H (F acw))) (I (b8 3839 (d4 xV)) (I (b8 3839 (d4 (a3 (O (O (H (F acw)))) uE))) (I (a3 (N (O (H (F acw)))) PQ) a6))) (by decide +kernel)
lemma UF:U 14159232 oU 5:=e0 (N (O (E (F acw)))) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma US:a5 c0 pp 10 []:=d5 (N (H (H acw))) (I (a3 (N (F (H acw))) CO) (I (a8 ady (a3 (O (O (H (H acw)))) uI)) (I OI (I (a3 (N (O (H (H acw)))) uI) (I (a8 adz TO) a6))))) (by decide +kernel)
lemma UR:U c0 pp 10:=m2 US
lemma UT:U ds pL 10:=a3 (O (O (E (H acw)))) UR
lemma UX:U dt oX 9:=a3 (N (E (H acw))) Fg
lemma U3:U lD oX 8:=e0 (N (O (G (E acw)))) (I (a3 (O (O (G (E acw)))) F3) a6) (by decide +kernel)
lemma Va:U bO oX 6:=a3 (N (G (E acw))) uT
lemma Vf:U bG oX 6:=a3 (N (O (F (E acw)))) uT
lemma Vh:U dD oX 6:=a3 (N (F (E acw))) uI
lemma Vi:U cA oX 10:=e0 (O (O (H (E acw)))) (I HF (I Vh (I Va a6))) (by decide +kernel)
lemma Vk:U dd oX 9:=e0 (N (H (E acw))) (I JH (I Va (I Vh (I wZ a6)))) (by decide +kernel)
lemma Vl:U fa oX 10:=e0 (O (O (E (E acw)))) (I Vk a6) (by decide +kernel)
lemma Vq:U bP pC 8:=e0 adF (I (a3 (N (E (E acw))) yH) (I (a8 (O (O (G (G acx)))) IQ) a6)) (by decide +kernel)
lemma Vw:U fn oZ 10:=e0 (N (O (F (G acx)))) (I (a3 (N (O (E (E acw)))) Fg) (I QU (I (a3 (N (O (G (G acx)))) Vq) (I (a8 adk (a3 (N (G (G acx))) vo)) (I (a8 adk (a3 (O (O (F (G acx)))) vo)) a6))))) (by decide +kernel)
lemma Vx:U fn oX 10:=a3 (N (F (G acx))) Vw
lemma VF:U bY oX 3:=a3 (O (O (H (G acx)))) yH
lemma VJ:U fl oX 3:=a3 (N (H (G acx))) yH
lemma VL:U ds oX 9:=e0 (O (O (E (G acx)))) (I HF a6) (by decide +kernel)
lemma VM:U jf oW 5:=e0 (N (O (E (G acx)))) a6 (by decide +kernel)
lemma VS:a5 aK pL 12 []:=d5 (O (O (F (F acx)))) (I UT a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma VT:a5 aK pk 12 [kj]:=d5 (N (O (F (F acx)))) (I (a8 adG (a3 (N (O (E (H acw)))) NP)) (I (a8 adG Uz) (I (a8 adH UX) (I wY (I (a8 adH U3) (I (a8 adH Va) (I (a8 adG (a3 (O (O (F (E acw)))) yH)) (I TQ (I (a8 adG UA) (I TP (I (a8 adH Vf) (I TN a6)))))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma VU:a5 aK pg 12 [kk,kj]:=d5 (N (F (F acx))) (I (a8 adL Vi) (I (a8 adL Vl) (I (a8 adL Vx) (I (a8 adD Lr) (I (a8 adL UX) (I PB (I (a8 adD vn) (I (a8 adL Va) (I Pz (I (a8 adL Vf) (I (a8 adL F3) (I (a8 adL VF) (I (a8 adL (a3 (N (O (H (G acx)))) uO)) (I (a8 adL VJ) a6)))))))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma VV:a5 aK oX 12 [kl,kk,kj]:=d5 (O (O (H (F acx)))) (I Vl (I OB (I Vx (I VL (I JJ (I UX (I U3 (I VF (I wZ (I Va (I (a3 (N (E (G acx))) VM) (I VJ (I (a3 (O (O (G (F acx)))) yH) (I Vf (I (a3 (N (O (G (F acx)))) yH) (I (a3 (N (G (F acx))) yH) (I HZ a6))))))))))))))))) (by decide +kernel)
lemma VR:U aK oX 12:=m2 (d7 kj acT VS (d7 kk acU VT (d7 kl (N (G (H acd))) VU VV)))
lemma VY:U jW pc 10:=e0 (O (O (E (F acx)))) (I JK (I vi (I (a3 (N (H (F acx))) yH) (I vk a6)))) (by decide +kernel)
lemma V4:U gb oX 10:=e0 (O (O (F (H acx)))) (I JU (I (a3 (N (O (G (H acx)))) DU) (I Rl (I TJ (I (a3 (N (G (H acx))) vo) a6))))) (by decide +kernel)
lemma V7:U oJ pc 10:=e0 (O (O (H (H acx)))) (I vq a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma V8:U fm pc 12:=e0 (N (O (H (H acx)))) (I DG (I (a3 (N (O (H (F acx)))) JJ) (I DY (I (a3 (N (O (E (F acx)))) VY) (I (a3 (N (E (F acx))) vq) (I (a3 (O (O (G (H acx)))) Li) (I (a3 (N (O (F (H acx)))) V4) (I (a3 (N (F (H acx))) Ns) (I V7 (I (b8 4093 (d4 HD)) a6)))))))))) (by decide +kernel)
lemma Wa:U c0 pM 10:=a3 (N (H (H acx))) UR
lemma Wf:U 289738752 pl 4:=a3 (N (O (G (E acx)))) uH
lemma Wi:U lF pl 8:=e0 (N (O (F (E acx)))) (I (a3 (O (O (G (E acx)))) vd) (I Wf (I (a3 (N (G (E acx))) uO) (I (a3 (O (O (F (E acx)))) uT) a6)))) (by decide +kernel)
lemma Wm:U bB pB 10:=e0 (N (H (E acx))) (I (a3 (N (O (E (H acx)))) wX) (I (a3 (N (E (H acx))) wV) (I (a3 (N (F (E acx))) Wi) (I (a3 (O (O (H (E acx)))) uT) (I (a8 (N (O (H (E acx)))) MG) a6))))) (by decide +kernel)
lemma Wn:U cJ pl 10:=a3 (O (O (E (E acx)))) Wm
lemma Wo:U cD pd 10:=e0 (N (O (E (E acx)))) (I Rc a6) (by decide +kernel)
lemma Ws:U dc o7 9:=e0 (N (G (G acy))) (I (a3 (N (E (E acx))) uT) (I N8 (I (a3 (O (O (G (G acy)))) uI) (I (a3 (N (O (G (G acy)))) uT) a6)))) (by decide +kernel)
lemma Wu:U lE pd 10:=e0 (N (O (F (G acy)))) (I Ij (I (a3 (O (O (F (G acy)))) Ws) a6)) (by decide +kernel)
lemma Wv:U aU o7 6:=a3 (N (F (G acy))) uI
lemma Wy:U mY o7 10:=e0 (N (H (G acy))) (I N8 (I MG (I Wv (I (a3 (O (O (H (G acy)))) vo) (I (a3 (N (O (H (G acy)))) vo) a6))))) (by decide +kernel)
lemma WC:U bB o7 9:=e0 (O (O (G (F acy)))) (I N8 (I (a3 (N (E (G acy))) uT) (I MG (I Wv a6)))) (by decide +kernel)
lemma WF:U 788721711 o7 8:=e0 (O (O (F (F acy)))) (I (a3 (N (G (F acy))) F3) a6) (by decide +kernel)
lemma WP:a5 aV pM 12 []:=d5 (N (O (G (H acy)))) (I Wa a6) (by decide +kernel)
lemma WQ:a5 aV pp 12 [4032]:=d5 (N (G (H acy))) (I (a3 (O (O (E (H acx)))) UR) a6) (by decide +kernel)
lemma WR:a5 aV pl 12 [ke,4032]:=d5 (O (O (F (H acy)))) (I Wn a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma WS:a5 aV pd 12 [kg,ke,4032]:=d5 (N (O (F (H acy)))) (I Wo (I Wu (I (a3 (O (O (E (G acy)))) Wy) (I Rd (I (a3 (N (O (E (G acy)))) Ws) (I (a3 (N (O (G (F acy)))) WC) (I (a3 (N (O (F (F acy)))) WF) (I (a3 (N (F (F acy))) uT) (I Ik (I (a3 (O (O (H (F acy)))) yH) (I OH (I (a3 (N (O (H (F acy)))) uI) (I (a3 (N (H (F acy))) yH) (I (a3 (O (O (E (F acy)))) yH) (I (a3 (N (O (E (F acy)))) yH) (I (a3 (N (E (F acy))) uT) a6)))))))))))))))) (by decide +kernel)
lemma WO:U aV pd 12:=m2 (d7 4032 (O (O (G (H acy)))) WP (d7 ke (N (H (H acq))) WQ (d7 kg adA WR WS)))
lemma WX:U lt pp 6:=e0 (O (O (E (H acy)))) (I (b8 3067 (d4 (a3 (O (O (H (H acy)))) uD))) (I (a3 (N (O (H (H acy)))) wr) (I (a3 (N (H (H acy))) wr) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma W0:a5 cW ph 10 []:=d5 (N (E (H acy))) (I (a3 (N (F (H acy))) CO) (I zK (I zZ (I (b8 4030 (d4 Ng)) (I (a3 (N (O (E (H acy)))) WX) a6))))) (by decide +kernel)
lemma WZ:U cW ph 10:=m2 W0
set_option maxHeartbeats 0 in
lemma W7:U 511305630 pn 10:=e0 (O (O (F (E acy)))) (I (a8 adl KZ) (I (a8 adl (a3 (N (G (E acy))) vo)) (I RA a6))) (by decide +kernel)
lemma W9:U ed pn 12:=e0 (N (F (E acy))) (I (a3 (O (O (G (E acy)))) vQ) (I (a8 adl Nq) (I yE (I (a3 (N (O (G (E acy)))) vQ) (I W7 (I Lj (I (a8 (N (O (F (E acy)))) IA) a6))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Xe:U 732871403 pH 11:=e0 (N (O (E (E acy)))) (I (a3 (O (O (H (E acy)))) DM) (I (a8 (N (O (H (E acy)))) Qb) (I (a8 (O (O (E (E acy)))) (a3 (N (H (E acy))) uT)) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Xi:U gu py 12:=e0 (O (O (G (G acz)))) (I (a3 (N (E (E acy))) wX) (I (a8 adJ yK) (I (a8 adJ yJ) (I TV a6)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Xo:U bD o7 12:=e0 (O (O (H (G acz)))) (I Pk (I Ws (I (a3 (N (O (G (G acz)))) Ws) (I (a3 (N (G (G acz))) Ws) (I (a3 (O (O (F (G acz)))) WC) (I (a3 (N (O (F (G acz)))) WC) (I MG (I (a3 (N (F (G acz))) uT) a6)))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Xt:U bZ pl 11:=e0 (N (O (E (G acz)))) (I LY (I L0 (I (a3 (N (H (G acz))) FA) (I Wi (I Ma (I (a3 (O (O (E (G acz)))) Ma) (I Wf a6))))))) (by decide +kernel)
lemma Xz:U da pw 4:=a3 (N (O (F (F acz)))) vd
lemma XC:U oK pu 4:=e0 (N (O (H (F acz)))) a6 (by decide +kernel)
lemma XE:U bM pw 7:=e0 (O (O (E (F acz)))) (I (a3 (N (H (F acz))) XC) (I Xz a6)) (by decide +kernel)
lemma XF:U bJ pw 10:=e0 (N (O (E (F acz)))) (I Xz (I (a3 (N (F (F acz))) uI) (I (a3 (O (O (H (F acz)))) CO) (I XE a6)))) (by decide +kernel)
lemma XH:U b7 pu 9:=fun hb=>(a3 (N (E (F acz))) XF) (S8 hb (by decide) (le_refl 1))
lemma XL:U kG pf 4:=a3 (O (O (F (H acz)))) vd
lemma XQ:U 511182720 pf 8:=e0 (N (H (H acz))) (I XL (I (a3 (N (O (F (H acz)))) Pu) (I (a3 (N (F (H acz))) uH) (I (a3 (O (O (H (H acz)))) uH) (I wV (I (a3 (N (O (H (H acz)))) uT) a6)))))) (by decide +kernel)
lemma XT:a5 b7 (B 3038) 9 [kf]:=d5 (O (O (G (E acz)))) (I (a3 (N (O (G (H acz)))) CO) a6) (by decide +kernel)
lemma XU:a5 b7 (B 3023) 9 [63,kf]:=d5 (N (G (E acz))) (I (a8 (N (G (H acz))) Ma) a6) (by decide +kernel)
lemma XV:a5 b7 pD 9 [kg,63,kf]:=d5 (O (O (F (E acz)))) (I (a3 (O (O (E (H acz)))) XQ) a6) (by decide +kernel)
lemma XS:U b7 pD 9:=m2 (d7 kf (N (O (E (H acz)))) (n9 [] (a8 (O (O (G (H acz)))) XH)) (d7 63 (N (E (H acz))) XT (d7 kg (N (O (G (E acz)))) XU XV)))
set_option maxHeartbeats 0 in
lemma XZ:U bX pD 11:=e0 (N (O (H (E acz)))) (I (b8 3039 (d4 EA)) (I (a3 (O (O (F (F acz)))) wX) (I XS (I (a3 (N (O (F (E acz)))) vd) (I (a3 (N (F (E acz))) wX) (I (a3 (O (O (H (E acz)))) uH) a6)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma X8:U bZ ps 11:=e0 (N (O (F (G acA)))) (I (a3 (N (H (E acz))) wX) (I (a3 (O (O (E (E acz)))) uH) (I (a3 (N (O (E (E acz)))) uH) (I (a3 (N (E (E acz))) XQ) (I (a3 (O (O (G (G acA)))) Pv) (I (a3 (N (O (G (G acA)))) XQ) (I (a3 (N (G (G acA))) Pv) (I (a3 (O (O (F (G acA)))) uH) a6)))))))) (by decide +kernel)
lemma Ye:U 112320 pf 5:=e0 (N (O (E (G acA)))) (I (a3 (O (O (E (G acA)))) uH) a6) (by decide +kernel)
lemma Yg:U 124800 pf 5:=e0 (O (O (G (F acA)))) (I (a3 (N (E (G acA))) wV) a6) (by decide +kernel)
lemma Yi:U 238551936 pf 5:=e0 (N (G (F acA))) (I XL a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Yl:U cD pf 11:=e0 (N (F (F acA))) (I (a3 (O (O (H (G acA)))) vd) (I wX (I (a3 (N (O (H (G acA)))) wX) (I Pv (I (a3 (N (H (G acA))) Pv) (I XQ (I Ye (I Yg (I (a3 (N (O (G (F acA)))) Ye) (I TR (I Yi (I (a8 (N (O (F (F acA)))) (a3 (O (O (F (F acA)))) uH)) (I Ps a6))))))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Yo:U jV pk 11:=e0 (N (H (F acA))) (I (a3 (O (O (H (F acA)))) wX) (I wY (I (a3 (N (O (H (F acA)))) wX) (I TQ a6)))) (by decide +kernel)
lemma Ys:U cA pg 11:=e0 (O (O (G (H acA)))) (I (a3 (O (O (E (F acA)))) wX) (I (a3 (N (O (E (F acA)))) Wi) (I (a3 (N (E (F acA))) Wi) (I Pz (I PB a6))))) (by decide +kernel)
lemma YE:U 14110773 pu 6:=e0 (O (O (G (E acA)))) (I (a3 (N (E (H acA))) Fw) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma YF:U cP pu 10:=e0 (N (O (G (E acA)))) (I (a3 (N (O (F (H acA)))) CO) (I XC (I (a3 (N (F (H acA))) uH) (I (a3 (O (O (H (H acA)))) CO) (I (a3 (N (O (H (H acA)))) uH) (I (a3 (N (H (H acA))) uH) (I (a3 (O (O (E (H acA)))) uH) (I (a3 (N (O (E (H acA)))) uI) (I YE a6))))))))) (by decide +kernel)
lemma YK:a4.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true:=by decide +kernel
lemma YL:a4.Nodup:=by decide +kernel
lemma YM:a5 b6 ph 14 ph:=i7 YK YL (O (O (H (E acA)))) WZ
lemma YN:a5 b6 pn 14 pn:=i7 YK YL (N (O (H (E acA)))) W9
lemma YO:a5 b6 pC 14 pC:=i7 YK YL (N (H (E acA))) (a3 (N (F (E acA))) YF)
lemma YP:a5 b6 pv 14 pv:=i7 YK YL (O (O (E (E acA)))) (a3 (O (O (F (E acA)))) YF)
lemma YQ:a5 b6 (B 3070) 14 (B 3070):=i7 YK YL (N (O (E (E acA)))) (a3 (O (O (G (F acz)))) IN)
lemma YR:a5 b6 (B 2046) 14 (B 2046):=i7 YK YL (N (E (E acA))) (a8 (N (O (H (G acz)))) Xo)
abbrev YT:=k6 b6 h6 uo pb
abbrev YS:W g4:=[⟨0,BE 0x278e69259e7aa49258e38a28a28a1 (f9 YT),YT⟩]
abbrev YU:=YS.flatMap (fun s=>q0 b6 eu 0x20820820820820820820820820820 13 (true,s))
abbrev YV:=Ch b6 h6 et eu 0x20820820820820820820820820820 13
set_option maxHeartbeats 0 in
lemma YW:(YU.take 7).all (YV)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma YX:((YU.drop 7).take 3).all (YV)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma YY:(YU.drop 10).all (YV)=true:=by decide +kernel
lemma YZ:YU.all (YV)=true:=K7 YW (o8 YX YY)
abbrev Y0:=t4 b6 h6 et eu 0x20820820820820820820820820820 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y1:YS.all (Y0)=true:=Jj b6 h6 et eu 0x20820820820820820820820820820 11 YS (by decide +kernel) YZ
set_option maxHeartbeats 0 in
lemma Y2:a5 b6 pb 14 pb:=u0 (O (O (G (G acB)))) (I NV (I (a3 (O (O (H (H acp)))) Cq) (I (a3 (O (O (G (G acq)))) Oj) (I OD (I Lu (I (a3 (N (O (H (F acq)))) JE) (I O8 (I (a3 (O (O (G (G acr)))) O8) (I Pe (I Oi (I (a3 (N (G (G acr))) Gy) (I O5 (I (b8 4094 (d4 (a3 (O (O (F (G acr)))) uE))) (I (a3 (N (O (F (G acr)))) uI) (I (b8 4094 (d4 JX)) (I (a3 (N (F (G acr))) Gy) (I (b8 4094 (d4 (a3 (O (O (H (G acr)))) Gr))) (I NY (I uJ a6))))))))))))))))))) Y1
lemma Y3:a5 b6 po 14 po:=i7 YK YL (N (O (G (G acB)))) (a8 acL V8)
lemma Y4:a5 b6 pf 14 pf:=i7 YK YL (N (G (G acB))) Yl
lemma Y5:a5 b6 pF 14 pF:=i7 YK YL (O (O (F (G acB)))) IN
lemma Y6:a5 b6 pw 14 pw:=i7 YK YL (N (O (F (G acB)))) Pr
lemma Y7:a5 b6 pM 14 pM:=i7 YK YL (N (F (G acB))) Wa
lemma Y8:a5 b6 pt 14 pt:=i7 YK YL (O (O (H (G acB)))) (a8 ada Xo)
lemma Y9:a5 b6 pc 14 pc:=i7 YK YL (N (O (H (G acB)))) V8
abbrev Zb:=k6 b6 h6 up oZ
abbrev Za:W g4:=[⟨0,BE 0x9e79e79249e49238a28a28a2 (f9 Zb),Zb⟩]
abbrev Zc:=Za.flatMap (fun s=>q0 b6 eu oR 13 (true,s))
abbrev Zd:=Ch b6 h6 et eu oR 13
set_option maxHeartbeats 0 in
lemma Ze:Zc.all (Zd)=true:=by decide +kernel
abbrev Zf:=t4 b6 h6 et eu oR 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:Za.all (Zf)=true:=Jj b6 h6 et eu oR 11 Za (by decide +kernel) Ze
set_option maxHeartbeats 0 in
lemma Zh:a5 b6 oZ 14 oZ:=u0 (N (H (G acB))) (I QO (I QR (I (a8 adk QS) (I (a8 adk Rg) (I Rw (I (b8 4027 (d4 KW)) (I (a3 (N (O (E (F act)))) QN) (I (a8 ac7 Gz) (I RC (I (a8 ac7 (a3 (N (G (H act))) Gm)) (I (a8 adk (a3 (N (F (H act))) RG)) (I RL (I Rv (I (a8 adk (a3 (O (O (E (H act)))) HM)) (I HO (I (a8 ac7 (a3 (N (O (E (H act)))) Gm)) a6)))))))))))))))) Zg
lemma Zi:a5 b6 pL 14 pL:=i7 YK YL (O (E (G acB))) UT
lemma Zj:a5 b6 pk 14 pk:=i7 YK YL (N (E (G acB))) Yo
lemma Zk:a5 b6 pg 14 pg:=i7 YK YL (O (O (G (F acB)))) Ys
lemma Zl:a5 b6 pp 14 pp:=i7 YK YL (N (O (G (F acB)))) UR
lemma Zm:a5 b6 pE 14 pE:=i7 YK YL (N (G (F acB))) (a3 (N (G (E acA))) YF)
lemma Zn:a5 b6 oX 14 oX:=i7 YK YL (O (O (F (F acB)))) VR
lemma Zo:a5 b6 ps 14 ps:=i7 YK YL (N (O (F (F acB)))) X8
lemma Zp:a5 b6 (B 3959) 14 (B 3959):=i7 YK YL (N (F (F acB))) (a3 (N (F (G acA))) X8)
lemma Zq:a5 b6 py 14 py:=i7 YK YL (O (O (H (F acB)))) Xi
lemma Zr:a5 b6 pH 14 pH:=i7 YK YL (N (O (H (F acB)))) Xe
lemma Zs:a5 b6 pu 14 pu:=i7 YK YL (N (H (F acB))) YF
lemma Zt:a5 b6 (B 2039) 14 (B 2039):=i7 YK YL (O (E (F acB))) (a3 (N (G (H acA))) LW)
abbrev Zv:=k6 b6 h6 uq pe
abbrev Zu:W g4:=[⟨0,BE 0x239e49269e58a28a2 (f9 Zv),Zv⟩]
abbrev Zw:=Zu.flatMap (fun s=>q0 b6 eu no 13 (true,s))
abbrev Zx:=Ch b6 h6 et eu no 13
set_option maxHeartbeats 0 in
lemma Zy:(Zw.take 11).all (Zx)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zz:(Zw.drop 11).all (Zx)=true:=by decide +kernel
lemma ZA:Zw.all (Zx)=true:=K7 Zy Zz
abbrev ZB:=t4 b6 h6 et eu no 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ZC:Zu.all (ZB)=true:=Jj b6 h6 et eu no 11 Zu (by decide +kernel) ZA
set_option maxHeartbeats 0 in
lemma ZD:a5 b6 pe 14 pe:=u0 (N (E (F acB))) (I Tc (I (b8 4087 (d4 zA)) (I Te (I Ti (I (a3 (O (O (E (G acv)))) Tj) (I (a3 (N (O (E (G acv)))) uT) (I (a3 (N (E (G acv))) FA) (I (a3 (N (G (F acv))) To) (I (a3 (N (F (F acv))) Tr) (I (a3 (O (O (H (F acv)))) uT) (I Tw a6))))))))))) ZC
lemma ZE:a5 b6 pm 14 pm:=i7 YK YL (O (O (G (H acB)))) LR
lemma ZF:a5 b6 pr 14 pr:=i7 YK YL (N (O (G (H acB)))) LW
lemma ZG:a5 b6 pK 14 pK:=i7 YK YL (N (G (H acB))) LX
lemma ZH:a5 b6 pA 14 pA:=i7 YK YL (O (O (F (H acB)))) (a3 (N (E (G acz))) Xt)
lemma ZI:a5 b6 pl 14 pl:=i7 YK YL (N (O (F (H acB)))) Wn
lemma ZJ:a5 b6 pB 14 pB:=i7 YK YL (N (F (H acB))) Wm
set_option maxHeartbeats 0 in
lemma ZK:a5 b6 oV 14 oV:=u0 (O (O (H (H acB)))) (I (b8 4079 (d4 zA)) (I RW (I Sp (I SE (I (b8 4079 (d4 KW)) (I (a3 (N (F (H acu))) SG) (I (a3 (N (O (H (H acu)))) SI) (I (a3 (N (E (H acu))) SN) (I (a3 (N (G (E acu))) SQ) (I (a3 (N (F (E acu))) ST) (I (a3 (O (O (H (E acu)))) Md) (I (a3 (N (O (H (E acu)))) PH) a6)))))))))))) (by decide +kernel)
lemma ZL:a5 b6 pN 14 pN:=i7 YK YL (N (O (H (H acB)))) (a3 (N (G (F acz))) IN)
lemma ZM:a5 b6 px 14 px:=i7 YK YL (N (H (H acB))) (a3 (N (O (G (F acz)))) IN)
lemma ZN:a5 b6 pG 14 pG:=i7 YK YL (O (E (H acB))) (a3 (N (O (F (E acA)))) YF)
lemma ZO:a5 b6 (B 3551) 14 (B 3551):=i7 YK YL (N (E (H acB))) (a3 (O (O (F (H acA)))) LW)
lemma ZP:a5 b6 pD 14 pD:=i7 YK YL (O (O (G (E acB)))) XZ
lemma ZQ:a5 b6 pI 14 pI:=i7 YK YL (N (O (G (E acB)))) (a3 (N (O (G (H acA)))) LW)
abbrev ZS:=k6 b6 h6 ut pa
abbrev ZR:W g4:=[⟨0,BE 0x9aa9a69679ea8e78e3aa58a28a28a28a28a2 (f9 ZS),ZS⟩]
abbrev ZT:=ZR.flatMap (fun s=>q0 b6 eu 0x820820820820820820820820820820820820 13 (true,s))
abbrev ZU:=Ch b6 h6 et eu 0x820820820820820820820820820820820820 13
set_option maxHeartbeats 0 in
lemma ZV:(ZT.take 12).all (ZU)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ZW:(ZT.drop 12).all (ZU)=true:=by decide +kernel
lemma ZX:ZT.all (ZU)=true:=K7 ZV ZW
abbrev ZY:=t4 b6 h6 et eu 0x820820820820820820820820820820820820 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ZZ:ZR.all (ZY)=true:=Jj b6 h6 et eu 0x820820820820820820820820820820820820 11 ZR (by decide +kernel) ZX
set_option maxHeartbeats 0 in
lemma Z0:a5 b6 pa 14 pa:=u0 (N (G (E acB))) (I (a3 (N (F (F acs))) Qj) (I Ic (I (a3 (N (E (F acs))) Qp) (I Qs (I (b8 4063 (d4 KW)) (I Qx (I Mz (I (b8 4063 (d4 MX)) (I (b8 4063 (d4 MY)) (I (b8 4063 (d4 NI)) (I (a3 (N (H (H acs))) Qy) (I (a3 (O (O (E (H acs)))) yH) (I (a3 (N (E (H acs))) QB) (I (a3 (O (O (G (E acs)))) JS) (I Mt (I (b8 4063 (d4 QE)) (I (a3 (N (G (E acs))) yH) (I (b8 4063 (d4 (a3 (O (O (F (E acs)))) uE))) (I (a3 (N (O (F (E acs)))) uI) (I (b8 4063 (d4 (a3 (N (F (E acs))) FE))) (I (a3 (N (O (H (E acs)))) QJ) (I (a3 (N (H (E acs))) QJ) (I Mw (I (b8 4063 (d4 yL)) a6)))))))))))))))))))))))) ZZ
abbrev Z3:=k6 b6 h6 uu oT
abbrev Z1:W g4:=[⟨0,BE 0x278e38a39249239659a89e89ea9e7aa8aa59259e79aa964aa49659659659649248e38e38a1 (f9 Z3),Z3⟩]
abbrev Z4:=Z1.flatMap (fun s=>q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 13 (true,s))
abbrev Z5:=Ch b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 13
abbrev Z6:=Ch b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12
abbrev Z7:=(Z4.take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma Z8:Z7.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Z9:(Z4.take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 (Z4.take 1) (by decide +kernel) Z8
abbrev aaa:=((Z4.drop 1).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aab:(aaa.take 15).all (Z6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aac:(aaa.drop 15).all (Z6)=true:=by decide +kernel
lemma aad:aaa.all (Z6)=true:=K7 aab aac
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aae:((Z4.drop 1).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 1).take 1) (by decide +kernel) aad
abbrev aaf:=((Z4.drop 2).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aag:aaf.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aah:((Z4.drop 2).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 2).take 1) (by decide +kernel) aag
set_option maxHeartbeats 0 in
lemma aai:((Z4.drop 3).take 4).all (Z5)=true:=by decide +kernel
abbrev aaj:=((Z4.drop 7).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aak:(aaj.take 13).all (Z6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aal:(aaj.drop 13).all (Z6)=true:=by decide +kernel
lemma aam:aaj.all (Z6)=true:=K7 aak aal
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aan:((Z4.drop 7).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 7).take 1) (by decide +kernel) aam
abbrev aao:=((Z4.drop 8).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aap:(aao.take 26).all (Z6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaq:(aao.drop 26).all (Z6)=true:=by decide +kernel
lemma aar:aao.all (Z6)=true:=K7 aap aaq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aas:((Z4.drop 8).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 8).take 1) (by decide +kernel) aar
set_option maxHeartbeats 0 in
lemma aat:((Z4.drop 9).take 2).all (Z5)=true:=by decide +kernel
abbrev aau:=((Z4.drop 11).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aav:aau.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaw:((Z4.drop 11).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 11).take 1) (by decide +kernel) aav
set_option maxHeartbeats 0 in
lemma aax:((Z4.drop 12).take 1).all (Z5)=true:=by decide +kernel
abbrev aay:=((Z4.drop 13).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaz:(aay.take 16).all (Z6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaA:(aay.drop 16).all (Z6)=true:=by decide +kernel
lemma aaB:aay.all (Z6)=true:=K7 aaz aaA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaC:((Z4.drop 13).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 13).take 1) (by decide +kernel) aaB
abbrev aaD:=((Z4.drop 14).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaE:aaD.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaF:((Z4.drop 14).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 14).take 1) (by decide +kernel) aaE
abbrev aaG:=((Z4.drop 15).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaH:aaG.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaI:((Z4.drop 15).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 15).take 1) (by decide +kernel) aaH
set_option maxHeartbeats 0 in
lemma aaJ:((Z4.drop 16).take 3).all (Z5)=true:=by decide +kernel
abbrev aaK:=((Z4.drop 19).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaL:aaK.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaM:((Z4.drop 19).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 19).take 1) (by decide +kernel) aaL
set_option maxHeartbeats 0 in
lemma aaN:((Z4.drop 20).take 3).all (Z5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaO:((Z4.drop 23).take 3).all (Z5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaP:((Z4.drop 26).take 4).all (Z5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaQ:((Z4.drop 30).take 2).all (Z5)=true:=by decide +kernel
abbrev aaR:=((Z4.drop 32).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaS:aaR.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaT:((Z4.drop 32).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 32).take 1) (by decide +kernel) aaS
abbrev aaU:=((Z4.drop 33).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma aaV:aaU.all (Z6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aaW:((Z4.drop 33).take 1).all (Z5)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 10 ((Z4.drop 33).take 1) (by decide +kernel) aaV
set_option maxHeartbeats 0 in
lemma aaX:((Z4.drop 34).take 7).all (Z5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aaY:(Z4.drop 41).all (Z5)=true:=by decide +kernel
lemma aaZ:Z4.all (Z5)=true:=K7 Z9 (o8 aae (o8 aah (o8 aai (o8 aan (o8 aas (o8 aat (o8 aaw (o8 aax (o8 aaC (o8 aaF (o8 aaI (o8 aaJ (o8 aaM (o8 aaN (o8 aaO (o8 aaP (o8 aaQ (o8 aaT (o8 aaW (o8 aaX aaY))))))))))))))))))))
abbrev aa0:=t4 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa1:Z1.all (aa0)=true:=Jj b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820 11 Z1 (by decide +kernel) aaZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa2:a5 b6 oT 14 oT:=u0 (O (O (F (E acB)))) (I zH (I Cq (I (b8 4031 (d4 yp)) (I (a3 (N (O (H (G acg)))) C8) (I Dk (I (b8 4031 (d4 EH)) (I Ec (I (a3 (N (E (E ach))) EP) (I (a3 (O (O (G (G aci)))) EP) (I (a3 (N (G (G aci))) ES) (I (a3 (N (O (F (G aci)))) EU) (I EW (I (a3 (O (O (H (G aci)))) EW) (I (b8 4031 (d4 zJ)) (I wx (I (b8 4031 (d4 EY)) (I (b8 4031 (d4 (a3 adi FL))) (I (a3 (N (O (E (E aci)))) yH) (I (b8 4031 (d4 FL)) (I (b8 4031 (d4 FU)) (I (a3 (O (O (G (G acj)))) yH) (I wl (I (a3 (N (O (G (G acj)))) uE) (I Fi (I (b8 4031 (d4 Gg)) (I (b8 4031 (d4 Gh)) (I (b8 4031 (d4 yM)) (I (a3 (O (O (H (F acj)))) yH) (I (b8 4031 (d4 yP)) (I (b8 4031 (d4 (a3 (N (O (H (F acj)))) uz))) (I (a3 (N (H (F acj))) uE) (I Fq (I (a3 (O (O (E (F acj)))) yH) (I (a3 (N (E (F acj))) Gm) (I (b8 4031 (d4 yW)) (I zI (I (b8 4031 (d4 (a3 (N (O (G (H acj)))) Go))) (I (b8 4031 (d4 (a3 (N (O (F (H acj)))) Gr))) (I (a3 (N (F (H acj))) CS) (I Dc (I (b8 4031 (d4 Gx)) (I Gz (I Gy (I (a3 (N (O (F (E acj)))) GE) (I (b8 4031 (d4 GK)) (I GM (I (b8 4031 (d4 GO)) (I GP (I (a3 (N (G (G ack))) Fo) a6))))))))))))))))))))))))))))))))))))))))))))))))) aa1
abbrev aa4:=k6 b6 h6 uv oY
abbrev aa3:W g4:=[⟨0,BE 0x24a6aaa5aa58e98e59a28a28a28a28a2 (f9 aa4),aa4⟩]
abbrev aa5:=aa3.flatMap (fun s=>q0 b6 eu oS 13 (true,s))
abbrev aa6:=Ch b6 h6 et eu oS 13
set_option maxHeartbeats 0 in
lemma aa7:(aa5.take 14).all (aa6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aa8:(aa5.drop 14).all (aa6)=true:=by decide +kernel
lemma aa9:aa5.all (aa6)=true:=K7 aa7 aa8
abbrev aba:=t4 b6 h6 et eu oS 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abb:aa3.all (aba)=true:=Jj b6 h6 et eu oS 11 aa3 (by decide +kernel) aa9
set_option maxHeartbeats 0 in
lemma abc:a5 b6 oY 14 oY:=u0 (N (O (F (E acB)))) (I Np (I Nt (I Nu (I NF (I (b8 3967 (d4 If)) (I (b8 3967 (d4 MI)) (I (b8 3967 (d4 MX)) (I (b8 3967 (d4 MY)) (I (b8 3967 (d4 NI)) (I (a3 (N (F (F acp))) FA) (I (a3 (O (O (H (F acp)))) Nk) (I NM (I (a3 (O (O (E (F acp)))) vd) (I (a3 (O (O (G (H acp)))) NP) (I (b8 3967 (d4 Gv)) (I Nm (I (b8 3967 (d4 GN)) (I Ha (I (a3 (N (O (G (H acp)))) yH) (I (a3 (N (G (H acp))) uO) (I (a3 (N (O (F (H acp)))) NT) a6))))))))))))))))))))) abb
abbrev abe:=k6 b6 h6 uw oU
abbrev abd:W g4:=[⟨0,BE 0x9e9aaaa69aa8964aa48e49628a28a2 (f9 abe),abe⟩]
abbrev abf:=abd.flatMap (fun s=>q0 b6 eu 0x820820820820820820820820820820 13 (true,s))
abbrev abg:=Ch b6 h6 et eu 0x820820820820820820820820820820 13
set_option maxHeartbeats 0 in
lemma abh:abf.all (abg)=true:=by decide +kernel
abbrev abi:=t4 b6 h6 et eu 0x820820820820820820820820820820 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abj:abd.all (abi)=true:=Jj b6 h6 et eu 0x820820820820820820820820820820 11 abd (by decide +kernel) abh
set_option maxHeartbeats 0 in
lemma abk:a5 b6 oU 14 oU:=u0 (N (F (E acB))) (I Tz (I TA (I Uf (I Us (I Uv (I (a3 (N (G (F acw))) CS) (I EP (I (a3 (O (O (F (F acw)))) Ux) (I Uz (I UA (I (a3 (O (O (E (F acw)))) UD) (I TG (I (a3 (N (E (F acw))) UF) (I yI (I vd (I (a3 (O (O (G (H acw)))) vd) (I (a3 (N (O (G (H acw)))) yH) (I (a3 (N (G (H acw))) yH) (I (a3 (O (O (F (H acw)))) uH) (I (a3 (N (O (F (H acw)))) PQ) a6)))))))))))))))))))) abj
abbrev abm:=k6 b6 h6 ux oW
abbrev abl:W g4:=[⟨0,BE 0x24a659669a69659259a28a28a28a28a2 (f9 abm),abm⟩]
abbrev abn:=abl.flatMap (fun s=>q0 b6 eu oS 13 (true,s))
abbrev abo:=Ch b6 h6 et eu oS 13
set_option maxHeartbeats 0 in
lemma abp:abn.all (abo)=true:=by decide +kernel
abbrev abq:=t4 b6 h6 et eu oS 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abr:abl.all (abq)=true:=Jj b6 h6 et eu oS 11 abl (by decide +kernel) abp
set_option maxHeartbeats 0 in
lemma abs:a5 b6 oW 14 oW:=u0 (O (O (H (E acB)))) (I Pq (I PT (I P6 (I (b8 3583 (d4 JE)) (I P8 (I (b8 3583 (d4 KW)) (I (b8 3583 (d4 MI)) (I (b8 3583 (d4 MY)) (I (b8 3583 (d4 NI)) (I xQ (I (a3 (N (O (H (G acs)))) PH) (I Qb (I (a3 (N (E (G acs))) Qd) (I PF (I Px (I FA (I (a3 (O (O (G (F acs)))) xQ) (I Qg (I PI (I (a3 (N (G (F acs))) uO) (I Lr a6))))))))))))))))))))) abr
lemma abt:a5 b6 pd 14 pd:=i7 YK YL (N (O (H (E acB)))) WO
lemma abu:a5 b6 o7 14 o7:=i7 YK YL (N (H (E acB))) Xo
abbrev abw:=k6 b6 h6 uy a4
abbrev abv:W g4:=[⟨0,BE 0x269a8a28923965964a28a27969a289e8968965964a259a8a259659a8a25a28a289a59659659638e38e28a28a28a2 (f9 abw),abw⟩]
abbrev abx:=abv.flatMap (fun s=>q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13 (true,s))
abbrev aby:=Ch b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13
abbrev abz:=Ch b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12
abbrev abA:=(abx.take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma abB:(abA.take 34).all (abz)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abC:(abA.drop 34).all (abz)=true:=by decide +kernel
lemma abD:abA.all (abz)=true:=K7 abB abC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abE:(abx.take 1).all (aby)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 (abx.take 1) (by decide +kernel) abD
abbrev abF:=((abx.drop 1).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma abG:(abF.take 17).all (abz)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abH:(abF.drop 17).all (abz)=true:=by decide +kernel
lemma abI:abF.all (abz)=true:=K7 abG abH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abJ:((abx.drop 1).take 1).all (aby)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((abx.drop 1).take 1) (by decide +kernel) abI
set_option maxHeartbeats 0 in
lemma abK:((abx.drop 2).take 6).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abL:((abx.drop 8).take 3).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abM:((abx.drop 11).take 5).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abN:((abx.drop 16).take 3).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abO:((abx.drop 19).take 5).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abP:((abx.drop 24).take 4).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abQ:((abx.drop 28).take 6).all (aby)=true:=by decide +kernel
abbrev abR:=((abx.drop 34).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma abS:abR.all (abz)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abT:((abx.drop 34).take 1).all (aby)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((abx.drop 34).take 1) (by decide +kernel) abS
abbrev abU:=((abx.drop 35).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma abV:(abU.take 10).all (abz)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma abW:(abU.drop 10).all (abz)=true:=by decide +kernel
lemma abX:abU.all (abz)=true:=K7 abV abW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma abY:((abx.drop 35).take 1).all (aby)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((abx.drop 35).take 1) (by decide +kernel) abX
abbrev abZ:=((abx.drop 36).take 1).flatMap (q0 b6 eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxHeartbeats 0 in
lemma ab0:abZ.all (abz)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab1:((abx.drop 36).take 1).all (aby)=true:=K8 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((abx.drop 36).take 1) (by decide +kernel) ab0
set_option maxHeartbeats 0 in
lemma ab2:((abx.drop 37).take 9).all (aby)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ab3:(abx.drop 46).all (aby)=true:=by decide +kernel
lemma ab4:abx.all (aby)=true:=K7 abE (o8 abJ (o8 abK (o8 abL (o8 abM (o8 abN (o8 abO (o8 abP (o8 abQ (o8 abT (o8 abY (o8 ab1 (o8 ab2 ab3))))))))))))
abbrev ab5:=t4 b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab6:abv.all (ab5)=true:=Jj b6 h6 et eu 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11 abv (by decide +kernel) ab4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab7:a5 b6 (B 4095) 14 (B 4095):=u0 (O (E (E acB))) (I zA (I If (I JE (I KW (I MI (I MX (I MY (I yp (I I3 (I MZ (I Na (I yS (I zJ (I HH (I yM (I yT (I yU (I Ew (I Fh (I (a3 (N (E (H aco))) uC) (I J6 (I KD (I Nc (I Di (I yO (I yN (I F5 (I JV (I FU (I yP (I EA (I HD (I JX (I xJ (I KY (I JW (I GN (I Gg (I EB (I IF (I (a3 (N (O (G (E aco)))) vw) (I uF (I Kb (I DW (I (a3 (N (G (E aco))) uD) (I Gv (I Ng (I yV (I KA (I Hl (I (a3 (N (O (F (E aco)))) GI) (I IE (I GG (I GH (I GK (I GI (I (a3 (N (F (E aco))) vw) (I He (I Hf (I yL (I xI a6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ab6
abbrev ab8:List ℕ:=[4030,3966,3838,3582,3070,2046,4094,4029,3965,3837,3581,3069,2045,4093,4027,3963,3835,3579,3067,2043,4091,4023,3959,3831,3575,3063,2039,4087,4015,3951,3823,3567,3055,2031,4079,3999,3935,3807,3551,3039,2015,4063,4031,3967,3839,3583,3071,2047,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab9:(v9 eu 0 0 14 [] b6 (k6 b6 h6 [] a4)).all (fun s=>ab8.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aca:c5 b6 14:=hP (N (E (E acB))) YK ab9 (I YM (I YN (I YO (I YP (I YQ (I YR (I Y2 (I Y3 (I Y4 (I Y5 (I Y6 (I Y7 (I Y8 (I Y9 (I Zh (I Zi (I Zj (I Zk (I Zl (I Zm (I Zn (I Zo (I Zp (I Zq (I Zr (I Zs (I Zt (I ZD (I ZE (I ZF (I ZG (I ZH (I ZI (I ZJ (I ZK (I ZL (I ZM (I ZN (I ZO (I ZP (I ZQ (I Z0 (I aa2 (I abc (I abk (I abs (I abt (I abu (I ab7 a6)))))))))))))))))))))))))))))))))))))))))))))))))

abbrev adM:List (Nat×Nat):=[]
abbrev adN:Nat:=18123376800
lemma adO:adN≠0/\adN≠b6:=by decide +kernel
lemma adP:y0 (Lb.map (fun p=>(adN:ℕ).testBit (6*p.1.val+p.2.val)))=adN:=by decide +kernel
lemma adQ:m4 adM b6=b6:=by decide +kernel
lemma adR:m4 adM adN=h6&&&b6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma adS:(J8 b6).image (m4 adM)=J8 b6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ci g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(18123376800:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
 have hfin:g9 (N1 C.gates B1) C.output=adN:=by
  rw [← adP,g9,iS,List.map_map]
  congr 1;unfold B1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=S8 (nu2:=1) (iT adN C.gates hF adO.1 adO.2 12 B1 (J8 b6) Le kS hinv C.output hfin) hs (by rw [dS];exact hN)
 have moved:=Je adM b6 adN 14 1 (J8 b6) hb
 rw [adQ,adR,adS] at moved
 exact aca moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem adT (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (18123376800:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124954__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def adU:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,11]⟩,⟨.or,[1,9]⟩,⟨.and,[3,6]⟩,⟨.or,[12,13]⟩,⟨.or,[10,15]⟩,⟨.or,[0,13]⟩,⟨.or,[8,17]⟩,⟨.or,[2,12]⟩,⟨.and,[5,10]⟩,⟨.or,[14,20]⟩,⟨.or,[4,7]⟩,⟨.and,[16,22]⟩,⟨.and,[18,19]⟩,⟨.or,[23,24]⟩,⟨.or,[21,25]⟩],26⟩
theorem adV:PEqualNP.MetaComplexity.FanInTwo adU:=by
 intro g hg
 simp only [adU,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124954__k15_aux
open PEqualNP.Outside.V_meta_124954__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124954__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18123376800 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18123376800 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
 refine ⟨⟨adU, adV, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => adT C hb hrb hn hr⟩
 · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
   decide +kernel
 · unfold PEqualNP.NotBracket.notCount
   decide +kernel
 · decide +kernel
 · unfold PEqualNP.Represents.Represents
   decide +kernel
