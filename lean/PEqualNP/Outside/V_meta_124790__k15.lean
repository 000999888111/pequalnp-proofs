import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Cover and proof contributions: gbw and bose317.
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.V_meta_124790__k15_aux
open Bool renaming rec → AA, false_and → BD, or_eq_false_iff → BK, toNat_true → BL, or_false → BY, and_true → BZ, and_self → CA
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BC, and_zero → BQ, le_succ_of_le → BU, zero_or → BV, xor_assoc → BX, mul → CB, beq_refl → CC, pow → CD
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, getD_cons_zero → AZ, getD_cons_succ → BA, append_of_mem → BB, any_eq_false → BE, getElem?_eq_none → BF, mem_append_right → BG, mem_flatMap → BH, reverse_nil → BI, perm_middle → BJ, toFinset_cons → BS, mem_singleton → BT, getElem?_map → BW
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BM, notMem_empty → BN, empty_subset → BO, image_insert → BP, insert_comm → BR
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(true||b)=true:=Bool.true_or b
lemma ak(b:Bool):(false||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aq(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ar{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma au{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aw{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aF{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma aN{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma ba{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bb{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bc(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bd(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma be(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bf(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bg{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bh(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bj{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bk{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bl{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bm{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bn{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bo{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bp{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bq{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma br{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bs{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma bt{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bu{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bv{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bw{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma bx{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma bz{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ca{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma cb{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cc(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cd{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma ce(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cf(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cg(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma ch(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma ci{α:Type*}(l:List α):[]++l=l:=rfl
lemma cj{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma ck{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma cl(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cm{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cn{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma co{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cp{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cq{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cr{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cs{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma ct{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma cu{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cv{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cw{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ab α) (uop:α->ab α) (goal:α)
def i4:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>i4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i4 k (nu - 1) (insert z av))
def k7:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>k7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,k7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,k7 u (un - 1) (insert z d) av)
def U6 (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def m7 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,U6 bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def g1:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (m7 bop uop false s z s'/\g1 nu zs s') \/
   (0 < nu/\m7 bop uop true s z s'/\g1 (nu - 1) zs s')
variable {bop uop goal}
lemma E1 {k e d:ℕ} {o:ab α} (h:i4 bop uop goal k e o) (g:e<=d):i4 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma H7 {k n c nu2:ℕ} {f:ab α} (h:i4 bop uop goal k c f) (e:k<=n) (d:c<=nu2):i4 bop uop goal n nu2 f:=by
 have i:i4 bop uop goal k nu2 f:=E1 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma M9 {k nu:ℕ} {f e:ab α} (h:i4 bop uop goal k nu f) (c:f ⊆ e):i4 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bw z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bw z c)⟩)
lemma Af {u un:ℕ} {d j i:ab α} (h:k7 bop uop u un d j) (f:i ⊆ j):k7 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Iv {u un m f:ℕ} {d r:ab α} (p:k7 bop uop u un d r) (s:i4 bop uop goal m f r):i4 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using E1 (M9 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Ie {u un:ℕ} {c d:ab α} (h:k7 bop uop u un c d):k7 bop uop (u+1) un c d:=inl h
lemma Ii {u un:ℕ} {d g:ab α} (h:k7 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):k7 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bw z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Ij {u un:ℕ} {d m:ab α} (h:k7 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):k7 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bw z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Hy {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:k7 bop uop u un h s) (p:m7 bop uop e s z m):k7 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cj;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using Af (Ii o l q j i) (bw z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using Af (Ij o l i) (bw z d)
lemma Hz {d c:ℕ} {g:W α} {s:ab α} (h:g1 bop uop goal d g s) (i:d<=c):g1 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Iq {k nu:ℕ} {l:ab α} (h:i4 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,g1 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BU d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BU d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:=({a,b}:ab α) ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BM f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BU d,t,sub,Hz g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:={a} ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BM f] using g
lemma Hp {nu:ℕ} {j:W α} {s:ab α} (h:g1 bop uop goal nu j s):i4 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cu goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,M9 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,M9 m e⟩)
lemma n2 {nu:ℕ} {g:W α} {s:ab α} (h:g1 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a,b}:ab α) c;have o:=cm a {b};simp only[bv] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a}:ab α) c;simp only[bv,aF] at m ⊢;omega
lemma Sn (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:g1 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl | c
    . exact ⟨a,bo _ (by simp),f a w l i⟩
    . exact ⟨w,bn _ c,i⟩
lemma So (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:g1 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases aN.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Ak (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:g1 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=n2 f;rw[bm e] at l;have o:=bx ({a,b}:ab α) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases aN.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=n2 f;rw[bm e] at l;have o:=bx ({a}:ab α) c;simp only[bv,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def N1 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,U6 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j6:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (N1 bop uop false ls s z s'/\j6 nu z zs s') \/
   (0 < nu/\N1 bop uop true ls s z s'/\j6 (nu - 1) z zs s')
variable {bop uop goal}
lemma l5 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:j6 bop uop goal nu p j s):g1 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma Sv {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:j6 bop uop goal nu m i s) (l:s.card=i.length+1):j6 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=n2 (l5 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bx ({a,b}:ab ℕ) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=n2 (l5 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bx ({a}:ab ℕ) c;rw[j] at l;simp only[bv,aF] at t l;omega
lemma Tx {o m:aa} {s0 s1 f7:ab ℕ} {c j:ℕ} (h1:m7 bop uop o s0 c s1) (h2:m7 bop uop m s1 j f7) (b2:¬ N1 bop uop m c s1 j f7):(∃ d2 ⊆ s0,m7 bop uop o d2 c f7)\/(j < c/\∃ sm,m7 bop uop m s0 j sm/\m7 bop uop o sm c f7):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bz _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cp (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bz _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BM z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
 have d:r1=A2 ∪ Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2 ∪ Q):=by
   have:insert c r1=A2 ∪ insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[aN,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AM t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1 ∪ Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AN cj
   . intro t;exact i (l ▸ (AN (d ▸ cj)) t)
   . ext x;simp only[AX,aN];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BR]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases aN.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ cj)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BR]
def I6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\I6 xs ys)
 | _,_=>False
lemma Su (c:W ℕ) {e d:W ℕ} (h:I6 e d):I6 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma Um:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ I6 m h:=by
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
def o9 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (m7 bop uop false s0 z sm/\o9 bop uop un zs sm s) \/
   (0 < un/\m7 bop uop true s0 z sm/\o9 bop uop (un - 1) zs sm s)
lemma Tf {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:o9 bop uop d p f l) (s:o9 bop uop e q l j):o9 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma Ty {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:o9 bop uop un p f e) (g:m7 bop uop c e z d):o9 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply Tf h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma Sf {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:o9 bop uop d p f j) (r:g1 bop uop goal e q j):g1 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma Sq {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:o9 bop uop un p r s):k7 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   k7 bop uop u d f o->o9 bop uop c p o l ->
   k7 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Hy q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Hy q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma Sj:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),o9 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\o9 bop uop c L e d/\m7 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ci] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨false,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨true,0,e,by simp only[BL];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma Td {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ g1 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,g1 bop uop goal o ys l3)->¬ I6 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->o9 bop uop h m s0 s->g1 bop uop goal f l s->j6 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    m7 bop uop p s z2 c ->
    g1 bop uop goal i l c ->
    N1 bop uop p (m.getLastD 0) s z2 c /\
    j6 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:N1 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,f7,hz,hs,s1⟩;exact ⟨A,m0,f7,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      Sj d.reverse h z1 s0 s (hp ▸ b0)
     rcases Tx o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:k7 bop uop d.reverse.length e1 d3 l3 :=
        Af (Sq p0 a0) e4
       have a2:g1 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BL];omega,q,by simpa using e⟩⟩
       have l1:i4 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Hp a2
       have h0:i4 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        E1 (Iv k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Iq h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:g1 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:g1 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BL];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BL];omega,d1,by simpa using h1⟩⟩
       have e3:g1 bop uop goal o ys s0 :=
        Hz (Sf a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:I6 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact Su d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':o9 bop uop (h+p.toNat) (m++[z2]) s0 c:=Ty b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y false f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y true (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma Ir {k nu:ℕ} {g:ab ℕ} (h:i4 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,j6 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Iq h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,g1 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,g1 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ g1 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  Um t (fun xs=>∃ s ⊆ g,g1 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=Td y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma Wj {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma Wt {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma L9 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true :=
 Wj L f c e d
lemma p5 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=true) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true :=
 Wt L f s c e d
lemma q3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Wk {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma S2 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=br g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma Wr {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aw] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BB e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BB i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma g6 (a b:ℕ):land a b=a&&&b:=rfl
lemma g3 (a b:ℕ):lor a b=a|||b:=rfl
lemma q9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma k8 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma T5 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma n4 (x:ℕ):c5 x 0=x % 64:=by rw[T5];simp
lemma n3 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by rw[T5,T5,Nat.div_div_eq_div_mul,cf,cg]
lemma w4 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by unfold c5;apply ao;intro r;simp only[al,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma u7 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by unfold c5;apply ao;intro r;simp only[al,an,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ah:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 x l+c5 y l < 64)->x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using o);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using j);have h0:x % 64+y % 64 < 64:=by simpa[n4] using c 0 (AH L)
  have d:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l h=>by
   simpa[n3] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cf,cg]
    omega
  . cases l with
    | zero=>rw[n4,n4,n4,f]
    | succ l=>rw[n3,n3,n3,g];exact e l (ct h)
lemma m5:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 y l<=c5 x l)->x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using m);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using q);have h0:y % 64<=x % 64:=by simpa[n4] using g 0 (AH L)
  have c:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l e=>by
   simpa[n3] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cd (by simpa[cf,cg] using v);have hb':b/64 < 64^k:=cd (by simpa[cf,cg] using t);have hhd:b % 64<=a % 64:=by simpa[n4] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[n3] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[n4,n4,n4,f]
  | succ l=>rw[n3,n3,n3,j];exact d l (ct e)
def h5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*h5 L
def i8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*i8 K rest
lemma y5:∀ (L x:ℕ),x < 64^L->(x&&&h5 L=h5 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[h5]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using j)
  have d:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AP,AP];by_cases g:r < 6
       . simp only[g,decide_true,ai];rw[<- al,h]
       . simp[g]
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AQ,AQ,<- al,h]
   . rintro ⟨o,q⟩;apply ao;intro r;by_cases g:r < 6
     . have c:(64:ℕ)=2^6:=by decide
       have f:=congrArg (fun n=>n.testBit r) o;rw[al,c,AP,AP] at f;simp only[g,decide_true,ai] at f;rw[al];exact f
     . have c:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have f:=congrArg (fun n=>n.testBit (r - 6)) q;rw[al,c,AQ,AQ] at f;rw[hr',al];exact f
  rw[d];unfold h5;have t:(32+64*h5 L) % 64=32:=by omega
  have y:(32+64*h5 L)/64=h5 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[n4];exact z
    | succ l=>rw[n3];exact m l (ct p)
  . intro h;exact ⟨by simpa[n4] using h 0 (AH L),
     fun l p=>by simpa[n3] using h (l+1) (AY p)⟩
lemma S6 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):i8 K c < 64^c.length/\∀ l < c.length,c5 (i8 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[i8],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (ca _ m));have i:32+K - p.2 < 64:=by omega
  unfold i8;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,cf,cg];omega
  . cases l with
    | zero=>rw[n4];simp only[AZ];omega
    | succ l =>
     rw[n3];have f:((32+K - p.2)+64*i8 K d)/64=i8 K d:=by omega
     rw[f];simpa[BA] using e l (ct h)
lemma r7 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Bz {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma T7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Uv {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Tl {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Tz {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Uw {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Uz {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma p7 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def n8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n8 n
lemma Ho (L l:ℕ) (e:l < L):c5 (n8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold n8;cases l with
  | zero=>rw[n4];omega
  | succ l =>
   rw[n3];have c:(1+64*n8 L)/64=n8 L:=by omega
   rw[c];exact d l (ct e)
lemma Si (L:ℕ):h5 L=32*n8 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold h5 n8;rw[c];omega
lemma Tr (L:ℕ):shiftRight (h5 L) 5=n8 L:=by
 change (h5 L)>>>5=n8 L;rw[Nat.shiftRight_eq_div_pow,Si];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Js (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by unfold c5;apply ao;intro r;simp only[al,aq,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Tm:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using e);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using d);have h0:x % 64=y % 64:=by simpa[n4] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[n3] using c (l+1) (AY h))
  omega
lemma Va {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Vl {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma S9 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cd (by simpa[cf,cg] using e);have hy':y/2 < 2^k:=cd (by simpa[cf,cg] using d);have hih:=g (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,an]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,al,aq,an]
   have f:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[f,f,f,an,al,aq,an];cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have c:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=i (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) c)
  (lt_of_le_of_lt (le_max_right a b) c)
 omega
lemma G8 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact S9 (a&&&b) a
lemma Al (a b:ℕ):a&&&b<=b:=by rw[bf];exact G8 b a
lemma Bq {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact S9 a b
end BitPacked
section MaskOps
def d7 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def e6 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g9 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Wm (M a b:ℕ):d7 M a b=d7 M b a:=by simp[d7,bf,bd,Finset.pair_comm]
lemma y8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma C0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H6 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma N2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ik {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:g9 c o (a&&&c)) (p:g9 c o (b&&&c)) (q:z ∈ d7 M a b):g9 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ d7 c t s):=by
 simp only[d7,ba,aN,bb] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[y8] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bf,y8];simpa[ce] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,be,ce];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,ce];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
     . rw[C0] at l f ⊢;rcases r with j | i | e
       . left;rw[j,BV];exact p
       . rw[i,bd,N2 (by rw[be,ce])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,cl];exact inr (inr e)
         . rw[g,N2 (by rw[be,ce])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
lemma Il {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:g9 c h (a&&&c)) (i:z ∈ e6 M a):g9 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ e6 c o):=by
 simp only[e6,ba,bb] at i;rcases i with ⟨rfl,_⟩;rw[H6 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,ba.mpr ⟨cu _,l,j⟩⟩
def f5 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma y7 (c w:ℕ):f5 c w=true<->(w&&&c=0\/w&&&c=c):=by unfold f5;simp
lemma Bg {d x y:ℕ} {c:ab ℕ} (h:g9 d c y):g9 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma S4 {c a b z:ℕ} {h:ab ℕ} (d:f5 c a=true) (e:g9 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):g9 c h (z&&&c):=by
 rcases (y7 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[y8,g];exact inl (by simp)
 . rw[C0,g,BV];exact e
 . rw[y8,f,bf,be,ce];exact e
 . rw[C0,f,bd,N2 (by rw[be,ce])];exact inr (inl rfl)
lemma Ad {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),g1 (d7 M) (e6 M) f nu zs s->(∀ w ∈ s,g9 d t (w&&&d))->∃ m,m+(s.filter (fun w=>f5 d w=true)).card<=zs.length/\i4 (d7 d) (e6 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:f5 d f=false:=by cases h:f5 d f;rfl;exact ((y7 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>f5 d w=true)=∅:=by ext x;simp only[ba,bb,BN,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cu _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,g9 d t (w&&&d))->∀ w ∈ insert z c,g9 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (aN.mp hw).elim (fun he=>he ▸ inr (inr (bz _ _))) (fun k1=>Bg (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g9 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>f5 d w=true)).card <= (c.filter (fun w=>f5 d w=true)).card+(if f5 d a=true then 1 else 0)+(if f5 d b=true then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bx (({a,b}:ab ℕ).filter (fun w=>f5 d w=true)) (c.filter (fun w=>f5 d w=true))
     have k2:(({a,b}:ab ℕ).filter (fun w=>f5 d w=true)).card <= (if f5 d a=true then 1 else 0)+(if f5 d b=true then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cm _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>f5 d w=true)).card=(c.filter (fun w=>f5 d w=true)).card+(if f5 d z=true then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[d7] using (ba.mp hz).1
    have v:f5 d a=true->f5 d b=true->f5 d z=true:=fun j l=>by
     rw[y7] at j l ⊢;rcases d3 with rfl | rfl
     . rw[y8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[C0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:f5 d a=true\/f5 d b=true\/f5 d z=true
    . have i:g9 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact S4 j a1 d3
       . exact S4 l o (d3.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd])))
       . exact ((y7 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:f5 d a<;>cases l:f5 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cw.mpr j,cw.mpr l,cw.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ik t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g9 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bb.mp (ba.mp hz).1
    have q:f5 d z=f5 d a:=by
     rw[e3,Bool.eq_iff_iff,y7,y7,H6 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BX] using congrArg (d^^^·) h0;left;simpa[<- BX] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>f5 d w=true)).card <= (c.filter (fun w=>f5 d w=true)).card+(if f5 d a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bx (if f5 d a=true then {a} else ∅) (c.filter (fun w=>f5 d w=true));split_ifs at hu ⊢<;>simp only[bv,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>f5 d w=true)).card=(c.filter (fun w=>f5 d w=true)).card+(if f5 d a=true then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    by_cases j:f5 d a=true
    . have i:g9 d t (z&&&d):=((y7 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,E1 r (by omega)⟩
    . rcases Il c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,E1 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def v6:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*v6 l
lemma Bm (l:W aa) (i:ℕ):(v6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[v6]
 | cons b l c =>
  cases i with
  | zero=>simp only[v6,Nat.testBit_zero,AZ];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BA,<- c i];congr 1;simp only[v6];cases b
   . simp
   . simp;omega
lemma W2 (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def o6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def o5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma oQ (c:W (ℕ×ℕ)) (w:ℕ):o6 c w=v6 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (o6 e w))) (CB 2 (o6 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[W2,f,bq,v6];cases w.testBit d.1<;>simp
lemma oP (c:W (ℕ×ℕ)) (w:ℕ):o5 c w=v6 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (o5 e w))) (CB 2 (o5 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[W2,f,bq,v6];cases w.testBit d.2<;>simp
lemma Jg {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r false=if h:r < l.length then f l[r] else false:=by simp only[cn,BW];by_cases h:r < l.length<;>simp[h]
lemma p9 (c:W (ℕ×ℕ)) (w r:ℕ):(o6 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else false:=by rw[oQ,Bm,Jg]
lemma p8 (c:W (ℕ×ℕ)) (w r:ℕ):(o5 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else false:=by rw[oP,Bm,Jg]
lemma Xa (c:W (ℕ×ℕ)) (a b:ℕ):o6 c (a&&&b)=o6 c a&&&o6 c b:=by apply ao;intro r;rw[al,p9,p9,p9];split_ifs<;>simp
lemma Xw (c:W (ℕ×ℕ)) (a b:ℕ):o6 c (a|||b)=o6 c a|||o6 c b:=by apply ao;intro r;rw[an,p9,p9,p9];split_ifs<;>simp
lemma Wy (c:W (ℕ×ℕ)) (a b:ℕ):o5 c (a&&&b)=o5 c a&&&o5 c b:=by apply ao;intro r;rw[al,p8,p8,p8];split_ifs<;>simp
lemma Xj (c:W (ℕ×ℕ)) (a b:ℕ):o5 c (a|||b)=o5 c a|||o5 c b:=by apply ao;intro r;rw[an,p8,p8,p8];split_ifs<;>simp
lemma Xb {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=true) (a:ℕ):o6 c (M^^^a)=(2^c.length - 1)^^^o6 c a:=by
 apply ao;intro r;rw[aq,ap,p9,p9];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
lemma Wz {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=true) (a:ℕ):o5 c (M^^^a)=(2^c.length - 1)^^^o5 c a:=by
 apply ao;intro r;rw[aq,ap,p8,p8];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
def N8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bs (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def q6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bs (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bs (p,q)).map fun q=>(p,q))
lemma Aq (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ q6 M c d<->g ∈ N8 M c d:=by
 simp only[q6,N8,bg,BH,ar,bs];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Bs (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Bb (M c:ℕ) (e:W ℕ):∀ f ∈ q6 M c e,M.testBit f.1=true/\c.testBit f.1=true/\M.testBit f.2=true/\c.testBit f.2=false:=by intro f d;rw[Aq] at d;simp only[N8,BH,ar,bs,af,cc] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure f9 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive Z where
 | nil:Z
 | cons:H->ℕ->ℕ->ℕ->ℕ->Z->Z
section FastEval
lemma f8 {α}(a b:α):(if True then a else b)=a:=rfl
lemma h9 {α}(a b:α):(if false=true then a else b)=b:=rfl
def R6 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Cv {α:Type}(n:ℕ)(f:ℕ->α):R6 n f=f n:=rfl
lemma f3 (x y:aa):AA y true x=(x||y):=by cases x<;>rfl
lemma Xi (x y:aa):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Bc {c t:aa}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma Vb {c t:aa}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def i9 (a b c d:ℕ):aa:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def A0 (a b c:ℕ):aa:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma Xc (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):i9 c a b s=true:=by unfold i9;simp only[k8];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Wq (c a s:ℕ)(h:c=0\/c=a\/c < s):A0 c a s=true:=by unfold A0;simp only[k8];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma T9 (c a b s:ℕ):i9 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold i9;simp only[k8];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,h9];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,h9];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,h9];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def d6 (b:aa)(a:H):ℕ:=AA a.s0 a.s1 b
def a9 (c:aa)(b:W H):ℕ:=AG 0 (fun d _ a=>lor (d6 c d) a) b
lemma C2 (d:aa):a9 d []=0:=rfl
lemma p3 (d:aa)(w:H)(c:W H):a9 d (w::c)=(d6 d w)|||a9 d c:=rfl
lemma w5 (d:aa)(c e:W H):a9 d (c++e)=a9 d c|||a9 d e:=by induction c with | nil=>simp[C2] | cons x xs f=>simp[p3,f,bc]
lemma N0 (d:aa)(l:W H):a9 d l.reverse=a9 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,w5,c,p3,p3,C2,cl,bd]
lemma j8 (d:aa)(c:W H)(r:ℕ):(a9 d c).testBit r=c.any (fun w=>(d6 d w).testBit r):=by induction c with | nil=>simp[C2] | cons w c e=>simp[p3,e]
def a6 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def c4 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
def J0 (a:aa):W H->W ℕ | []=>[] | _::tl=>let d:=J0 a tl;match tl,d with | [],_=>[0] | w2::_,f7::_=>lor (d6 a w2) f7::d | _,[]=>[0]
lemma Vq (d:aa):∀ c:W H,J0 d c=match c with | []=>[] | _::e=>a9 d e::J0 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold J0};simp only[f];rfl}}
lemma j2 (c:W H):a6 c=a9 false c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (a6 c)=lor w.s0 (a9 false c);rw[d]
lemma I2 (c:W H):c4 c=a9 true c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (c4 c)=lor w.s1 (a9 true c);rw[d]
def g4:W H->ℕ | []=>0 | w::tl=>lor w.tt (g4 tl)
lemma M0 {w:H}{c:W H}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(g4 c).testBit r=true:=by induction c with | nil=>cases e | cons x tl f =>{simp only[g4,g3,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Iz {w:H}{e:W H}(d:w ∈ e):w.tt<=g4 e :=
 Bq (fun _ c=>M0 d c)
lemma Ub {x:ℕ}{w:H}{f:W H}(e:w ∈ f):lor x w.tt<=lor x (g4 f) :=
 Bq fun r h=>by
  simp only[g3,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (M0 e d)
lemma Uc {a b:H}{g:W H}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=g4 g :=
 Bq fun r h=>by
  simp only[g3,an,ad] at h
  rcases h with f | e
  . exact M0 d f
  . exact M0 c e
def d9:W H->ℕ | []=>0 | w::tl=>w.s1|||d9 tl
def b9:W H->ℕ | []=>0 | w::tl=>(w.s1&&&d9 tl)|||b9 tl
lemma T2 (c d:W H):d9 (c++d)=d9 c|||d9 d:=by induction c with | nil=>simp[d9] | cons w tl e=>simp[d9,e,bc]
lemma Bl (d c:W H):b9 (d++c)=(d9 d&&&d9 c)|||b9 d|||b9 c:=by induction d with | nil=>simp[d9,b9] | cons w e f=>simp only[cb,b9,d9,T2,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 e).testBit r<;>cases (b9 c).testBit r<;>rfl
lemma Bf (l:W H):d9 l.reverse=d9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,T2,c];simp[d9,bd]
lemma w3 (c:W H):d9 c=c4 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||d9 d=lor w.s1 (c4 d);rw[e];rfl
lemma Jm (l:W H):b9 l.reverse=b9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Bl,Bf,c];simp only[d9,b9,cl,BQ];rw[bf,bd]
lemma Bj (c:W H)(r:ℕ):(d9 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[d9] | cons w tl d=>simp[d9,d]
lemma G7 (i:W H)(r:ℕ):(b9 i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[b9,an,al,BK,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Bj,bp];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Bj,bp];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def t6 (d:W H)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma y9 (c:W H):∀ s d k,t6 c s d k=k (s|||d9 c) (d|||(s&&&d9 c)|||b9 c):=by induction c with | nil=>intro s d k;simp[t6,d9,b9] | cons w e f =>{intro s d k;change t6 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[d9,g3,bc]};{simp only[d9,b9,g3,g6];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>rfl}}
def h8 (a:ℕ)(b:H):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def w8 (a:ℕ)(b:H):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def j4 (d:ℕ):W H->ℕ | []=>0 | w::tl=>w8 d w|||j4 d tl
lemma Iy (c:ℕ)(d e:W H):j4 c (d++e)=j4 c d|||j4 c e:=by induction d with | nil=>simp[j4] | cons w tl f=>simp[j4,f,bc]
lemma Ua (c:ℕ)(l:W H):j4 c l.reverse=j4 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Iy,d];simp[j4,bd]
lemma Ug (c:ℕ)(d:W H)(r:ℕ):(j4 c d).testBit r=d.any (fun w=>(w8 c w).testBit r):=by induction d with | nil=>simp[j4] | cons w tl e=>simp[j4,e]
def j3 (b:ℕ)(e:W H)(a:ℕ)(f:ℕ->aa):aa:=AG f (fun d _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Bk (c:ℕ)(e:W H):∀ d k,j3 c e d k=(e.all (h8 c)&&k (d|||j4 c e)):=by induction e with | nil=>intro d k;simp[j3,j4] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (j3 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (j3 c f (lor d w.a0) k) (j3 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[k8,g,all_cons,h8,w8,j4,g3,bc];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def i1 (a:ℕ)(c:W H):aa:=t6 c 0 0 fun _ e=>let b:=xor a e;j3 b c 0 fun d=>beq d a
lemma H9 (c:ℕ)(d:W H):i1 c d=(d.all (h8 (c^^^b9 d))&&beq (j4 (c^^^b9 d) d) c):=by unfold i1;rw[y9,Bk];simp
def t7 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) true (beq (lor f d) b)) true (beq (lor e c) b)) true (beq (lor e d) b)
def b6 (c b a:W H):W H:=c.reverse++(b.reverse++a)
def F7 (d:ℕ)(b:W H):aa:=AG false (fun c _ a=>AA a true (beq d c.tt)) b
lemma U4 (z:ℕ)(c:W H):F7 z c=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (F7 z d) true (beq z x.tt)=_;rw[k8,e,bq,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def q4 (a b:ℕ)(c:W H):aa:=AA (AA (AA true false (F7 b c)) false (beq b a)) false (beq b 0)
def E4 (b:ℕ)(a:W H):aa:=AA (AA true false (F7 b a)) false (beq b 0)
def E8 (a c:ℕ)(b:W H):aa:=AA (AA true false (F7 c b)) false (beq c a)
lemma Jh {c z:ℕ}{d:W H}(g:z≠0)(f:z≠c)(e:z ∉ d.map H.tt):q4 c z d=true:=by unfold q4;simp only[k8,U4];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map H.tt).contains z=false:=by{cases h:(d.map H.tt).contains z;{rfl};{exact absurd (bl.mp h) e}};simp only[l,j,i,h9]
lemma Sr {c z:ℕ}{d:W H}(h:q4 c z d=true):E4 z d=true:=by unfold q4 at h;unfold E4;simp only[k8] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:F7 z d<;>simp_all
lemma Ta {c z:ℕ}{d:W H}(h:q4 c z d=true):E8 c z d=true:=by unfold q4 at h;unfold E8;simp only[k8] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:F7 z d<;>simp_all
def Ea (c a:W H)(d:W H->aa):aa:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma Xx (d:W H):∀ c k,Ea d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Ea d (x::c) k=_;rw[e];simp
def k4 (a:ℕ)(b:W H):aa:=AG false (fun c d _=>AG (beq c.tt a) (fun _ _ _=>false) d) b
lemma E6 (c:ℕ)(d:W H):k4 c d=(d.map H.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[k4];rfl | cons _ _=>simp[k4]}
def u9 (d:aa)(a b:ℕ)(f:W H):aa:=AG false (fun c h _=>AG (AA (AA false (beq c.tt b) d) true (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) true (beq (land c.tt g.tt) a)) (fun _ _ _=>false) e) h) f
def q7 (k:aa)(g a b:ℕ)(n:W H):aa:=AG false (fun d o _=>AG (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _=>false) m) l) o) n
def W3 (b:W H):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma x5 (c:W H):W3 c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change W3 _+1=_+1;rw[d]
def o3 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def o4 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def O:W H->Z | []=>.nil | w::tl=>.cons w (c4 tl) (a6 tl) (b9 tl) (lor w.tt (g4 tl)) (O tl)
def Bw (b:Z):W H:=Z.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Iw (c:W H):Bw (O c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Bw (O d)=w::d;rw[e]
def U1 (h:W H)(b c a f:ℕ)(d:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Cn (b:W H)(c:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Ea b [] fun a=>U1 a 0 0 0 0 .nil c
def z3 (j:ℕ)(h:W H)(b c a f:ℕ)(e:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) false (beq j d.tt)) h b c a f e
def O8 (a:ℕ)(c:Z):aa:=Z.rec false (fun e _ _ _ d _ b=>AA false (AA b true (beq a e.tt)) (beq (land a d) a)) c
def M5 (k:ℕ)(f e:W H)(c:Z)(m:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Z.rec (z3 k e 0 0 0 0 .nil fun h g a j b=>z3 k f h g a j b m) (fun l d i a j _ _=>z3 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>z3 k f h g a' j' b m) c
def r8 (b:ℕ)(e f:H)(d c:W H)(a:Z)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (M5 b d c a g) false (O8 b a)) false (beq b f.tt)) false (beq b e.tt)) false (beq b 0)
def r9 (b c:ℕ)(f g:H)(e d:W H)(a:Z)(h:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (M5 c e d a h) false (O8 c a)) false (beq c g.tt)) false (beq c f.tt)) false (beq c b)
lemma Vu (d:W H):∀ c k,U1 d (c4 c) (a6 c) (b9 c) (g4 c) (O c) k=k (c4 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (O (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c4 c))=b9 (w::c):=by{rw[<- w3];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change U1 e (c4 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c4 c))) (g4 (w::c)) (O (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma E7 (c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):Cn c k=k (c4 c) (a6 c) (b9 c) (g4 c) (O c):=by unfold Cn;rw[Xx];simp only[AE];change U1 c.reverse (c4 []) (a6 []) (b9 []) (g4 []) (O []) k=_;rw[Vu];simp only[List.reverse_reverse,AE]
lemma Jb (z:ℕ)(d:W H):∀ c k,z3 z d (c4 c) (a6 c) (b9 c) (g4 c) (O c) k=(!(d.map H.tt).contains z&&k (c4 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (O (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[z3] | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c4 c))=b9 (w::c):=by{rw[<- w3];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change AA (motive:=fun _=>aa) (z3 z e (c4 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c4 c))) (g4 (w::c)) (O (w::c)) k) false (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,bq,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Bt (z:ℕ)(c:W H):O8 z (O c)=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) false (AA (O8 z (O d)) true (beq z x.tt)) (beq (land z (lor x.tt (g4 d))) z)=_;rw[j,bq,AK];cases h:beq (land z (lor x.tt (g4 d))) z;{dsimp only;cases f:(List.map H.tt (x::d)).contains z;{simp only[bq,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bl.mp f);have m:land w.tt (lor x.tt (g4 d))=w.tt:=ao fun r=>by{rw[g6,al];cases e:w.tt.testBit r;{simp};{have i:=M0 (c:=x::d) l e;simp only[g4,g3] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Ag (z:ℕ)(e f c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):M5 z e f (O c) k=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c4 (b6 e f c)) (a6 (b6 e f c)) (b9 (b6 e f c)) (g4 (b6 e f c)) (O (b6 e f c))):=by have p:∀ m o d q l,m=c4 c->o=a6 c->d=b9 c->q=g4 c->l=O c->(z3 z f m o d q l fun i j t r h=>z3 z e i j t r h k)=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c4 (b6 e f c)) (a6 (b6 e f c)) (b9 (b6 e f c)) (g4 (b6 e f c)) (O (b6 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Jb];simp only[Jb,b6];cases (e.map H.tt).contains z<;>cases (f.map H.tt).contains z<;>simp};unfold M5;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[O];have s:lor (b9 g) (land w.s1 (c4 g))=b9 (w::g):=by{rw[<- w3];change b9 g|||(w.s1&&&d9 g)=(w.s1&&&d9 g)|||b9 g;exact bd _ _};exact p (lor w.s1 (c4 g)) (lor w.s0 (a6 g)) (lor (b9 g) (land w.s1 (c4 g))) (lor w.tt (g4 g)) (O (w::g)) rfl rfl s rfl rfl}
lemma Hw (z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map H.tt).contains z=(beq z a.tt||beq z b.tt||(d.map H.tt).contains z||(e.map H.tt).contains z||(c.map H.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>rfl
lemma M2 (z:ℕ){f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):r8 z a b d e (O c) k=(E4 z f&&k (c4 (b6 d e c)) (a6 (b6 d e c)) (b9 (b6 d e c)) (g4 (b6 d e c)) (O (b6 d e c))):=by unfold r8 E4;rw[Bt,Ag,U4,Hw z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
lemma M4 (f z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):r9 f z a b d e (O c) k=(E8 f z g&&k (c4 (b6 d e c)) (a6 (b6 d e c)) (b9 (b6 d e c)) (g4 (b6 d e c)) (O (b6 d e c))):=by unfold r9 E8;rw[Bt,Ag,U4,Hw z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
def n9 (b:ℕ)(e:Z)(a:ℕ)(f:ℕ->aa):aa:=Z.rec f (fun d _ _ _ _ _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Je (c:ℕ)(e:Z):∀ d k,n9 c e d k=j3 c (Bw e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (n9 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n9 c f (lor d w.a0) k) (n9 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def N5 (a:ℕ)(c:Z):aa:=Z.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (n9 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Hx (c:ℕ)(d:W H)(h:b9 d=c):i1 c d=beq (c4 d) c:=by rw[H9,h,Nat.xor_self];have g:d.all (h8 0)=true:=bk.mpr fun w _=>by{simp[h8]};have f:∀ l:W H,j4 0 l=c4 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[j4,w8,g6,Nat.zero_and,CC,↓reduceIte,e];rfl};rw[g,f d];simp
lemma Ul (c:ℕ)(e:W H):N5 c (O e)=i1 c e:=by cases e with | nil=>unfold N5 O;rw[H9];simp[j4] | cons w d =>{unfold N5;dsimp only[O];have h:lor (b9 d) (land w.s1 (c4 d))=b9 (w::d):=by{rw[<- w3];change b9 d|||(w.s1&&&d9 d)=(w.s1&&&d9 d)|||b9 d;exact bd _ _};rw[h];cases g:beq (b9 (w::d)) c;{change n9 (xor c (b9 (w::d))) (O (w::d)) 0 (fun f=>beq f c)=_;rw[Je,Iw,Bk,H9];simp};{exact (Hx c (w::d) (beq_eq.mp g)).symm}}
def M1 (d j e h:ℕ)(g f:W H)(i:Z):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=j3 a g p fun t=>j3 a f t fun u=>n9 a i u fun v=>beq v d;AA (AA false (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);Z.rec (t6 g e 0 fun n k=>t6 f n k fun o l=>b o l) (fun s c _ q _ _ _=>t6 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>t6 f n k fun o l=>b o l) i
lemma Jz (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,g6];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma t4 (w:H)(c:W H):lor (b9 c) (land w.s1 (c4 c))=b9 (w::c):=by rw[<- w3];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _
lemma Jl (h f:ℕ)(d e c:W H)(g:ℕ):(j3 h d g fun l=>j3 h e l fun j=>n9 h (O c) j fun i=>beq i f)=((b6 d e c).all (h8 h)&&beq (g|||j4 h (b6 d e c)) f):=by simp only[b6,Je,Iw,Bk,all_append,all_reverse,Iy,Ua,bc,Bool.and_assoc]
lemma S3 (c f e:ℕ)(d:W H)(g:ℕ->aa)(i:f=c4 d)(m:e=b9 d)(l:∀ h,h=c^^^b9 d->g h=(d.all (h8 h)&&beq (j4 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=i1 c d:=by subst i m;cases j:beq (b9 d) c;{rw[H9,q9,l _ rfl]};{exact (Hx c d (beq_eq.mp j)).symm}
lemma Hk (g:ℕ)(f:H)(d e c:W H):M1 g f.s0 f.s1 f.a0 d e (O c)=i1 g (f::b6 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=j3 h d c0 fun c1=>j3 h e c1 fun z=>n9 h (O c) z fun y=>beq y g
  AA (AA false (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^b9 (f::b6 d e c)->i h=((f::b6 d e c).all (h8 h)&&beq (j4 h (f::b6 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Jl,Jz,h8,w8,all_cons,j4];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=d9 c->t=b9 c ->
   (((f.s1|||l)|||d9 d)|||d9 e)=c4 (f::b6 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&d9 d)|||b9 d)|||(((f.s1|||l)|||d9 d)&&&d9 e)|||b9 e)=b9 (f::b6 d e c):=by
  rintro _ _ rfl rfl;rw[<- w3];simp only[b6,b9,d9,Bl,T2,Jm,Bf];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 c).testBit r<;>rfl
 unfold M1;cases c with
 | nil=>dsimp only[O];rw[y9,y9];have ⟨a,b⟩:=m 0 0 rfl rfl;exact S3 g _ _ (f::b6 d e []) i (by simpa[cl] using a) (by simpa[cl,BQ,BV] using b) o
 | cons w j=>dsimp only[O];rw[y9,y9];have v:lor w.s1 (c4 j)=d9 (w::j):=(w3 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (t4 w j);exact S3 g _ _ (f::b6 d e (w::j)) i a b o
def R9 (c o d n:ℕ)(b:H)(g f:W H)(e:Z):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA false (j3 a g (lor i b.s0) fun k=>j3 a f k fun l=>n9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (j3 a g (lor i b.a0) fun k=>j3 a f k fun l=>n9 a e l fun m=>beq m c) (j3 a g (lor i b.s1) fun k=>j3 a f k fun l=>n9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA false (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);Z.rec (t6 g (lor d b.s1) (land d b.s1) fun s p=>t6 f s p fun t q=>h t q) (fun w j _ u _ _ _=>t6 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>t6 f s p fun t q=>h t q) e
lemma Hl (i:ℕ)(f c:H)(e g d:W H):R9 i f.s0 f.s1 f.a0 c e g (O d)=i1 i (f::c::b6 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA false (j3 h e (lor c0 c.s0) fun t=>j3 h g t fun s=>n9 h (O d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (j3 h e (lor c0 c.a0) fun t=>j3 h g t fun s=>n9 h (O d) s fun q=>beq q i)
    (j3 h e (lor c0 c.s1) fun t=>j3 h g t fun s=>n9 h (O d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA false (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^b9 (f::c::b6 e g d)->j h=((f::c::b6 e g d).all (h8 h)&&beq (j4 h (f::c::b6 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Jl,Jz,h8,w8,all_cons,j4];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bc]
 have o:∀ m pd,m=d9 d->pd=b9 d ->
   ((((f.s1|||c.s1)|||m)|||d9 e)|||d9 g)=c4 (f::c::b6 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&d9 e)|||b9 e)|||((((f.s1|||c.s1)|||m)|||d9 e)&&&d9 g)|||b9 g)=b9 (f::c::b6 e g d):=by
  rintro _ _ rfl rfl;rw[<- w3];simp only[b6,b9,d9,Bl,T2,Jm,Bf];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 g).testBit r<;>cases (d9 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 g).testBit r<;>cases (b9 g).testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>rfl
 unfold R9;cases d with
 | nil=>dsimp only[O];rw[y9,y9];have ⟨a,b⟩:=o 0 0 rfl rfl;exact S3 i _ _ (f::c::b6 e g []) j (by simpa[g3,cl] using a) (by simpa[g3,g6,cl,BQ,BV] using b) p
 | cons w l=>dsimp only[O];rw[y9,y9];have hp:lor w.s1 (c4 l)=d9 (w::l):=(w3 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (t4 w l);exact S3 i _ _ (f::c::b6 e g (w::l)) j a b p
def R8 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:Z):aa:=Z.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def R7 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:Z):aa:=Z.rec (e c) (fun d _ _ _ _ i b=>AA (AA (R8 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Aa (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:Z):aa:=Z.rec d (fun c _ _ _ _ i b=>AA (AA (R7 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma Xe (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W H):R8 c g d f e (O h)=match h.filter (fun w=>!h8 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (R8 c g d f e (O i)) (beq (land c w.a0) 0)) (R8 c g d f e (O i)) (beq (land c w.s0) 0)=_;have l:(!h8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma Xd (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W H):R7 c i g f e (O j)=match j.filter (fun w=>!h8 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (R8 c g f e w.tt (O h)) (R7 c i g f e (O h)) (beq (land c w.a0) 0)) (R7 c i g f e (O h)) (beq (land c w.s0) 0)=_;have m:(!h8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,Xe,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h8 c w)<;>rfl}
lemma Ke (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W H):Aa c i g f e (O l)=match l.filter (fun w=>!h8 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (R7 c g f e w.tt (O h)) (Aa c i g f e (O h)) (beq (land c w.a0) 0)) (Aa c i g f e (O h)) (beq (land c w.s0) 0)=_;have p:(!h8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,Xd,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h8 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def E5 (a:ℕ)(b:Z):aa:=Z.rec false (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma H4 (c:ℕ){d:W H}(h:d.length=1):E5 c (O d)=k4 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def C3 (k:aa)(g a b:ℕ)(l:Z):aa:=Z.rec false (fun d _ _ _ _ o _=>Z.rec (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e _ _ _ _ m _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h _ _ _ _ n _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _ _ _ _ _=>false) n) m) o) l
lemma N4 (h:aa)(f d e:ℕ)(g:W H):C3 h f d e (O g)=q7 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma Vi (f d e:ℕ){g:W H}(h:g.length=3):q7 false f d e g=q7 true f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def T3 (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->Z->aa)(b:H)(t:W H)(q r:ℕ)(n:Z):aa:=let a:=xor m b.tt;AA false (let d:=sub y b.c;AA false (AA false (AA false (AA false (AA false (M5 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD false (fun a _=>AD false (fun v _=>AD false (fun u _=>let s:H:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA false (let j:=sub d b.c;AA false (AA false (AD false (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) true (AA false (AD false (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA true false (O8 a n))) (AA true false (beq a b.tt))) (AA true false (beq a m))) (AA true false (beq a 0))) (beq (land d c) c)) (A0 x b.tt a)
def I0 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->Z->aa)(q:Z)(a:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) true (T3 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def q5 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=I0 f g e d h i a b c j [] 0
abbrev f2:=H->H->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev m9:=H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev C8:=H->H->W H->W H->Z->ℕ->aa
def A9 (i:ℕ)(m n:f2)(q:H)(h g f:ℕ)(j:W H)(l:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) true (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) true (AA false (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def J8 (k h:ℕ)(n:f2)(q:H)(d j i:ℕ)(l:W H)(m:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) true (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) false (ble (lor d r) h)) m o p
def U3 (j:ℕ)(m:f2)(p:H)(i h g:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) true (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def J7 (i l:ℕ)(p k:f2)(m:H)(f h g:ℕ)(j:W H)(o:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) true (AA (AA (AA false (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) false (ble (land f e.tt) l)) false (ble e.tt l))) (AA (U3 i k m f h g j d (e::c) (lor a e.s1)) (AA (U3 i k m f h g j d (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q2U (i l:ℕ)(o k:f2)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) true (AA (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) false (ble (lor e c.tt) l)) (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) true (AA false (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q2T (i k:ℕ)(l o:f2)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) true (AA false (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) true (AA (AA (AA (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) false (ble (land e c.tt) k)) false (ble c.tt k)) (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Dv (f:ℕ)(g h:f2)(k:Z)(c:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) true (A9 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Dw (e f:ℕ)(g h:f2)(l:Z)(i:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) true (AA (AA (q2T e f g h b b.tt b.lo b.hi d c [] a) (q2U e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (A9 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Dx (f e:ℕ)(i h:f2)(l:Z)(g:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) true (AA (J7 f e i h a a.tt a.lo a.hi d c [] b) (J8 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble m e)) l g k
def U9 (a e:ℕ)(c d:f2)(g:Z):aa:=AA (Z.rec false (fun f _ _ _ _ b _=>AA (Dw a e c d g [] 0) (AA (Dx a e c d b [f] f.s1) true (A9 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Dv a c d g [] 0) (beq e 0)
def j7 (e g:f2)(i:H)(f:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) true (g i h b d f a c (lor i.tt h.tt))) true (e i h b d f a c (land i.tt h.tt))) m k l
def Gv (j:ℕ)(h f:f2)(i:H)(e:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) true (AA (AA (f i g d b e c a (lor i.tt g.tt)) false (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) true (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Gu (i:ℕ)(e j:f2)(h:H)(g:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) true (j h f d b g c a (lor h.tt f.tt))) true (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) false (ble (land h.tt f.tt) i)) false (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def m3 (g:ℕ)(c:f2)(i:H)(h:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) true (AA (c i f b e h a d (lor i.tt f.tt)) false (ble (lor i.tt f.tt) g))) false (ble (lor i.tt n) g)) m k l
def C6 (c:f2)(k:H)(f:W H)(l:Z)(i:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) true (c k g b e f a d (lor k.tt g.tt))) l i j
def k9 (j:ℕ)(h d:f2)(i:H)(f:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) true (AA (AA (h i g c e f b a (land i.tt g.tt)) false (ble (land i.tt g.tt) j)) false (ble g.tt j))) (AA (C6 d i f a (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def A5 (b d:f2)(j:Z)(e:W H)(i:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) true (j7 b d g c f [] a)) j e i
def P1 (f:ℕ)(b c:f2)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) true (AA (AA (Gu f b c g e d [] a) (Gv f b c g e d [] a) (ble g.tt f)) (j7 b c g e d [] a) (beq g.tt f))) k h j
def A6 (f:ℕ)(g e:f2)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) true (AA (k9 f g e c d b [] a) (m3 f e c d b [] a) (ble c.tt f))) false (ble l f)) k h j
def q1 (d:ℕ)(a b:f2)(f:Z):aa:=AA (Z.rec false (fun e _ _ _ _ c _=>AA (P1 d a b f [] 0) (AA (A6 d a b c [e] e.s1) true (j7 a b e [] c [] 0)) (beq e.tt d)) f) (A5 a b f [] 0) (beq d 0)
def y3 (g j:m9)(k:H)(h:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) true (j k i c f b e h a d (lor k.tt i.tt))) true (g k i c f b e h a d (land k.tt i.tt))) p m o n
def L3 (l:ℕ)(j i:m9)(k:H)(h:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) true (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) false (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) true (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def L2 (k:ℕ)(g l:m9)(j:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) true (l j h f c e b i d a (lor j.tt h.tt))) true (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) false (ble (land j.tt h.tt) k)) false (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def D1 (i:ℕ)(d:m9)(k:H)(j:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) true (AA (d k h c g b f j a e (lor k.tt h.tt)) false (ble (lor k.tt h.tt) i))) false (ble (lor k.tt q) i)) p m o n
def C7 (d:m9)(n:H)(i:W H)(o:Z)(k:W H)(m l:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) true (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def D0 (l:ℕ)(j e:m9)(k:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) true (AA (AA (j k h d g c f i b a (land k.tt h.tt)) false (ble (land k.tt h.tt) l)) false (ble h.tt l))) (AA (C7 e k i a (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def D2 (c e:m9)(i:Z)(a:W H)(k j:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) true (y3 c e g d f [] b a)) i a k j
def J9 (g:ℕ)(c d:m9)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) true (AA (AA (L2 g c d h f e [] b a) (L3 g c d h f e [] b a) (ble h.tt g)) (y3 c d h f e [] b a) (beq h.tt g))) j a l k
def D3 (g:ℕ)(h f:m9)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) true (AA (D0 g h f d e c [] b a) (D1 g f d e c [] b a) (ble d.tt g))) false (ble m g)) j a l k
def q2 (d:ℕ)(a b:m9)(e:Z):aa:=AA (Z.rec false (fun f _ _ _ _ c _=>AA (J9 d a b e [] 0 0) (AA (D3 d a b c [f] f.s1 f.s0) true (y3 a b f [] c [] 0 0)) (beq f.tt d)) e) (D2 a b e [] 0 0) (beq d 0)
def t8 (j t:ℕ)(m n p q:f2)(l:H)(f i h:ℕ)(g:W H)(k:Z)(r:W H)(s:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) true (AA (AA (AA false (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA false (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) true (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def F4 (k h r:ℕ)(m o:f2)(s:H)(b j i:ℕ)(g:W H)(l:Z)(p:W H)(q:ℕ):aa:=Z.rec (fun _ _=>false) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) true (AA (AA (AA false (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) false (ble (lor b f.tt) h))) false (ble (lor b t) h)) l p q
def Wn (j q:ℕ)(l n:f2)(r:H)(f i h:ℕ)(g:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) true (AA (AA false (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def z9 (j k o:ℕ)(q m s n:f2)(l:H)(d i h:ℕ)(g:W H)(p:Z)(t:W H)(u:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) true (AA (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA (AA (AA false (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) false (ble (land d e.tt) k)) false (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) true (AA (AA (s l e b a g f c (land d e.tt)) false (ble (land d e.tt) k)) false (ble e.tt k))) (beq e.tt o))) (AA (Wn j o m n l d i h g c (e::f) (lor b e.s1)) true (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Cs (f e j k:ℕ)(i g m h:f2)(p:Z)(l:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) true (AA (AA (AA (J7 f e i g a a.tt a.lo a.hi d b [] c) (J8 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (z9 f e j i g m h a a.tt a.lo a.hi d b [] c) (F4 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (z9 f e k i g m h a a.tt a.lo a.hi d b [] c) (F4 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) false (ble q e)) p l o
def Cr (e k l:ℕ)(f g i j:f2)(o:Z)(h:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) true (AA (AA (A9 e f g b b.tt b.lo b.hi d c [] a) (t8 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (t8 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Cc (e q m n:ℕ)(k l o p:f2)(r:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (q1 q (fun d h b a g f c i=>AA (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Cs e q m n k l o p j [d] d.s1) true (AA (AA (A9 e k l d d.tt d.lo d.hi [] j [] 0) (t8 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (t8 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Cr e m n k l o p r [] 0) (beq q 0)
def Cq (g e h:ℕ)(l j k f:f2)(o:Z)(i:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) true (AA (AA (z9 g e h l j k f a a.tt a.lo a.hi d b [] c) (F4 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (k9 e k f a d b [] c) (m3 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) false (ble p e)) o i n
def Cp (i h:ℕ)(j k f g:f2)(n:Z)(e:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) true (AA (t8 i h j k f g d d.tt d.lo d.hi b c [] a) (j7 f g d b c [] a) (beq d.tt h))) n e m
def Cb (h p g:ℕ)(n o l m:f2)(q:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (q1 p (fun d k c a f e b i=>AA (AA (AA false (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA false (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Cq h p g n o l m j [d] d.s1) true (AA (t8 h g n o l m d d.tt d.lo d.hi [] j [] 0) (j7 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Cp h g n o l m q [] 0) (beq p 0)
def W0 (g:ℕ)(l m:C8)(q:H)(j f i:ℕ)(h:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) true (AA false (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) true (AA false (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Df (j h:ℕ)(m:C8)(q:H)(e i p:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) true (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) false (ble (lor e r) h)) l n o
def Ca (h:ℕ)(k:C8)(p:H)(o g n:ℕ)(i:W H)(j:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) true (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def De (g l:ℕ)(o k:C8)(n:H)(i e j:ℕ)(h:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) true (AA (AA (AA false (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) false (ble (land i a.tt) l)) false (ble a.tt l))) (AA (Ca g k n i e j h b (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Dh (f e:ℕ)(h g:C8)(j:Z)(b:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) true (AA (De f e h g a a.tt a.lo a.hi d c [] b) (Df f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble l e)) j b k
def Dg (e:ℕ)(f g:C8)(i:Z)(a:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) true (W0 e f g d d.tt d.lo d.hi b c [] a)) i a j
def N6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):C8:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA false (r8 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;o3 b m e g h f (xor f h) k l fun i=>AD false (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def N7 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):C8:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA false (r9 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;o4 b n e g h f (xor f h) l m fun i=>AD false (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Ar (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(p:Z):aa:=let m:=N6 b g c s a;let n:=N7 r b g c s a;AA (Z.rec false (fun d _ _ _ _ k _=>AA (q2 o (fun d l _ _ i f j h e q=>AA false (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA false (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Dh b o m n k [d] d.s0) true (W0 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Dg b m n p [] 0) (beq o 0)
def O2 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f2:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA false (r8 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;o3 a p e i j f (xor f j) l m fun d=>AD false (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def O5 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f2:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA false (r9 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;o4 a q e i j f (xor f j) m n fun d=>AD false (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Bn (n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(a0 b0 a:H)(j:ℕ)(p o:W H)(h:Z)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (r8 v a0 b0 p o h fun r u l c0 y=>o3 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (R9 n d e g a p o h)) (t7 n j d g a.s0 a.a0)) (beq (land c f) f)
def Br (s n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(b0 c0 a:H)(j:ℕ)(p o:W H)(h:Z)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (r9 s w b0 c0 p o h fun r v l d0 z=>o4 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (R9 n d e g a p o h)) (t7 n j d g a.s0 a.a0)) (beq (land c f) f)
def Jj (f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(z y:W H)(u:Z)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA false (let g:=land p h;AA false (r8 x k l z y u fun r w o d0 b0=>o3 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Jo (u f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(a0 z:W H)(v:Z)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA false (let g:=land p h;AA false (r9 u y k l a0 z v fun r x o e0 c0=>o4 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def H3 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->Z->aa)(k:ℕ->ℕ->ℕ->Z->aa)(t:ℕ->ℕ->ℕ->ℕ->Z->aa):f2:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA false (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA false (Jj f b a l p q n m h s c g j d) o) true (AA false (Bn f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) true (AA false (Bn f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) true (AA false (r8 s p q n m h fun y x u c0 a0=>let v:=land g d;o3 a s g j v d (xor d v) p q fun r=>AD false (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def H5 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->Z->aa)(u:ℕ->ℕ->ℕ->ℕ->Z->aa):f2:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA false (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA false (Jo h f b a m q r o n i t c g k d) p) true (AA false (Br h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) true (AA false (Br h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) true (AA false (r9 h t q r o n i fun z y v d0 b0=>let w:=land g d;o4 a t g k w d (xor d w) q r fun s=>AD false (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Cg (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(m:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=let n:=O2 c b i d;let o:=O5 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=H3 e c b i false a f d;let q:=H5 h e c b i false a f d;AD false (fun s _=>Aa s (AA (q5 h e c g k i true l a j) true (q1 k p q j)) (fun r=>AA (q5 h e c g k i true l a j) true (Cb e k r n o p q j)) (fun r v=>Cc e k r v n o p q j) (U9 e k n o j) j) (add (xor e t) 1)) (AA (q5 h e c g k i true l a j) true (q1 k (H3 e c b i true a f d) (H5 h e c b i true a f d) j)) (beq g e)
def Cd (g f b x:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f2:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA false (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA false (AA false (r8 t q r n m j fun y s u z w=>o3 b t i o d e h q r fun l=>AD false (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (M1 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Ck (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f2:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA false (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA false (AA false (r9 p u r s n m j fun z t v a0 x=>o4 b u i o d e h r s fun l=>AD false (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (M1 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def T0 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->Z->aa)(f0:ℕ->ℕ->ℕ->Z->aa)(t0:Z):aa:=let b0 (k0:aa) (m n:H) (x r w q:ℕ) (p o:W H) (e:Z) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (r8 v m n p o e fun g l b g0 f=>o3 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (r9 j0 v m n p o e fun g l b g0 f=>o4 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA false (let z:=sub c n.c;AA false (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD false (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) true (AA false (let y:=sub c m.c;AA false (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD false (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) true (let s:=lor x r;AA false (let u:=xor j i;AA false (AA false (d0 u fun d g l b g0 f=>AD false (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (M1 h i j u p o e)) (AA (beq (lor s u) h) true (beq (lor s i) h))) (beq (lor s j) h));q2 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA false (b0 false m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA false (b0 true m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Cf (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=AA (q5 g e c f i h false a a j) true (AA (U9 e i (Cd e c b h d) (Ck g e c b h d) j) (T0 g e c b i h a d j) (beq f e))
def U8 (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(u0:aa)(t u:H)(x0 v0:ℕ)(q0 p0:W H)(j0:Z)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (r8 m0 t u q0 p0 j0 fun c g b c0 d=>o3 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (r9 s0 m0 t u q0 p0 j0 fun c g b c0 d=>o4 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=Z.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD false (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA false (k0 a.tt i (lor a.s0 q) f) (N5 y f)) s) (add i 1)) (beq (land i e) e)) true (AA false (let w:=sub p u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=Z.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD false (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) true (AA false (let v:=sub p t.c;AA false (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=Z.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD false (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) true (AA false (z fun a c g b c0 d=>AD false (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def O3 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(g:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(o:Z):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (q5 j s a x n i true (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) true (q1 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA false (U8 j s a b p m w f g h false q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA false (U8 j s a b p m w f g h true q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def H2 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(b1:Z):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:H) (z q:ℕ) (t s:W H) (l:Z) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let r0:=xor h0 g0;AA (r8 x i j t s l fun f k c k0 g=>o3 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (r9 u0 x i j t s l fun f k c k0 g=>o4 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA false (let p:=sub (sub e i.c) j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=Z.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD false (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) true (AA false (let b0:=sub e j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=Z.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD false (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) true (AA false (let a0:=sub e i.c;AA false (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=Z.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD false (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) true (AA false (e0 fun b f k c k0 g=>AD false (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));q2 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA false (i0 false i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA false (i0 true i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure oM where
 fTight:ℕ->ℕ->ℕ->Z->aa
 fMono :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD0   :ℕ->ℕ->ℕ->Z->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->Z->aa
def e8 (e b g i f:ℕ):ℕ->oM:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>C3 false e b g d,fun _ _ _ _ d=>C3 false e b g d,fun _ _ _ d=>C3 true e b g d,fun _ _ _ _ d=>C3 true e b g d,fun _ _ _ _ d=>C3 true e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA false (Ar e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA false (H2 e i f c j m k l h.fTight h.fMono d) (beq a i)) true (AA false (E5 b d) (beq m 1)),fun k l a d=>Cf e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Cg e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (O3 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) true (AA false (E5 b d) (beq m 1))⟩)
def c8 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W H):aa:=AD (k4 j ws) (fun g _=>AD (u9 nb j l ws) (fun h _=>AD (q7 nb m j l ws) (fun i _=>let d:=e8 m j l o n (succ i);let c:=W3 ws;let b:=succ (succ (succ i));AA (AA false (Cn ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) true (k4 j ws)) h) g) k
def w9 (a:ℕ)(e d:aa)(b c:ℕ)(f:W H):W f9:=if e then (if beq (a9 false f) a then [⟨b,c,f⟩] else []) else if d then (if i1 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def m6 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W H)(g h:H)(f0 g0 t:ℕ)(d0 y:W H)(e:aa):W f9:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !i9 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then E8 x k a0 else E4 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:H:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (a9 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then w9 c false (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||t7 c f i o g.s0 g.a0) then w9 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||t7 c f i o h.s0 h.a0) then w9 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then w9 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def C1 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(sa:ℕ)(j:W H) :
  W H->W H->ℕ->W f9
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=d6 d b
  let r:=b6 j k g
  m6 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  m6 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  C1 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l9 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W f9
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=d6 d a
  C1 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E9 (i e a:ℕ)(b m p q:ℕ)(r:W H)(d:H)(f:ℕ)(s k:W H):W f9:=let g:=xor i d.tt;if !A0 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !q4 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:H:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (a9 false k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def o2 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W f9
 | [],_,_=>[]
 | a::post,i,e =>
  E9 h j g f sz ls pz ws a e (i.reverse++post) post ++
  o2 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def p4 (d e b g:ℕ)(c:aa×f9):W (aa×f9):=let f:=W3 c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (a9 false c.2.ws) e then (l9 d e b false a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s)) else [] else (l9 d e b true a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(true,s))++(o2 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s))
lemma Jr {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=true then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma Vn (d:ℕ)(e g:aa)(i h:ℕ)(c:W H)(f:f9->aa):(w9 d e g i h c).any f=if e then (beq (a9 false c) d&&f ⟨i,h,c⟩) else if g then (i1 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold w9;cases e<;>cases g<;>cases beq (a9 false c) d<;>cases i1 d c<;>simp
lemma Ai (f a b:H)(d e c:W H):a9 false (f::a::b::b6 d e c)=lor (a6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[b6,j2,p3,w5,N0,d6,g3];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a9 false d).testBit r<;>cases (a9 false e).testBit r<;>cases (a9 false c).testBit r<;>rfl
lemma S5 (f a:H)(d e c:W H):a9 false (f::a::b6 d e c)=lor (lor (lor (lor (a6 d) (a6 e)) (a6 c)) f.s0) a.s0:=by
 simp only[b6,j2,p3,w5,N0,d6,g3];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a9 false d).testBit r<;>cases (a9 false e).testBit r<;>cases (a9 false c).testBit r<;>rfl
lemma B6 {x:H}{c m r:W H}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[cb,ck] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma p6 {c a b z:ℕ}(h:i9 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (T9 ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma I5 {c a b z:ℕ}(h:c < z):i9 c a b z=true:=(T9 ..).mpr (inr (inr (inr h)))
lemma Kb {c a b z:ℕ}(h:b=c):i9 c a b z=true:=(T9 ..).mpr (inr (inr (inl h)))
lemma Sg (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(l:W H)(P:f9->aa):∀ j g,(C1 q v i d e sz ls pz ws a (d6 d a) l j g (lor (a9 d l) (a9 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(m6 q v i d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a9 d l) (a9 d (o++g))) (b6 l (o++g) c) c t).any P=true:=by have z:∀ (p m:W H) (b:H),lor (lor (a9 d p) (a9 d m)) (d6 d b)=lor (a9 d p) (a9 d (b::m)):=fun p m b=>by{change (a9 d p|||a9 d m)|||d6 d b=a9 d p|||(d6 d b|||a9 d m);rw[bc,bd (a9 d m) (d6 d b)]};intro j;induction j with | nil=>intro _;simp only[C1,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[C1,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases B6 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma B1 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W H)(P:f9->aa):∀ l f,(l9 p r j d i sz ls pz ws l f (a9 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(m6 p r j d i sz ls pz ws a b (d6 d a) (d6 d b) (lor (a9 d (m++f)) (a9 d g)) (b6 (m++f) g c) c o).any P=true:=by have q:∀ (x:H) (v:W H),lor (a9 d v) (d6 d x)=a9 d (x::v):=fun x v=>bd _ _;have h0:∀ f:W H,a9 d f=lor (a9 d f) (a9 d []):=fun f=>by{change a9 d f=a9 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[l9,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[l9,any_append,ad,q,ih (a::f)];rw[h0 f,Sg];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases B6 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ck] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma V8 (x:H)(c:W H):lor (c4 c) x.s1=c4 (x::c):=bd _ _
lemma J4 (x:H)(c:W H):lor (a6 c) x.s0=a6 (x::c):=bd _ _
lemma x7 (p m:W H)(x:H):lor (lor (c4 p) (c4 m)) x.s1=lor (c4 p) (c4 (x::m)):=by change (c4 p|||c4 m)|||x.s1=c4 p|||(x.s1|||c4 m);rw[bc,bd (c4 m) x.s1]
lemma x6 (p m:W H)(x:H):lor (lor (a6 p) (a6 m)) x.s0=lor (a6 p) (a6 (x::m)):=by change (a6 p|||a6 m)|||x.s0=a6 p|||(x.s0|||a6 m);rw[bc,bd (a6 m) x.s0]
lemma V7 (p:W H):c4 p=lor (c4 p) (c4 []):=by change c4 p=c4 p|||0;simp
lemma V6 (p:W H):a6 p=lor (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma aD (a:H):a.s1=c4 [a]:=by change a.s1=a.s1|||0;simp
lemma aC (a:H):a.s0=a6 [a]:=by change a.s0=a.s0|||0;simp
lemma F0 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (cp d)] at h;cases h
lemma z6 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma k6 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma O1 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev d5 (d:ℕ)(a:aa)(b c:H):H:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma B2 (e c d i f m l j:ℕ)(g:W H)(h:g.length=m+3):(e8 e c d i f m).fTight l j (a6 g) (O g)=c8 e c d i f (m+2) false l j g/\(e8 e c d i f m).fTight l j (a6 g) (O g)=c8 e c d i f (m+2) true l j g:=by cases m with | zero =>{change C3 false e c d (O g)=q7 false e c d g/\C3 false e c d (O g)=q7 true e c d g;rw[N4];exact⟨rfl,Vi e c d h⟩} | succ m =>{have r:k4 c g=false:=by{rw[E6];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);constructor<;>(unfold c8;dsimp only;rw[E7,x5,r,o,p])}
lemma B5 (g c e i f m r q:ℕ)(d:W H)(h:d.length<=m+2):(e8 g c e i f m).fMono r q d.length (a6 d) (O d)=c8 g c e i f (m+2) false r q d:=by cases m with | zero=>exact N4 false g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=k6 (by omega);unfold c8;dsimp only;rw[E7,x5,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=true:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (E5 c (O d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (E5 c (O d)) (beq d.length 1))) true (k4 c d);rw[j];dsimp only;rw[H4 c l];cases k4 c d<;>rfl};{have j:beq d.length 1=false:=k6 l;have t:k4 c d=false:=by{rw[E6];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma N3 (f c d i e m q p:ℕ)(g:W H)(h:g.length=m+2):(e8 f c d i e m).fD0 q p (a6 g) (O g)=c8 f c d i e (m+2) true q p g:=by cases m with | zero=>exact N4 true f c d g | succ m =>{have s:k4 c g=false:=by{rw[E6];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=false:=k6 (by omega);have o:beq g.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold c8;dsimp only;rw[E7,x5,s,l,j,o]}
lemma Bi (g c d i f m r q:ℕ)(e:W H)(h:e.length=m+1):(e8 g c d i f m).fD1 r q (a6 e) (b9 e) (O e)=c8 g c d i f (m+2) true r q e:=by cases m with | zero=>exact N4 true g c d e | succ m =>{have t:k4 c e=false:=by{rw[E6];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=false:=k6 (by omega);have j:beq e.length (succ (succ (succ m)))=false:=k6 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold c8;dsimp only;rw[E7,x5,t,o,l,j,p]}
lemma Jn (g c e i f m t s:ℕ)(d:W H)(h:d.length<=m):(e8 g c e i f m).fD2 t s d.length (a6 d) (O d)=c8 g c e i f (m+2) true t s d:=by cases m with | zero=>exact N4 true g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=k6 (by omega);have l:beq d.length (succ (succ (succ m)))=false:=k6 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=false:=k6 (by omega);unfold c8;dsimp only;rw[E7,x5,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=true:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (E5 c (O d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (E5 c (O d)) (beq d.length 1))) true (k4 c d);rw[p];dsimp only;rw[H4 c q];cases k4 c d<;>rfl};{have p:beq d.length 1=false:=k6 q;have y:k4 c d=false:=by{rw[E6];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma v9 (o:ℕ)(k2:W H)(y v:m9):let S1 p m:=lor (c4 p) (c4 m);let S0 p m:=lor (a6 p) (a6 m);let Hit a b e c d:=(i9 o a.tt b.tt (land a.tt b.tt)=true/\y a b (S1 e c) (c4 d) (S0 e c) (a6 d) e c (O d) (land a.tt b.tt)=true)\/(i9 o a.tt b.tt (lor a.tt b.tt)=true/\v a b (S1 e c) (c4 d) (S0 e c) (a6 d) e c (O d) (lor a.tt b.tt)=true);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(q2 o y v (O k2)=true->Ex)/\((k2.map H.tt).Nodup->Ex->q2 o y v (O k2)=true):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases B6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases B6 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(y3 y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[y3,O,d2] | cons b d ih =>{intro c o0;unfold y3 at ih ⊢;dsimp only[O];rw[f3,f3,ad,ad,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) o0];have hp:∀ t,i9 o a.tt b.tt t=true:=fun t=>(T9 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(L3 o y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[L3,O,d2] | cons b d ih =>{intro c g l e1;unfold L3 at ih ⊢;dsimp only[O];rw[f3,ad,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) g l e1];apply or_congr_left;simp only[k8,Xi,Hit,S1,S0];by_cases e4:beq b.tt o=true;{simp only[e4,f8,ad,Kb (beq_eq.mp e4),true_and]};{simp only[e4,h9];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[h9,I5 (F0 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (p6 i g l e2) (Nat.not_lt.mpr (le_trans (G8 a.tt b.tt) e1));exact h2}};{simp only[f8,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (p6 i g l e2) (Nat.not_lt.mpr (le_trans (G8 a.tt b.tt) e1))};{exact absurd (p6 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(L2 o y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[L2,O,d2] | cons b d ih =>{intro c g l e3;unfold L2 at ih ⊢;dsimp only[O];rw[f3,f3,ad,ad,s];dsimp only[S1,S0];rw[x7,x6,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i9 o a.tt b.tt (lor a.tt b.tt)=true:=I5 (lt_of_lt_of_le e3 (S9 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k8];by_cases e4:beq b.tt o=true;{simp only[e4,f8,Kb (beq_eq.mp e4),true_and]};{simp only[e4,h9];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[h9];cases l1:ble (land a.tt b.tt) o;{simp only[h9,I5 (F0 l1),true_and]};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p6 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p6 i g l e2) (Nat.not_lt.mpr (le_trans (Al a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(D1 o v a e (O f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D1 o v a e (O f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D1;simp only[O];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (g4 d))) o;{simp only[c3,f3,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[k8] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,h9] at h1;exact inr ⟨I5 (F0 q),h1⟩};{simp only[q,f8,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[x7,x6] at h2;exact inr (ih1 h2)}};{simp only[c3,k8,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (p6 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (G8 a.tt c2.tt) e1))};{exact p6 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (g4 d))) o=false:=z6 (lt_of_lt_of_le m0 (Ub b2));simp only[c3,f3,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[k8];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (p6 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (G8 a.tt b.tt) e1))};{simp only[z6 (p6 i g l (b1 b (by simp))),h9];exact h2}};{right;dsimp only[S1,S0];rw[x7,x6];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(C7 v a e (O f) c (S1 e c) (S0 e c)=true<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (c4 d) (S0 e (m1++c)) (a6 d) e (m1++c) (O d) (lor a.tt b.tt)=true):=by{intro a e f;induction f with | nil=>intro c _;simp only[C7,O,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold C7 at ih ⊢;dsimp only[O];rw[f3,ad];dsimp only[S1,S0];rw[x7,x6,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases B6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(D0 o y v a e (O f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->D0 o y v a e (O f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:H,i9 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>I5 (lt_of_lt_of_le e3 (S9 a.tt x.tt));unfold D0;simp only[O];constructor;{intro h;cases c3:ble (lor b.tt (g4 d)) o;{simp only[c3,f3,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[k8] at h1;cases p2:ble b.tt o;{simp only[p2,h9] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,h9] at h1;exact inl ⟨I5 (F0 l1),h1⟩};{simp only[l1,f8,ac] at h1}};{simp only[p2,f8,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[x7,x6] at h3;exact inr (ih1 h3)}};{simp only[c3,f3,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[x7,x6] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (g4 d)) o;{simp only[f3,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[k8];have s1:=p6 i g l (b1 b (by simp));simp only[z6 (lt_of_lt_of_le s1 (Al a.tt b.tt)),z6 s1,h9];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[x7,x6];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Iz b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (c4 j) (S0 e (m1++c)) (a6 j) e (m1++c) (O j) (lor a.tt c2.tt)=true:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (p6 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Al a.tt c2.tt) hble_b'))};{exact h2}};simp only[f3,ad];rcases B6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[x7,x6];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(D2 y v (O f) r (c4 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[D2,O,d1] | cons a a1 ih=>intro r o0;unfold D2 at ih ⊢;dsimp only[O];rw[f3,ad,b0,V8,J4,ih (a::r) o0,V7 r,V6 r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(J9 o y v (O f) r (c4 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[J9,O,d1] | cons a a1 ih =>{intro r g;unfold J9 at ih ⊢;dsimp only[O];rw[f3,ad,b0,V8,J4,ih (a::r) g,V7 r,V6 r,k8];apply or_congr_left;by_cases h4:beq a.tt o=true;{simp only[h4,f8];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,h9];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (F0 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(D3 o y v (O f) r (c4 r) (a6 r)=true->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->D3 o y v (O f) r (c4 r) (a6 r)=true):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D3;simp only[O];constructor;{intro h;cases c3:ble (lor a2.tt (g4 a0)) o;{simp only[c3,f3,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[V7 r,V6 r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (F0 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[V8,J4] at h2;exact inr (ih1 h2)}};{simp only[c3,k8,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (g4 a0)) o=false:=by{apply z6;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (p6 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (G8 r1.tt c2.tt) (Iz k0))};{exact lt_of_lt_of_le (p6 i g (b1 r1 k0) (b1 c2 k3)) (Uc k0 k3)}};simp only[c3,f3,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with f7 | s0;{left;rw[V7 r,V6 r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (F0 q)).2 (fun z hz=>b1 z (by simp[hz])) f7};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) f7}};{right;rw[V8,J4];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold q2;rw[k8];by_cases h0:beq o 0=true;{simp only[h0,f8];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,h9];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[O];rw[k8];by_cases h4:beq a.tt o=true;{simp only[h4,f8];rw[f3,ad,<- r0,b0,aD,aC];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,h9];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma o8 (j:ℕ)(p o:f2)(z:W H):q1 j p o (O z)=q2 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (O z):=by let v:m9:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:m9:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,j7 p o a c (O d) m e=y3 v r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[j7,y3,O] at f ⊢;rw[f]};have hL:∀ a c d m e i,Gv j p o a c (O d) m e=L3 j v r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Gv,L3,O] at f ⊢;rw[f]};have hG:∀ a c d m e i,Gu j p o a c (O d) m e=L2 j v r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Gu,L2,O] at f ⊢;rw[f]};have a3:∀ a c d m e i,m3 j o a c (O d) m e=D1 j r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[m3,D1,O] at f ⊢;rw[f]};have y:∀ a c d m e i,C6 o a c (O d) m e=C7 r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[C6,C7,O] at f ⊢;rw[f]};have a4:∀ a c d m e i,k9 j p o a c (O d) m e=D0 j v r a c (O d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[k9,D0,O] at f ⊢;rw[f,y]};have a2:∀ d c e i,A5 p o (O d) c e=D2 v r (O d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A5,D2,O] at f ⊢;rw[f,hF]};have a1:∀ d c e i,P1 j p o (O d) c e=J9 j v r (O d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[P1,J9,O] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,A6 j p o (O d) c e=D3 j v r (O d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A6,D3,O] at f ⊢;rw[f,a4,a3]};unfold q1 q2;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[O];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma B3 (e c d:aa):AA (motive:=fun _=>aa) e (AA e true d) c=AA (motive:=fun _=>aa) e true (AA false d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma In (d b c:aa):AA (motive:=fun _=>aa) (AA d true c) d b=AA (motive:=fun _=>aa) d true (AA c false b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev h6 (d:ℕ)(c:aa)(e:f2):f2:=fun a b p1 s1 pre mid post tt=>AA false (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev v3 (e d:ℕ)(c:aa)(g f:f2):f2:=fun a b p1 s1 pre mid post tt=>AA (AA (h6 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev q8 (d e f:ℕ)(c:aa)(g h:f2):f2:=fun a b p1 s1 pre mid post tt=>AA (AA (h6 d c g a b p1 s1 pre mid post tt) (AA (h6 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (h6 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma O6 (v:ℕ)(a:H)(r j o i:f2)(f d m:W H)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(j7 r j a f (O d) m h=j7 o i a f (O d) m h)/\(m3 v j a f (O d) m h=m3 v i a f (O d) m h)/\(k9 v r j a f (O d) m h=k9 v o i a f (O d) m h):=by have cF:∀ d m h,j7 r j a f (O d) m h=j7 o i a f (O d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[j7,O] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,m3 v j a f (O d) m h=m3 v i a f (O d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[m3,O] at l ⊢;rw[l,z]};have y:∀ d m h,C6 j a f (O d) m h=C6 i a f (O d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[C6,O] at l ⊢;rw[l,z]};have a1:∀ d m h,k9 v r j a f (O d) m h=k9 v o i a f (O d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[k9,O] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma H8 (c j:ℕ)(l h:f2)(a:H)(e d m:W H)(f:ℕ):(A9 c l h a a.tt a.lo a.hi e (O d) m f=j7 (h6 c false l) (h6 c true h) a e (O d) m f)/\(J8 c j h a a.tt a.lo a.hi e (O d) m f=m3 j (h6 c true h) a e (O d) m f)/\(J7 c j l h a a.tt a.lo a.hi e (O d) m f=k9 j (h6 c false l) (h6 c true h) a e (O d) m f):=by have r:∀ d m f,A9 c l h a a.tt a.lo a.hi e (O d) m f=j7 (h6 c false l) (h6 c true h) a e (O d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[A9,j7,O,h6] at i ⊢;rw[i,B3]};have p:∀ d m f,J8 c j h a a.tt a.lo a.hi e (O d) m f=m3 j (h6 c true h) a e (O d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[J8,m3,O,h6] at i ⊢;rw[i,B3,In]};have o:∀ d m f,U3 c h a a.tt a.lo a.hi e (O d) m f=C6 (h6 c true h) a e (O d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[U3,C6,O,h6] at i ⊢;rw[i,B3]};have q:∀ d m f,J7 c j l h a a.tt a.lo a.hi e (O d) m f=k9 j (h6 c false l) (h6 c true h) a e (O d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[J7,k9,O,h6] at i ⊢;rw[i,o,B3,B3]};exact⟨r d m f,p d m f,q d m f⟩
lemma T8 (c f:ℕ)(i h:f2)(m:W H):U9 c f i h (O m)=q1 f (h6 c false i) (h6 c true h) (O m):=by have r:∀ d e j,Dv c i h (O d) e j=A5 (h6 c false i) (h6 c true h) (O d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dv,A5,O] at l ⊢;rw[l,(H8 c f i h a _ g [] _).1]};have p:∀ d e j,Dw c f i h (O d) e j=P1 f (h6 c false i) (h6 c true h) (O d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dw,P1,O] at l ⊢;rw[l,(H8 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Dx c f i h (O d) e j=A6 f (h6 c false i) (h6 c true h) (O d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dx,A6,O] at l ⊢;rw[l,(H8 c f i h a _ g [] _).2.1,(H8 c f i h a _ g [] _).2.2]};unfold U9 q1;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[O];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(H8 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Ay (h j v:ℕ)(hA r z p:f2)(a:H)(f d m:W H)(i:ℕ):let o:f2:=fun x b y s e c q t=>AA (h6 h false hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:f2:=fun x b y s e c q t=>AA (h6 h true r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(t8 h v hA r z p a a.tt a.lo a.hi f (O d) m i=j7 o l a f (O d) m i)/\(F4 h j v r p a a.tt a.lo a.hi f (O d) m i=m3 j l a f (O d) m i)/\(z9 h j v hA r z p a a.tt a.lo a.hi f (O d) m i=k9 j o l a f (O d) m i):=by intro o l;have hF:∀ d m i,t8 h v hA r z p a a.tt a.lo a.hi f (O d) m i=j7 o l a f (O d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[t8,j7,O,o,l,h6] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[f3,Bool.or_assoc]};have a0:∀ d m i,z9 h j v hA r z p a a.tt a.lo a.hi f (O d) m i=k9 j o l a f (O d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[z9,k9,O,o,l,h6] at ih ⊢;rw[ih];cases ble (lor b.tt (g4 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[f3,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Jq (e h j o:ℕ)(r l y t:f2)(ws:W H):Cc e h j o r l y t (O ws)=q1 h (q8 e j o false r y) (q8 e j o true l t) (O ws):=by set s:=q8 e j o false r y;set m:=q8 e j o true l t;have v:∀ a c d f,(beq a.tt j=false->beq a.tt o=false->A9 e r l a a.tt a.lo a.hi c (O d) [] f=j7 s m a c (O d) [] f/\J8 e h l a a.tt a.lo a.hi c (O d) [] f=m3 h m a c (O d) [] f/\J7 e h r l a a.tt a.lo a.hi c (O d) [] f=k9 h s m a c (O d) [] f)/\(beq a.tt j=false->beq a.tt o=true->t8 e j r l y t a a.tt a.lo a.hi c (O d) [] f=j7 s m a c (O d) [] f/\F4 e h j l t a a.tt a.lo a.hi c (O d) [] f=m3 h m a c (O d) [] f/\z9 e h j r l y t a a.tt a.lo a.hi c (O d) [] f=k9 h s m a c (O d) [] f)/\(beq a.tt j=true->t8 e o r l y t a a.tt a.lo a.hi c (O d) [] f=j7 s m a c (O d) [] f/\F4 e h o l t a a.tt a.lo a.hi c (O d) [] f=m3 h m a c (O d) [] f/\z9 e h o r l y t a a.tt a.lo a.hi c (O d) [] f=k9 h s m a c (O d) [] f):=fun a c d f=>⟨fun i p=>let z:=H8 e h r l a c d [] f;let hc:=O6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q8];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q8];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Ay e h j r l y t a c d [] f;let hc:=O6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q8];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q8];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Ay e h o r l y t a c d [] f;let hc:=O6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q8];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q8];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Cr e j o r l y t (O d) c f=A5 s m (O d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cr,A5,O] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Cs e h j o r l y t (O d) c f=A6 h s m (O d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cs,A6,O] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Cc q1;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[O];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Jp (e h i:ℕ)(t r o l:f2)(y:W H):Cb e h i t r o l (O y)=q1 h (v3 e i false t o) (v3 e i true r l) (O y):=by set p:=v3 e i false t o;set m:=v3 e i true r l;have s:∀ a c d f,(beq a.tt i=false->t8 e i t r o l a a.tt a.lo a.hi c (O d) [] f=j7 p m a c (O d) [] f/\F4 e h i r l a a.tt a.lo a.hi c (O d) [] f=m3 h m a c (O d) [] f/\z9 e h i t r o l a a.tt a.lo a.hi c (O d) [] f=k9 h p m a c (O d) [] f)/\(beq a.tt i=true->j7 o l a c (O d) [] f=j7 p m a c (O d) [] f/\m3 h l a c (O d) [] f=m3 h m a c (O d) [] f/\k9 h o l a c (O d) [] f=k9 h p m a c (O d) [] f):=fun a c d f=>⟨fun j=>let z:=Ay e h i t r o l a c d [] f;let hc:=O6 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,v3];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,v3];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>O6 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,v3];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,v3];rw[j])⟩;have a1:∀ d c f,Cp e i t r o l (O d) c f=A5 p m (O d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cp,A5,O] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Cq e h i t r o l (O d) c f=A6 h p m (O d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cq,A6,O] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Cb q1;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[O];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma If (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->Z->aa)(ws:W H):Ar v h l f y pz e (O ws)=q2 y (fun a b _ _ r i c s j z=>AA false (N6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA false (N7 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (O ws):=by let dA:=N6 h l f pz e;let dO:=N7 v h l f pz e;let fA:m9:=fun a b _ _ r i c s j z=>AA false (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:m9:=fun a b _ _ r i c s j z=>AA false (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,W0 h dA dO a a.tt a.lo a.hi c (O d) m o=y3 fA fO a c (O d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[W0,y3,O] at p ⊢;rw[p]};have a3:∀ a c d m t o,Df h y dO a a.tt a.lo a.hi c (O d) m o=D1 y fO a c (O d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Df,D1,O] at p ⊢;rw[p,B3,In]};have a0:∀ a c d m t o,Ca h dO a a.tt a.lo a.hi c (O d) m o=C7 fO a c (O d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Ca,C7,O] at p ⊢;rw[p,B3]};have a4:∀ a c d m t o,De h y dA dO a a.tt a.lo a.hi c (O d) m o=D0 y fA fO a c (O d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[De,D0,O] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Dg h dA dO (O d) c o=D2 fA fO (O d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dg,D2,O] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Dh h y dA dO (O d) c o=D3 y fA fO (O d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dh,D3,O] at p ⊢;rw[p,a4,a3]};unfold Ar q2;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[O];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Ix (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->Z->aa):∀ l i,I0 o p m j y v e g f (O l) i (a6 i)=true<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=true/\T3 o p m y v e g f a (d++i) (a6 (d++i)) (a6 c) (O c)=true:=by intro l;induction l with | nil=>intro i;simp only[I0,O,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold I0 at z ⊢;dsimp only[O];rw[B3,f3,ad,J4,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Bc h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases B6 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Vb r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Jc (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->Z->aa){ws e c:W H}{a:H}(h:ws=e.reverse++a::c):T3 d m f ls t g j i a e (a6 e) (a6 c) (O c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (a6 e) (a6 c)) a.a0;let r:=e.reverse++c;let v:H:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;A0 ls a.tt q&&beq (land p f) f&&q4 d q ws&&((beq o m&&j q p (a6 (v::r)) (O (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (a6 (v::a::r)) (O (v::a::r))))):=by
 have hc:(ws.map H.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map H.tt).contains (xor d a.tt)||(c.map H.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>rfl
 unfold T3 q4;dsimp only;rw[Bt,Ag,U4,hc];simp only[b6,BI,ci,List.map_nil,List.contains_nil,BY];cases A0 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>simp only[BD,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (c4 (e.reverse++c))=c4 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (a6 (e.reverse++c))=a6 (a::(e.reverse++c)):=rfl
   have s:lor (b9 (e.reverse++c)) (land a.s1 (c4 (e.reverse++c)))=b9 (a::(e.reverse++c)):=by
    rw[<- w3];change b9 _|||(a.s1&&&d9 _)=(a.s1&&&d9 _)|||b9 _;exact bd _ _
   have hq:lor a.tt (g4 (e.reverse++c))=g4 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA false c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[f3,a3];have a4:∀ (w:H) (l:W H),lor w.s0 (a6 l)=a6 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (a6 e) (a6 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (a6 e) (a6 c)) a.a0) a.s0) m<;>simp only[ai,BD,ak,BY,BZ,bh,Bool.or_comm]<;>rfl
lemma w6 {d e c:W H}:lor (lor (c4 d) (c4 e)) (c4 c)=c4 (b6 d e c):=by simp only[b6,I2,w5,N0,g3,bc]
lemma u5 {d e c:W H}:lor (lor (a6 d) (a6 e)) (a6 c)=a6 (b6 d e c):=by simp only[b6,j2,w5,N0,g3,bc]
def i7 (b:ℕ)(a:aa)(c d:H):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def i6 (c b:ℕ)(a:aa)(e f:H)(d:W H):aa:=if a then E8 c (d5 b a e f).tt d else E4 (d5 b a e f).tt d
lemma C4 (c t:aa):AA false t c=(c&&t):=by cases c<;>rfl
lemma Mv (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma y6 (w:H)(r:W H):Z.cons w (c4 r) (a6 r) (b9 r) (lor w.tt (g4 r)) (O r)=O (w::r):=rfl
lemma Jf (w x:H)(r:W H):lor (lor (b9 r) (land x.s1 (c4 r))) (land w.s1 (lor x.s1 (c4 r)))=b9 (w::x::r):=by change lor (lor (b9 r) (land x.s1 (c4 r))) (land w.s1 (c4 (x::r)))=_;rw[t4,t4]
lemma Ux (w a b:H)(r:W H):lor (lor (lor (b9 r) (land b.s1 (c4 r))) (land a.s1 (lor b.s1 (c4 r)))) (land w.s1 (lor a.s1 (lor b.s1 (c4 r))))=b9 (w::a::b::r):=by change lor (lor (lor (b9 r) (land b.s1 (c4 r))) (land a.s1 (c4 (b::r)))) (land w.s1 (c4 (a::b::r)))=_;rw[t4,t4,t4]
lemma F1 {f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c)):(b6 d e c).length+2=f.length:=by rw[h];unfold b6;simp only[length_append,List.length_reverse,aF];omega
lemma B7 (c x:H)(r:W H):Z.cons c (lor x.s1 (c4 r)) (lor x.s0 (a6 r)) (lor (b9 r) (land x.s1 (c4 r))) (lor c.tt (lor x.tt (g4 r))) (Z.cons x (c4 r) (a6 r) (b9 r) (lor x.tt (g4 r)) (O r))=O (c::x::r):=by simp only[O,t4];rfl
lemma Av (c a b:H)(r:W H):Z.cons c (lor a.s1 (lor b.s1 (c4 r))) (lor a.s0 (lor b.s0 (a6 r))) (lor (lor (b9 r) (land b.s1 (c4 r))) (land a.s1 (lor b.s1 (c4 r)))) (lor c.tt (lor a.tt (lor b.tt (g4 r)))) (Z.cons a (lor b.s1 (c4 r)) (lor b.s0 (a6 r)) (lor (b9 r) (land b.s1 (c4 r))) (lor a.tt (lor b.tt (g4 r))) (Z.cons b (c4 r) (a6 r) (b9 r) (lor b.tt (g4 r)) (O r)))=O (c::a::b::r):=by have e:lor (b9 r) (land b.s1 (c4 r))=b9 (b::r):=t4 b r;have d:lor (b9 (b::r)) (land a.s1 (lor b.s1 (c4 r)))=b9 (a::b::r):=t4 a (b::r);simp only[e,d];rfl
lemma Ia {c:ℕ}{w x:H}{r:W H}(h:beq (lor (lor (a6 r) w.s0) x.s0) c=true):a6 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||a6 _)=(a6 _|||_)|||x.s0;rw[bd x.s0 (a6 _),<- bc,bd _ (a6 _)]
lemma Is {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+3):AA ((e8 f c d g e m).fMono l j i (a6 r) (O r)) ((e8 f c d g e m).fTight l j (a6 r) (O r)) (beq i (succ (succ (succ m))))=c8 f c d g e (m+2) false l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact B5 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (B2 f c d g e m l j r (by omega)).1}
lemma Bp {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+1):AA ((e8 f c d g e m).fD2 l j i (a6 r) (O r)) ((e8 f c d g e m).fD1 l j (a6 r) (b9 r) (O r)) (beq (succ (succ i)) (succ (succ (succ m))))=c8 f c d g e (m+2) true l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Jn f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Bi f c d g e m l j r (by omega)}
lemma Cu (j e:ℕ)(d:aa){ws f g c:W H}{a b:H}(s:ws=f.reverse++a::(g.reverse++b::c))(k:H->ℕ->ℕ->ℕ->ℕ->Z->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (r8 t a b f g (O c) fun v y p q o=>o3 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (r9 j t a b f g (O c) fun v y p q o=>o4 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(i6 j e d a b ws&&k (d5 e d a b) (c4 (b6 f g c)) (a6 (b6 f g c)) (b9 (b6 f g c)) (g4 (b6 f g c)) (O (b6 f g c))):=by cases d;{simp only[i6,d5,o3,h9];rw[M2 _ s]};{simp only[i6,d5,o4,f8];rw[M4 _ _ s]}
lemma Id (l:ℕ)(i:W H)(y v:m9)(P:aa->H->H->W H->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (c4 d) (c4 e)) (c4 c) (lor (a6 d) (a6 e)) (a6 c) d e (O c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (b6 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,i9 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=true/\P f a b (b6 d e c)=true;(q2 l y v (O i)=true->Ex)/\((i.map H.tt).Nodup->Ex->q2 l y v (O i)=true):=by intro Ex;have ⟨h1,h2⟩:=v9 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨false,j,(h false d a e b c g).symm.trans p⟩};{exact⟨true,j,(h true d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h false d a e b c g).trans m⟩};{exact inr ⟨j,(h true d a e b c g).trans m⟩}}
def N9 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d5 a b i j;let g:=i7 k b i j;beq (lor (a6 m) h.s0) f&&beq (land g a) a&&i6 c a b i j l&&c8 c d e f a (n+2) false h.tt g (h::m)
def I3 (f b d e a m p o:ℕ)(h:aa)(i j:H)(q n:W H):aa:=let g:=d5 a h i j;let c:=i7 o h i j;let l:=lor (a6 n) g.s0;let k:=i6 f a h i j q;beq (land c a) a&&((beq l e&&k&&c8 f b d e a (m+2) false g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&c8 f b d e a (m+2) false g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&c8 f b d e a (m+2) false g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&c8 f b d e a (m+2) false g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def E2 (e f g b a o m:ℕ)(c:aa)(j k:H)(n l:W H):aa:=let d:=d5 a c j k;let h:=i7 m c j k;let i:=c4 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&i1 b (d::l)&&i6 e a c j k n&&c8 e f g b a (o+2) true d.tt h (d::l)
def w7 (f d g b a o p:ℕ)(h:aa)(i j:H)(q m:W H):aa:=let c:=d5 a h i j;let e:=i7 p h i j;let l:=c4 m;let n:=lor (a6 m) c.s0;let k:=i6 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&i1 b (c::m)&&k&&c8 f d g b a (o+2) true c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&c8 f d g b a (o+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&c8 f d g b a (o+2) true c.tt (sub e j.c) (c::j::m)))
def n5 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d5 a b i j;let g:=i7 k b i j;beq (lor (c4 m) h.s1) f&&beq (land g a) a&&i6 c a b i j l&&c8 c d e f a (n+2) true h.tt g (h::m)
def l8 (g d f b a p q:ℕ)(k h:aa)(i j:H)(r m:W H):aa:=let c:=d5 a h i j;let e:=i7 q h i j;let o:=c4 m;let n:=lor o c.s1;let l:=i6 g a h i j r;beq (land e a) a&&((beq n b&&l&&c8 g d f b a (p+2) true c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&t7 b o c.s0 c.a0 i.s0 i.a0&&i1 b (c::i::m)&&l&&c8 g d f b a (p+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&t7 b o c.s0 c.a0 j.s0 j.a0&&i1 b (c::j::m)&&l&&c8 g d f b a (p+2) true c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&c8 g d f b a (p+2) true c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def U5 (f b e c a n p o:ℕ)(h:aa)(i j:H)(q l:W H):aa:=let g:=d5 a h i j;let d:=i7 o h i j;let m:=lor (c4 l) g.s1;let k:=i6 f a h i j q;beq (land d a) a&&((beq m c&&k&&c8 f b e c a (n+2) true g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&c8 f b e c a (n+2) true g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&c8 f b e c a (n+2) true g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then i1 c (g::i::j::l)&&c8 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l) else c8 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Az {l f i g c m r:ℕ}(d:aa){s h j e:W H}{a b:H}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA false ((if d then N7 l g c (shiftRight c 5) r (e8 l f i g c m).fTight else N6 g c (shiftRight c 5) r (e8 l f i g c m).fTight) a b h j (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (a6 h) (a6 j)) (a6 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=N9 l f i g c m r d a b s (b6 h j e):=by have hr:=F1 o;have p:=(B2 l f i g c m (d5 c d a b).tt (i7 r d a b) (d5 c d a b::b6 h j e) (by simp;omega)).1;cases d;{simp only[N9,i6,i7,d5,N6,h9] at p ⊢;rw[u5];cases t:beq (lor (a6 (b6 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[M2 _ o];dsimp only[o3,Nat.add];have q:a6 (d5 c false a b::b6 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d5,h9] at q;rw[q] at p;rw[y6,p];simp};{simp only[N9,i6,i7,d5,N7,f8] at p ⊢;rw[u5];cases t:beq (lor (a6 (b6 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[M4 _ _ o];dsimp only[o4,Nat.add];have q:a6 (d5 c true a b::b6 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d5,f8] at q;rw[q] at p;rw[y6,p];simp}
lemma M8 {j f i l c m p:ℕ}(d:aa){t g h e:W H}{a b:H}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA false ((if d then O5 j c (shiftRight c 5) p (e8 j f i l c m).fD1 else O2 c (shiftRight c 5) p (e8 j f i l c m).fD1) a b (lor (c4 g) (c4 h)) (c4 e) g h (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c4 g) (c4 h)) (c4 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=n5 j f i l c m p d a b t (b6 g h e):=by have hr:=F1 o;have r:=t4 (d5 c d a b) (b6 g h e);have s:lor (d5 c d a b).s0 (a6 (b6 g h e))=a6 (d5 c d a b::b6 g h e):=rfl;have q:=Bi j f i l c m (d5 c d a b).tt (i7 p d a b) (d5 c d a b::b6 g h e) (by simp;omega);cases d;{simp only[n5,i6,i7,d5,O2,h9] at r s q ⊢;rw[w6];cases beq (lor (c4 (b6 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[M2 _ o];dsimp only[o3,Nat.add];rw[r,s,y6,q];simp};{simp only[n5,i6,i7,d5,O5,f8] at r s q ⊢;rw[w6];cases beq (lor (c4 (b6 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[M4 _ _ o];dsimp only[o4,Nat.add];rw[r,s,y6,q];simp}
lemma B4 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W H}{a b:H}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=true->a6 ws=f):(if i then H5 g f c (shiftRight c 5) pz h (e8 g d e f c m).fTight (e8 g d e f c m).fD0 (e8 g d e f c m).fD1 else H3 f c (shiftRight c 5) pz h (e8 g d e f c m).fTight (e8 g d e f c m).fD0 (e8 g d e f c m).fD1) a b (lor (c4 o) (c4 p)) (c4 j) o p (O j) (if i then lor a.tt b.tt else land a.tt b.tt)=l8 g d e f c m pz h i a b ws (b6 o p j):=by have hrl:=F1 a3;set w:=d5 c i a b;set r:=b6 o p j;set l:=i7 pz i a b;have a1:=Hl f w a o p j;have a0:=Hl f w b o p j;have a4:=t4 w r;have b1:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have z:=Bi g d e f c m w.tt l (w::r) (by simp;omega);have y:=N3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=N3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=y6 w r;have s:=B7 w a r;have q:=B7 w b r;have t:=Av w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(i6 g c i a b ws&&(e8 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (O (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&i6 g c i a b ws&&c8 g d e f c (m+2) true w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:a6 (w::a::b::r)=f:=by{rw[j2,Ai,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(B2 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,l8,i6,i7,d5,H3,Bn,Jj,h9] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w6];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,C4,M2 _ a3,o3,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Mv _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,l8,i6,i7,d5,H5,Br,Jo,f8] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w6];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,C4,M4 _ _ a3,o4,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Mv _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma As {l f i j c m s:ℕ}(d:aa){v g h e:W H}{a b:H}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA false ((if d then Ck l j c (shiftRight c 5) s (e8 l f i j c m).fD0 else Cd j c (shiftRight c 5) s (e8 l f i j c m).fD0) a b (lor (c4 g) (c4 h)) (c4 e) g h (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c4 g) (c4 h)) (c4 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=E2 l f i j c m s d a b v (b6 g h e):=by have hr:=F1 r;have q:=Hk j (d5 c d a b) g h e;have t:lor (d5 c d a b).s0 (a6 (b6 g h e))=a6 (d5 c d a b::b6 g h e):=rfl;have p:=y6 (d5 c d a b) (b6 g h e);have o:=N3 l f i j c m (d5 c d a b).tt (i7 s d a b) (d5 c d a b::b6 g h e) (by simp;omega);cases d;{simp only[E2,i6,i7,d5,Cd,h9] at q t p o ⊢;rw[w6,q,M2 _ r];simp only[o3,t,p,o,f3,C4];ac_rfl};{simp only[E2,i6,i7,d5,Ck,f8] at q t p o ⊢;rw[w6,q,M4 _ _ r];simp only[o4,t,p,o,f3,C4];ac_rfl}
lemma Im {e d f g c m ls pz:ℕ}{t:W H}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,i9 ls a.tt b.tt (d5 c h a b).tt=true/\w7 e d f g c m pz h a b t (b6 q s i)=true;(T0 e g c (shiftRight c 5) ls pz (e8 e d f g c m).fTight (e8 e d f g c m).fD0 (O t)=true->Ex)/\((t.map H.tt).Nodup->Ex->T0 e g c (shiftRight c 5) ls pz (e8 e d f g c m).fTight (e8 e d f g c m).fD0 (O t)=true):=by unfold T0;apply Id ls t _ _ (fun h a b r=>w7 e d f g c m pz h a b t r);intro h q a s b i a2;have:=F1 a2;set w:=d5 c h a b;set r:=b6 q s i;set p:=i7 pz h a b;set fr:=i6 e c h a b t;have a3:∀ (x:H) (px:ℕ),AA false (AA false (fr&&(e8 e d f g c m).fTight w.tt px g (O (w::x::r))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&c8 e d f g c (m+2) true w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(B2 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Ia hb] at hf;rw[hf];simp};have a1:=Hk g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=N3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=y6 w r;have l:=B7 w a r;have j:=B7 w b r;have h0:lor w.s0 (a6 r)=a6 (w::r):=rfl;have y:=Cu e c h a2;cases h;{simp only[w7,w,r,p,fr,i6,i7,d5,h9] at a1 a0 z o v l j h0 y ⊢;rw[w6,u5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,y,v,l,j];rw[h0,a0,z,a1,o];simp only[C4];ac_rfl};{simp only[w7,w,r,p,fr,i6,i7,d5,f8] at a1 a0 z o v l j h0 y ⊢;rw[w6,u5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,y,v,l,j];rw[h0,a0,z,a1,o];simp only[C4];ac_rfl}
lemma Hv {f d e g c m ls pz:ℕ}{j:W H}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,i9 ls a.tt b.tt (d5 c h a b).tt=true/\I3 f d e g c m j.length pz h a b j (b6 v y l)=true;(H2 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e8 f d e g c m).fTight (e8 f d e g c m).fMono (O j)=true->Ex)/\((j.map H.tt).Nodup->Ex->H2 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e8 f d e g c m).fTight (e8 f d e g c m).fMono (O j)=true):=by unfold H2;apply Id ls j _ _ (fun h a b r=>I3 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=F1 a3;set w:=d5 c h a b;set r:=b6 v y l;set i:=i7 pz h a b;set fr:=i6 f c h a b j;have hD:AA false (fr&&(e8 f d e g c m).fMono w.tt i (sub j.length 1) g (O (w::r))) (beq (lor (a6 r) w.s0) g)=(beq (lor (a6 r) w.s0) g&&fr&&c8 f d e g c (m+2) false w.tt i (w::r)):=by{cases hb:beq (lor (a6 r) w.s0) g;simp;have hm:a6 (w::r)=g:=(bd _ _).trans (beq_eq.mp hb);have hf:=B5 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:H) (px:ℕ),AA false (AA false (fr&&AA ((e8 f d e g c m).fMono w.tt px j.length g (O (w::x::r))) ((e8 f d e g c m).fTight w.tt px g (O (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&c8 f d e g c (m+2) false w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Ia hb,Is (by simp;omega) b0];simp};have s:AA false (AA false (fr&&AA ((e8 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (a6 (w::a::b::r)) (O (w::a::b::r))) ((e8 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (a6 (w::a::b::r)) (O (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&c8 f d e g c (m+2) false w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Is (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=y6 w r;have p:=B7 w a r;have o:=B7 w b r;have q:=Av w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a0:=Cu f c h a3;cases h;{simp only[I3,w,r,i,fr,i6,i7,d5,h9] at hD a2 a1 s z p o q t a0 ⊢;rw[u5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[I3,w,r,i,fr,i6,i7,d5,f8] at hD a2 a1 s z p o q t a0 ⊢;rw[u5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f3,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Bo {f d e i c m o pz:ℕ}(g:aa){ws p q l:W H}{a b:H}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=i7 pz g a b;let r5:=e8 f d e i c m;AA false (U8 f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (c4 p) (c4 q)) (c4 l) p q (O l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=U5 f d e i c m o pz g a b ws (b6 p q l):=by have hrl:=F1 a2;set w:=d5 c g a b;set r:=b6 p q l;set j:=i7 pz g a b;set fr:=i6 f c g a b ws;have hD:=Jn f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Bp f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Bp f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((e8 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (a6 (w::a::b::r)) (O (w::a::b::r))) ((e8 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (b9 (w::a::b::r)) (O (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA false ((e8 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (O (w::a::b::r))) (N5 i (O (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then i1 i (w::a::b::r)&&c8 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r) else c8 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[h9];exact Bp (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Ul,C4,N3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[U5,U8];rw[w6];cases beq (land j c) c;simp;simp only[ai,f3,Cu f c g a2];have a1:=y6 w r;have t:=B7 w a r;have s:=B7 w b r;have v:=Av w a b r;have b2:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a4:=Jf w a r;have a3:=Jf w b r;have y:=Ux w a b r;dsimp only[w,r,j,fr,d5] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[C4];ac_rfl
lemma Vr (d:aa){e f c:W H}:lor (lor (a9 d e) (a9 d f)) (a9 d c)=a9 d (b6 e f c):=by cases d;rw[<- j2,<- j2,<- j2,<- j2];exact u5;rw[<- I2,<- I2,<- I2,<- I2];exact w6
lemma D9 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W H)(a b:H)(q:aa)(P:f9->aa):(m6 t m j d f p ls pz ws a b (d6 d a) (d6 d b) (lor (a9 d v) (a9 d y)) (b6 v y s) s q).any P=true<->let w:=d5 j q a b;let o:=i7 pz q a b;let r:=b6 v y s;let z:=a9 d r;let bD:=lor z (d6 d w);i9 ls a.tt b.tt w.tt=true/\beq (land o j) j=true/\i6 t j q a b ws=true/\((ble (sub p 1) f=true/\beq bD m=true/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=true/\(if d&&beq p f then i1 m (w::r)=true/\P ⟨w.tt,o,w::r⟩=true else P ⟨w.tt,o,w::r⟩=true))\/(ble p f=true/\beq (land (sub o a.c) j) j=true/\((d&&beq p f)||beq (lor bD (d6 d a)) m)=true/\(!(d&&beq (succ p) f)||t7 m z w.s0 w.a0 a.s0 a.a0)=true/\(if d&&beq p f then beq (a9 false (w::a::r)) m=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else if d&&beq (succ p) f then i1 m (w::a::r)=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else P ⟨w.tt,sub o a.c,w::a::r⟩=true))\/(ble p f=true/\beq (land (sub o b.c) j) j=true/\((d&&beq p f)||beq (lor bD (d6 d b)) m)=true/\(!(d&&beq (succ p) f)||t7 m z w.s0 w.a0 b.s0 b.a0)=true/\(if d&&beq p f then beq (a9 false (w::b::r)) m=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else if d&&beq (succ p) f then i1 m (w::b::r)=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else P ⟨w.tt,sub o b.c,w::b::r⟩=true))\/(ble (succ p) f=true/\beq (land (sub (sub o a.c) b.c) j) j=true/\(if d&&beq (succ p) f then beq (a9 false (w::a::b::r)) m=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else if d&&beq (succ (succ p)) f then i1 m (w::a::b::r)=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true))):=by dsimp only;unfold m6;have h1:∀ (c:aa) (l:W f9),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W H),(if c then w9 m e g i h l else []).any P=true<->c=true/\(if e then beq (a9 false l) m=true/\P ⟨i,h,l⟩=true else if g then i1 m l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[Vn]};cases q<;>(simp only[d5,i7,i6,ac,↓reduceIte,h1,any_append,ad,h2,Vr];cases d<;>simp only[d6,ac,↓reduceIte,BD,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Ht {h d f o c m q p:ℕ}{i j l e:W H}{a b:H}(g:aa)(r:i.length=m+4):(i9 q a.tt b.tt (d5 c g a b).tt=true/\N9 h d f o c m p g a b i (b6 j l e)=true)<->(m6 h o c false (succ (succ (succ m))) i.length q p i a b (d6 false a) (d6 false b) (lor (a9 false j) (a9 false l)) (b6 j l e) e g).any (fun s=>c8 h d f o c (m+2) false s.ls s.pz s.ws)=true:=by rw[D9];dsimp only;simp only[N9,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),z6 (by omega:succ (succ (succ m)) < i.length),z6 (by omega:succ (succ (succ m)) < succ i.length),d6,j2,ac,↓reduceIte,BD,ah,aj,true_and,false_and,or_false,af];tauto
lemma Ic {h d f l c m r q:ℕ}{o i j e:W H}{a b:H}(g:aa)(p:o.length<=m+3):(i9 r a.tt b.tt (d5 c g a b).tt=true/\I3 h d f l c m o.length q g a b o (b6 i j e)=true)<->(m6 h l c false (succ (succ (succ m))) o.length r q o a b (d6 false a) (d6 false b) (lor (a9 false i) (a9 false j)) (b6 i j e) e g).any (fun s=>c8 h d f l c (m+2) false s.ls s.pz s.ws)=true:=by rw[D9];dsimp only;simp only[I3,O1 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,d6,j2,ac,↓reduceIte,BD,ah,aj,ak,true_and,af,ad];tauto
lemma Io {i d g o c m q p:ℕ}{e j l f:W H}{a b:H}(h:aa)(r:succ e.length < m+3):(i9 q a.tt b.tt (d5 c h a b).tt=true/\U5 i d g o c m e.length p h a b e (b6 j l f)=true)<->(m6 i o c true (succ (succ (succ m))) e.length q p e a b (d6 true a) (d6 true b) (lor (a9 true j) (a9 true l)) (b6 j l f) f h).any (fun s=>c8 i d g o c (m+2) true s.ls s.pz s.ws)=true:=by rw[D9];dsimp only;simp only[U5,O1 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),k6 (by omega:e.length≠succ (succ (succ m))),k6 (by omega:succ e.length≠succ (succ (succ m))),d6,I2,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma E0 {g c d j e m p:ℕ}{i f:aa}{a b:H}{o r:W H}(h:n5 g c d j e m p f a b o r=true):l8 g c d j e m p i f a b o r=true:=by unfold n5 at h;unfold l8;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma Tq {g c d i e m o:ℕ}{f:aa}{a b:H}{l r:W H}(h:E2 g c d i e m o f a b l r=true):w7 g c d i e m o f a b l r=true:=by unfold E2 at h;unfold w7;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Bd {h d f i c m o z:ℕ}(e:aa){q j l g:W H}{a b:H}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=e8 h d f i c m;let t:=shiftRight c 5;v3 i z e (if e then O5 h c t o p.fD1 else O2 c t o p.fD1) (if e then H5 h i c t o false p.fTight p.fD0 p.fD1 else H3 i c t o false p.fTight p.fD0 p.fD1) a b (lor (c4 j) (c4 l)) (c4 g) j l (O g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (n5 h d f i c m o e a b q (b6 j l g)) (l8 h d f i c m o false e a b q (b6 j l g)) (beq b.tt z)) (l8 h d f i c m o false e a b q (b6 j l g)) (beq a.tt z):=by have y:=@M8 h d f i c m o e q j l g a b r s;have v:=@B4 h d f i c m o false e q j l g a b r s (by simp);cases e;{simp only[h9] at y v ⊢;dsimp only[v3,h6];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[v3,h6];rw[y,v]}
lemma Be {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W H}{a b:H}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=e8 h d f i c m;let t:=shiftRight c 5;q8 i v1 z e (if e then O5 h c t o q.fD1 else O2 c t o q.fD1) (if e then H5 h i c t o false q.fTight q.fD0 q.fD1 else H3 i c t o false q.fTight q.fD0 q.fD1) a b (lor (c4 j) (c4 l)) (c4 g) j l (O g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (n5 h d f i c m o e a b p (b6 j l g)) (AA (n5 h d f i c m o e a b p (b6 j l g)) (l8 h d f i c m o false e a b p (b6 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (n5 h d f i c m o e a b p (b6 j l g)) (l8 h d f i c m o false e a b p (b6 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@M8 h d f i c m o e p j l g a b r s;have v:=@B4 h d f i c m o false e p j l g a b r s (by simp);cases e;{simp only[h9] at y v ⊢;dsimp only[q8,h6];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[q8,h6];rw[y,v]}
lemma Hn (j l i e r t s:ℕ)(q:W H)(P:f9->aa):∀ g f,(o2 j l i e r t s q g f (a6 f)).any P=true<->∃ d a c,g=d.reverse++a::c/\(E9 j l i e r t s q a (a6 (d++f)) ((d++f).reverse++c) c).any P=true:=by intro g;induction g with | nil=>intro f;simp only[o2,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[o2,any_append,ad,J4,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases B6 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[ck] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma We (i g l t c m:ℕ)(p:aa×f9):c8 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=true->(k4 g p.2.ws||(p4 i t c (succ (succ m)) p).any (fun q=>c8 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold c8 at h;dsimp only at h;rw[E7,x5] at h;rw[ad];cases d0:k4 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=e8 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->Z->aa),z.length<=m+3->(a1=true->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (a6 r) (O r)=c8 i g l t c (m+2) false c0 b4 r)->(a1=true->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (a6 r) (O r)=c8 i g l t c (m+2) false c0 b4 r)->q5 i t c (a6 z) ls pz a1 nD nK (O z)=true->(o2 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>c8 i g l t c (m+2) false s.ls s.pz s.ws)=true:=by{intro a1 nD nK l2 f7 r1 r0 hu;unfold q5 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Ix _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Jc i t c ls pz a1 nD nK hs] at hh;apply (Hn _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold E9;simp only[a0,b1,r2,j2,ag,ac,↓reduceIte,any_append,Jr,List.any_cons,any_nil,BY,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (f7 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:m9),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i9 ls a.tt b.tt (d5 c e a b).tt=true->(if e then v else y) a b (lor (c4 j) (c4 o)) (c4 f) (lor (a6 j) (a6 o)) (a6 f) j o (O f) (d5 c e a b).tt=true->(m6 i t c d (succ (succ (succ m))) z.length ls pz z a b (d6 d a) (d6 d b) (lor (a9 d j) (a9 d o)) (b6 j o f) f e).any (fun s=>c8 i g l t c (m+2) d s.ls s.pz s.ws)=true)->q2 ls y v (O z)=true->(l9 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>c8 i g l t c (m+2) d s.ls s.pz s.ws)=true:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(v9 ..).1 l3;apply (B1 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨false,i0 false a b j o f hs a0 hy⟩;exact⟨true,i0 true a b j o f hs a0 hv⟩};have b0:z.length=m+4->(e8 i g l t c (succ m)).fTight ls pz (a6 z) (O z)=true->(if beq (a9 false z) t then (l9 i t c false (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(false,s)) else []).any (fun q=>c8 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=true:=fun f0 ht=>by{dsimp only[e8] at ht;cases a4:beq (a6 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[If] at ht;rw[<- j2,a4];simp only[f8,AT,bj];exact a3 false _ _ (fun e a b j o f hs a0 h1=>(Ht e f0).mp ⟨a0,by cases e<;>exact (Az _ f0 hs).symm.trans h1⟩) ht};unfold p4;rw[x5];cases nb;{simp only[ah,aj,f8] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[e8] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (a6 z) t=true/\H2 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (O z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,H4 g h1,d0] at h;exact Bc h;simp only[k6 h1] at h;exact Bc h};rw[<- j2,m1.1];simp only[f8,AT,bj];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Hv b2).1 m1.2;apply (B1 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Ic e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bj,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[e8] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:O3 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (a6 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (O z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,H4 g h1,d0] at h;exact h;simp only[k6 h1] at h;exact h};unfold O3 at k2;rw[f3,ad] at k2;rcases k2 with hb | hu;{left;rw[o8] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>(Io e e4).mp ⟨a0,by cases e<;>exact (Bo _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 true _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact B5 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact B5 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[e8] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=true->a6 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i9 ls a.tt b.tt (d5 c e a b).tt=true->l8 i g l t c m pz d3 e a b z (b6 j o f)=true->(m6 i t c true (succ (succ (succ m))) z.length ls pz z a b (d6 true a) (d6 true b) (lor (a9 true j) (a9 true o)) (b6 j o f) f e).any (fun s=>c8 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[D9];dsimp only;simp only[l8,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[O1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),k6 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),d6,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [Ai,<- hs,l1 p2],he⟩))⟩}};have c2:q5 i t c (a6 z) ls pz true (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (O z)=true->(o2 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>c8 i g l t c (m+2) false s.ls s.pz s.ws)=true:=fun hu=>c1 true _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=B5 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(B2 i g l t c m _ _ r (by omega)).1) hu;unfold Cg at h;cases a4:beq (a6 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Ke] at h;cases hf:z.filter (fun w=>!h8 (xor t (b9 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[f3,ad] at h;rcases h with hb | hu;{left;rw[o8] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>exact (B4 false _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[f3,ad] at h;rcases h with hb | hu;{left;rw[Jp,o8] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Bd _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact E0 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Jq,o8] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Be _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases v8:beq b.tt u1.tt<;>simp only[t3,t2,t0,v8] at d1<;>first | exact E0 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[T8,o8] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (E0 (by cases e<;>exact (M8 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[f3,ad] at h;rcases h with hb | hu;{left;rw[o8] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 true (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (B4 true _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[e8] at h;have g0:=beq_eq.mp h3;unfold Cf at h;rw[f3,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i9 ls a.tt b.tt (d5 c e a b).tt=true->w7 i g l t c m pz e a b z (b6 j o f)=true->(m6 i t c true (succ (succ (succ m))) z.length ls pz z a b (d6 true a) (d6 true b) (lor (a9 true j) (a9 true o)) (b6 j o f) f e).any (fun s=>c8 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun e a b j o f _ a0 hP=>by{rw[D9];dsimp only;simp only[w7,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[O1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),k6 (by omega:succ z.length≠succ (succ (succ m))),d6,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[S5,u5];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[S5,u5];exact k3,he⟩))⟩}};cases a4:beq (a6 z) t;{rw[a4] at hb;rw[T8,o8] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (Tq (by cases e<;>exact (As _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Im g0).1 hb;apply (B1 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 false _ _ b2 (by simp) (fun _ _ r hr=>(B2 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[f8];exact b0 (beq_eq.mp h4) h}}
lemma Hs (e c f g d m:ℕ)(o:W (aa×f9))(j:o.all (fun p=>!k4 c p.2.ws)=true)(i:(o.flatMap (p4 e g d (succ (succ m)))).all (fun q=>!c8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=true):o.all (fun p=>!c8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by rw[bk] at j i ⊢;intro p s;have y:k4 c p.2.ws=false:=by{simpa using j p s};rw[cc];cases h:c8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=We e c f g d m p h;rw[y,ak,bp] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (p4 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma M3 (f c e g d l:ℕ)(j:W f9)(i:j.all (fun s=>!k4 c s.ws)=true)(h:(j.flatMap (fun s=>p4 f g d (succ (succ l)) (true,s))).all (fun q=>!c8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=true):j.all (fun s=>!c8 f c e g d (succ (succ (succ l))) true s.ls s.pz s.ws)=true:=by have m:=Hs f c e g d l (j.map (fun s=>(true,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def f4 (a:W H):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def v4 (c a b e:ℕ)(d:W H):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (f4 d)) a) a&&beq (a9 (!beq d.length (e+1)) d) c&&(if beq d.length e then i1 c d else true)
end FastEval
section Soundness
def O4 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure c7 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o6 pairs w.tt
 hhi:w.hi=o5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n8 lanes.length^^^w.c
lemma t1 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:H}(e:c7 M d c w):O4 w.c c.length (fun l=>f5 (c.getD l (0,0)).1 w.tt=true):=by refine⟨e.hc ▸ p7 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,u7];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Bz p n;refine⟨m,fun g=>(y7 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma l6 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c7 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else false:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,p9,p8];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma l7 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c7 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else false:=by rw[e.hs1,e.hlo,e.hhi,aq,p9,p8];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma u4 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c7 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else false:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,p9,p8];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma Uy {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c7 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Xg {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c7 M d c a)(f:c7 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;c7 M d c ⟨y,o,v,t,m,z,s,r,q,n8 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[y8,e.sub,f.sub]};{rw[e.hlo,f.hlo,Xa]};{rw[e.hhi,f.hhi,Wy]};{refine⟨p7 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[u7];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Bz u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y8];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BQ]}};{refine⟨r7 e.hb.1,fun l g=>?_⟩;rw[w4];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=T7 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y8,uP (j i).1,vP (j i).2,ce]}
lemma Ye {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c7 M d c a)(f:c7 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;c7 M d c ⟨y,o,v,t,m,z,s,r,q,n8 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[C0,e.sub,f.sub]};{rw[e.hlo,f.hlo,Xw]};{rw[e.hhi,f.hhi,Xj]};{refine⟨r7 e.ha.1,fun l g=>?_⟩;rw[w4];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=T7 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[C0,uP (j i).1,vP (j i).2];rfl};{refine⟨p7 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[u7];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Bz u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[C0];rcases j i with h | h;{rw[uP h,bd,N2 (by rw[be,ce])]};{rw[vP h,N2 (by rw[be,ce])]}}
lemma Xh {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:H}(j:∀ o ∈ c,M.testBit o.1=true/\M.testBit o.2=true)(f:∀ p ∈ d,p.1&&&M=p.1)(e:c7 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;c7 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,Xb (fun o h=>(j o h).1)]};{rw[e.hhi,Wz (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,p9,p8];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[H6 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[H6 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,bd]};{exact e.hnc}
lemma Vo {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:c7 M j c a)(q:c7 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=c5 r l)(a0:∀ l < c.length,c5 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:H),c7 M j c w->∀ l < c.length,¬(c5 w.a l=1/\c5 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cn,co e];exact bu e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Ah c.length r (a.c&&&b.c) o (r7 (t1 i).1) (fun l e=>by
  rw[w4];have h0:=a0 l e;have h1:=((t1 i).2 l e).1;have h2:=((t1 q).2 l e).1;have h3:=(T7 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=m5 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=m5 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact Tm c.length _ _ t.1 s.1 (fun l e=>by
   change c5 (r - d) l=c5 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l)/\c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l) /\
   c5 a.c l=c5 a.a l|||c5 a.b l/\c5 b.c l=c5 b.a l|||c5 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Js,Ho _ _ e,u7],
   by rw[q.hnc,q.hc,Js,Ho _ _ e,u7],
   by rw[i.hc,u7],by rw[q.hc,u7]⟩
 cases m<;>simp only[↓reduceIte,ac,g6,g3]
 . exact b0 _ _ (p7 (r7 i.ha.1) (r7 q.ha.1))
    (p7 (p7 i.ha.1 q.ha.1) (r7 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[u7,w4,e1,e2,e3,e4] using Va (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (p7 (r7 i.hb.1) (r7 q.hb.1))
    (p7 (r7 i.ha.1) (p7 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[u7,w4,e1,e2,e3,e4] using Vl (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma Sy {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(h:c7 M d c a)(g:c7 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;c5 (a.c&&&b.c) l<=c5 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,w4,u7];{exact Tl o m j i};{exact Tz o m j i}
lemma Wv (M p q a b z:ℕ)(c:z ∈ d7 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[d7,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Xf (M p q:ℕ)(e:M.testBit p=true)(d:M.testBit q=true)(a z:ℕ)(c:z ∈ e6 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[e6,ba,bb] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma I4 (M p q a b z:ℕ)(c:z ∈ d7 M a b)(d:z.testBit p=true/\z.testBit q=false):(a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by simp only[d7,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Wl (M p q a b z:ℕ)(c:z ∈ d7 M a b)(d:z.testBit p=false/\z.testBit q=true):(a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by simp only[d7,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma M7 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){nu:ℕ}{s:W ℕ}{m:W H}(j:∀ w ∈ m,c7 M c g w)(h:g1 (d7 M) (e6 M) e nu s (m.map H.tt).toFinset):a9 true m=2^c.length - 1:=by apply ao;intro r;rw[j8,ap];by_cases l:r < c.length;{simp only[l,decide_true,bp];have f:=y _ (bu l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=Sn (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (Wv M c[r].1 c[r].2) (Xf M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=true;rw[l7 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(d6 true w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=true at i;rw[l7 (j w p)] at i;simp[l] at i}}
lemma Am {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){v:W ℕ}{m:W H}(i:∀ w ∈ m,c7 M c f w)(h:g1 (d7 M) (e6 M) e 0 v (m.map H.tt).toFinset):a9 false m=2^c.length - 1:=by apply ao;intro r;rw[j8,ap];by_cases j:r < c.length;{simp only[j,decide_true,bp];have l:=z _ (bu j);have q:e.testBit c[r].1=true/\e.testBit c[r].2=false:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=So (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) q (I4 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=true;rw[l6 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(d6 false w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[l6 (i w p)] at g;simp[j] at g}}
lemma G9 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=true/\d.testBit q.1=true/\M.testBit q.2=true/\d.testBit q.2=false){k nu:ℕ}{v:W ℕ}{i:W H}(p:(i.map H.tt).Nodup)(l:∀ w ∈ i,c7 M c f w)(h:g1 (d7 M) (e6 M) d nu v (i.map H.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):a9 false i=2^c.length - 1:=by have e:=n2 h;rw[br p,bt,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[j8,ap];by_cases m:r < c.length;{simp only[m,decide_true,bp];have o:=hp _ (bu m);have y:d.testBit c[r].1=true/\d.testBit c[r].2=false:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Ak (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) y (I4 M c[r].1 c[r].2) h (by rw[br p,bt,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=true;rw[l6 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(d6 false w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[l6 (l w s)] at g;simp[m] at g}}
lemma Hh {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\f.testBit pq.1=true/\M.testBit pq.2=true/\f.testBit pq.2=false):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),g1 (d7 M) (e6 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=true/\w.testBit c[r].2=false)\/(∃ w ∈ S,w.testBit c[r].1=false/\w.testBit c[r].2=true):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=n2 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BR,AJ l1] at hc;have:=cm b d;omega};{rw[AJ k3] at hc;have:=cm a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bm y];omega};refine⟨s,∅,cv _,BO _,AU _,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Ak (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (I4 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{exact (I4 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bm (by simp[l0,j]),bm b1]};have g:(insert z d).card=zs.length:=by{rw[bm y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(aN.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(aN.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cq.mpr (by intro u p d2;rcases aN.mp p with rfl | h4;exact j (hY d2);rcases aN.mp h4 with rfl | h3;exact b1 (hY d2);exact cq.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cq.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bw a (bw b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (I4 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bw a (bw b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (Wl M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=n2 a0;rw[bm y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bm j]};have g:(insert z d).card=zs.length+1:=by{rw[bm y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bb.mp (ba.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Ak (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (I4 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{right;refine⟨a,cu _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Ig {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W H)(f:∀ w ∈ ws,c7 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map H.tt).toFinset)(hS:S ⊆ (ws.map H.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=true/\u.testBit c[r].2=false)\/(∃ u ∈ S,u.testBit c[r].1=false/\u.testBit c[r].2=true)):i1 (2^c.length - 1) ws=true:=by rw[H9,af];set c2:=2^c.length - 1;set d:=c2^^^b9 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=true:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=false:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[g6,ch,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(b9 ws).testBit r=false:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(b9 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[l6 (f w j)] at p;split_ifs at p with h;rw[af,cc] at p;have m:w.s1.testBit r=true:=by{rw[l7 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (G7 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=G7 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[u4 (f w j)] at q;split_ifs at q with h;rw[af,cc] at q;have m:w.s1.testBit r=true:=by{rw[l7 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=G7 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (G7 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bk];intro w j;unfold h8;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cq.mp z (l false w j h1) (l true w j h2))};{rw[beq_eq];apply ao;intro r;rw[Ug,ap];by_cases h:r < c.length;{simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=true:=beq_eq.mpr (by by_contra b0;exact cq.mp z y (l true w j b0));unfold w8;simp only[a0,f8];by_cases a1:beq (land d w.s0) 0=true;{simp only[a1,f8];rw[l7 (f w j)];simp[h,e,i]};{simp only[a1,h9];rw[l6 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=true:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l false w j b0));unfold w8;simp only[a1,f8];by_cases a0:beq (land d w.a0) 0=true;{simp only[a0,f8];rw[l7 (f w j)];simp[h,e,i]};{simp only[a0,h9];rw[u4 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(w8 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bp.mp ha;unfold w8 at t;split_ifs at t;{rw[l7 (f w j)] at t;simp[h] at t};{rw[u4 (f w j)] at t;simp[h] at t};{rw[l6 (f w j)] at t;simp[h] at t}}}}
lemma Aj {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=true/\c.testBit v.1=true/\M.testBit v.2=true/\c.testBit v.2=false){k nu:ℕ}{q:W ℕ}{i:W H}(m:(i.map H.tt).Nodup)(j:∀ w ∈ i,c7 M e l w)(h:g1 (d7 M) (e6 M) c nu q (i.map H.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):i1 (2^e.length - 1) i=true:=by have f:=n2 h;rw[br m,bt,hc] at f;by_cases y:q.length+1=k;{have p:=G9 hp m j h (Nat.le_refl _) (by omega);refine Ig i j (i.map H.tt).toFinset ∅ (cv _) (BO _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[j8,ap] at g;simp only[hr,decide_true,bp] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=true at d;rw[l6 (j w z)] at d;simp only[hr,↓reduceDIte,af,cc] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Hh hp q nu (i.map H.tt).toFinset h (by rw[br m,bt,hc,s]);exact Ig i j R S hR hS o t}
lemma Hj {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=true/\d.testBit r.1=true/\M.testBit r.2=true/\d.testBit r.2=false){k nu:ℕ}{q:W ℕ}{j:W H}(m:(j.map H.tt).Nodup)(p:∀ w ∈ j,c7 M c l w)(h:g1 (d7 M) (e6 M) d nu q (j.map H.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map H.tt).toFinset/\S ⊆ (j.map H.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=true/\u.testBit c[i].2=false)\/(∃ u ∈ S,u.testBit c[i].1=false/\u.testBit c[i].2=true):=by have f:=n2 h;rw[br m,bt,z] at f;by_cases s:q.length+1=k;{have o:=G9 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map H.tt).toFinset,∅,cv _,BO _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[j8,ap] at g;simp only[t,decide_true,bp] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=true at e;rw[l6 (p w v)] at e;simp only[t,↓reduceDIte,af,cc] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Hh y q nu _ h (by rw[br m,bt,z];omega)}
lemma Uh {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\e.testBit pq.1=true/\M.testBit pq.2=true/\e.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{j:H}{r:W H}(b0:((j::r).map H.tt).Nodup)(s:∀ w ∈ j::r,c7 M c l w)(h:g1 (d7 M) (e6 M) e nu zs ((j::r).map H.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (a9 true r) j.s0) (2^c.length - 1)||beq (lor (a9 true r) j.a0) (2^c.length - 1))=true:=by obtain⟨R,S,hR,hS,v,a1⟩:=Hj hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,c7 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=true->j.tt ∉ S)->(y=false->j.tt ∉ R)->lor (a9 true r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[g3,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[f8];rw[l6 d];simp[q,p,o]};{left;rw[j8,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l7 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[u4 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[j8,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l7 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(a9 true r).testBit i=false:=by{rw[j8,BE];intro w t;change ¬ w.s1.testBit i=true;rw[l7 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[u4 d];simp[q]};{rw[l6 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g true (fun _=>cq.mp v a0) (by simp))};{exact inr (g false (by simp) (fun _=>a0))}
lemma Ui {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=true/\g.testBit pq.1=true/\M.testBit pq.2=true/\g.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{q s:H}{r:W H}(c1:((q::s::r).map H.tt).Nodup)(y:∀ w ∈ q::s::r,c7 M e t w)(h:g1 (d7 M) (e6 M) g nu zs ((q::s::r).map H.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):t7 (2^e.length - 1) (a9 true r) q.s0 q.a0 s.s0 s.a0=true:=by obtain⟨R,S,hR,hS,j,a2⟩:=Hj hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,c7 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=true->q.tt ∉ S)->(b1=false->q.tt ∉ R)->(b2=true->s.tt ∉ S)->(b2=false->s.tt ∉ R)->lor (lor (a9 true r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[g3,g3,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[f8];rw[l6 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[f8];rw[l6 d];simp[p,o,m]};{left;left;rw[j8,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l7 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[u4 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[u4 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[j8,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l7 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(a9 true r).testBit i=false:=by{rw[j8,BE];intro w hw;change ¬ w.s1.testBit i=true;rw[l7 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[u4 c,u4 d];simp[p]};{rw[u4 c,l6 d];simp[p]};{rw[l6 c,u4 d];simp[p]};{rw[l6 c,l6 d];simp[p]}}};unfold t7;simp only[f3,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f true true (fun _=>cq.mp j z) (by simp) (fun _=>cq.mp j a0) (by simp)};{right;left;exact f true false (fun _=>cq.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f false true (by simp) (fun _=>z) (fun _=>cq.mp j a0) (by simp)};{right;right;right;exact f false false (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma An {M c:ℕ}{nb:aa}{t:W ℕ}{m:W H}(i:(m.map H.tt).Nodup)(h:g1 (d7 M) (e6 M) c nb.toNat t (m.map H.tt).toFinset)(b1:t.length<=1):u9 nb c (M^^^c) m=true:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=S2 i h;simp[u9,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bt H.tt,<- br i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[aN,bb] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[d7,ba,aN,bb] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[u9,f3,l,j,<- s]};{rcases r.1 with s | s;{simp only[u9,f3,ad,beq_eq,g6];left;rw[l,j,bf,<- s]};{simp only[u9,f3,ad,beq_eq,g3];right;rw[l,j,bd,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=S2 i hs';simp only[e6,ba,bb] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- BX] using this.symm};simp[u9,f3,hx,b2]}}}
lemma Ip {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W H}(u3:(ws.map H.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:g1 (d7 M) (e6 M) e nb.toNat zs (ws.map H.tt).toFinset)(hle:zs.length<=2):q7 nb M e (M^^^e) ws=true:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,ch] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ d7 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[d7] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=An u3 h h1;cases ws with | nil=>simp[u9] at l1 | cons a t =>{cases t with | nil=>simpa[q7,u9] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[u9,q7,f3,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[u9] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=n2 h;rw[br u3,bt,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 f7,a1.toNat+o.toNat<=nb.toNat/\m7 (d7 M) (e6 M) a1 (ws.map H.tt).toFinset z1 s1/\m7 (d7 M) (e6 M) o s1 z2 f7/\f7={e}:=by{rcases h with ⟨s1,⟨d1,⟨f7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨f7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨false,false,s1,f7,by simp,d1,d2,b1⟩};{exact⟨false,true,s1,f7,by simp;omega,d1,d2,b1⟩};{exact⟨true,false,s1,f7,by simp;omega,d1,d2,b1⟩};{exact⟨true,true,s1,f7,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,f7,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BN a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BN a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ d7 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[q7,f3,ad,beq_eq,g6,g3];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- BX] using (congrArg (M^^^·) h1).symm};simp only[q7,f3,ad,beq_eq,g6,g3,q9];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[q7,f3,ad,beq_eq,g6,g3,q9];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:ab ℕ) d;rw[bv] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:ab ℕ) d;have h2:=cm a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[q7,f3,ad,beq_eq,g6,g3];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def g5 (ws:W H)(l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma Te {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W H}(o:(h.map H.tt).Nodup)(j:∀ w ∈ h,c7 M d c w){l:ℕ}(y:l < c.length):g5 h l<=((h.map H.tt).toFinset.filter (fun t=>f5 (c.getD l (0,0)).1 t=true)).card:=by induction h with | nil=>simp[g5] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,c7 M d c x:=fun x s=>j x (ca _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(t1 f).2 l y;simp only[g5,bq,cr,BS,AV];have m:w.tt ∉ (e.map H.tt).toFinset.filter (fun t=>f5 (c.getD l (0,0)).1 t=true):=fun v=>hnd'.1 (au.mp (ba.mp v).1);by_cases p:f5 (c.getD l (0,0)).1 w.tt=true;{simp only[p,f8,bm m];unfold g5 at i;omega};{have q:c5 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def m8 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W H):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   k7 (d7 f) (e6 f) u un (g f) av /\
   (∀ w ∈ ws,g9 f av (w.tt&&&f)) /\
   c5 pz l+lb_l+g5 ws l=32+u+k
lemma Tp {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W H}(h:m8 c d k e o m)(hle:f<=e):m8 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma H0 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W H}(b2:(v.map H.tt).Nodup)(a1:∀ w ∈ v,c7 M j c w)(i:m8 avM_fn c k nu pz v)(b0:g1 (d7 M) (e6 M) d nu zs (v.map H.tt).toFinset)(hle:zs.length<=k):pz&&&h5 c.length=h5 c.length:=by rw[y5 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cn,co hl];exact bu hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map H.tt).toFinset,g9 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=Ad e q o zs nu (v.map H.tt).toFinset av b0 h;have f:=Iv r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (H7 f (by omega) a2)};have hfc:=Te b2 a1 hl;omega
lemma Tb {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W H}{a b:H}:∀ (p j:W H) (e:ℕ) (f:W H) (c:f9),(c ∈ m6 l o i d g s v t r a b (d6 d a) (d6 d b) (lor e (a9 d p)) (b6 m (p.reverse++j) f) f false\/c ∈ m6 l o i d g s v t r a b (d6 d a) (d6 d b) (lor e (a9 d p)) (b6 m (p.reverse++j) f) f true)->c ∈ C1 l o i d g s v t r a (d6 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[ci,C1,bg,BI,C2,g3,cl] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[cb,C1,bg];right;apply z (y::j) (lor e (d6 d y)) f c;simpa[ay,ax,p3,g3,bc] using q
lemma Tc {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W H}{a b:H}:∀ (o i:W H) (e:ℕ) (l f:W H) (c:f9),(c ∈ m6 j m h d g r t s q a b (d6 d a) (d6 d b) (lor (lor e (a9 d o)) (a9 d l)) (b6 (o.reverse++i) l.reverse f) f false\/c ∈ m6 j m h d g r t s q a b (d6 d a) (d6 d b) (lor (lor e (a9 d o)) (a9 d l)) (b6 (o.reverse++i) l.reverse f) f true)->c ∈ l9 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[ci,l9,bg,BI,C2,g3,cl] at p ⊢;left;exact Tb l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[cb,l9,bg];right;apply v (y::i) (lor e (d6 d y)) l f c;simpa[ay,ax,p3,g3,bc] using p
lemma Uo {i j g:ℕ}{f p r q:ℕ}{o:W H}{a:H}:∀ (l h:W H) (d:ℕ) (e:W H) (c:f9),c ∈ E9 i j g f p r q o a (lor d (a9 false l)) ((l.reverse++h).reverse++e) e->c ∈ o2 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[ci,o2,bg,BI,C2,g3,cl] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[cb,o2,bg];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,p3,d6,g3,bc] using m
lemma Ji {d c:W H}(e:d.Perm c)(l:ℕ):g5 d l=g5 c l :=
 (e.map _).sum_eq
lemma Sm {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W H}{a b nw:H}(t:aa)(i:c7 M k1 c a)(m:c7 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ d7 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:m8 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=c5 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,false=>b1 | true,false=>b1 - a.c | false,true=>b1 - b.c | true,true=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;m8 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,c5 b1 l<=62/\c5 b1 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by have f:=t1 i;have g:=t1 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact p7 (p7 i.ha.1 m.ha.1) (r7 i.hb.1)};{exact p7 (r7 i.ha.1) (p7 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,c5 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,w4,u7];{exact Uw (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact Uz (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,c5 (a.c&&&b.c) l<=1:=fun l e=>by{rw[w4];exact (T7 (f.2 l e).1 (g.2 l e).1).1};have l2:=Ah c.length pz (a.c&&&b.c) e2.1 (r7 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=m5 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=Sy i m t;have d:∀ l < c.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l/\c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c5 (a.c&&&b.c) l<=c5 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\k7 (d7 za) (e6 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),g9 za q (w.tt&&&za))/\c5 ((pz+(a.c&&&b.c)) - nw.c) l+s1+g5 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:g5 ws l=c5 a.c l+c5 b.c l+g5 r l:=by{rw[Ji y l];simp only[g5,bq,cr];omega};have s0:g5 (nw::r) l=c5 nw.c l+g5 r l:=by{simp only[g5,bq,cr]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},g9 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),g9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:c5 a.c l=0/\c5 b.c l=0;{have z1:c5 (a.c&&&b.c) l=0:=by{rw[w4,h0.1,h0.2];rfl};rcases Ik av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Ie c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Ii c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Bg (j w hw)),by omega⟩}};{have o1:c5 a.c l=1\/c5 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:g9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>S4 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>S4 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(Uv u2 t3).2 o1;rw[w4] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:H),x.c < 64^c.length->(∀ l < c.length,c5 x.c l<=1)->(x=a\/x=b)->m8 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have f7:=m5 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨f7.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[f7.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:g5 (nw::x::r) l=c5 x.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=m5 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=m5 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:g5 (nw::a::b::r) l=c5 a.c l+c5 b.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma Ss {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W H}{a nw:H}(d3:c7 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ e6 M a.tt)(y:ws.Perm (a::r))(q:m8 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=c5 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;m8 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c5 a1 l<=62/\c5 a1 l=c5 pz l - c5 a.c l):=by have e:=t1 d3;have d:=m5 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\k7 (d7 n) (e6 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),g9 n j (w.tt&&&n))/\c5 (pz - a.c) l+h4+g5 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cn,co g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:g5 ws l=c5 a.c l+g5 r l:=by{rw[Ji y l];simp only[g5,bq,cr]};have h3:g5 (nw::r) l=c5 a.c l+g5 r l:=by{simp only[g5,bq,cr,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},g9 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),g9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:c5 a.c l=0;{rcases Il (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Ie v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Ij v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Bg (i w hw)),by omega⟩}};{have t:g9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,H6 (z _ c3)];rcases (y7 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=m5 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:g5 (nw::a::r) l=c5 a.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[d.2 l g] at b0;omega}
lemma Sx {M:ℕ}{d j:W (ℕ×ℕ)}{i:W H}{a b:H}(e:aa)(l:∀ w ∈ i,c7 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (a6 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):a6 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[g3,g6,q9,an,al,aq] at f;rw[<- f];cases c:(a6 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=false:=by
    by_contra h1;have m:a.s0.testBit r=true:=by cases t:a.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[j2,j8,bp];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=false:=by
    by_contra h1;have m:b.s0.testBit r=true:=by cases t:b.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[j2,j8,bp];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,g6,g3,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Us {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c7 M c d a)(h:c7 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,g6,g3,q9,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Ut {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c7 M c d a)(h:c7 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,g6,g3,q9,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma S8 {g d e c:W H}{a b w:H}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ b6 d e c):w ∈ g:=by rw[f];unfold b6 at h;simp only[bg,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Ib {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W H}{a b k:H}{a0:aa}(j:∀ w ∈ q,c7 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:a9 false (d5 a1 a0 a b::k::b6 h i g)=2^c.length - 1):a6 q=2^c.length - 1:=by rw[j2];have ha:c7 M c e a:=j a (f ▸ by simp);have hb:c7 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,j8];by_cases p:r < c.length;{simp only[p,decide_true,bp];have m:(a9 false (d5 a1 a0 a b::k::b6 h i g)).testBit r=true:=by{rw[o,ap];simp[p]};rw[j8,bp] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases Us ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,S8 f s,d⟩}};{simp only[p,decide_false,BE];intro w y;change ¬ w.s0.testBit r=true;rw[l6 (j w y)];simp[p]}
lemma Sh (m:W H)(r:ℕ):(b9 m).testBit r=true<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=true/\t.s1.testBit r=true:=by induction m with | nil=>simp only[b9,ch,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[b9,an,al,ad,af,Bj,bp,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BB o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[ci] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[cb,ck] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma He {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W H}{a b g w:H}{q:aa}(o0:(ws.map H.tt).Nodup)(e2:∀ u ∈ ws,c7 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ b6 j l c)(y:h8 ((2^d.length - 1)^^^b9 ws) w=false):i1 (2^d.length - 1) (d5 o q a b::g::b6 j l c)=false:=by set p:=2^d.length - 1;have ha:c7 M d s a:=e2 a (a1 ▸ by simp);have hb:c7 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=S8 a1 v;have t:c7 M d s w:=e2 w c3;have i:(a::b::b6 j l c).map H.tt |>.Nodup:=by{have hp:List.Perm (a::b::b6 j l c) ws:=by{rw[a1];unfold b6;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BJ;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map H.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,ca _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(b6 j l c).map H.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=d5 o q a b::g::b6 j l c;have b2:∀ r,w.s1.testBit r=true->(b9 ws).testBit r=false->(b9 f).testBit r=false:=by{intro r b1 e3;by_contra htrue;have ht:(b9 f).testBit r=true:=by{cases h:(b9 f).testBit r<;>simp_all};rw[Sh] at ht;have z:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu l0=>G7 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=false:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=false:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(d5 o q a b).s1.testBit r=false:=by{cases h:(d5 o q a b).s1.testBit r with | false=>rfl | true =>{rcases Ut ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=false:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=d5 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,ci] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,cb,ci] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,cb] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,cb,ck] at a0;have a2:b6 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (S8 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (S8 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,bq,List.nodup_append,az,bg,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:h8 (p^^^b9 f) w=false:=by{unfold h8 at y ⊢;simp only[BK] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=true->w.s1.testBit r=true)->beq (land (p^^^b9 ws) e) 0=false->beq (land (p^^^b9 f) e) 0=false:=by{intro e o1 h4;have m1:land (p^^^b9 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^b9 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^b9 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[ch,g6,al];cases hm:e.testBit r;{simp};{simp only[BZ];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=l7 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=true:=by{simp[p,p0]};have h0':((p^^^b9 f)&&&e).testBit r=false:=by{rw[<- g6,hz',ch]};rw[al,hm,BZ,aq,e1] at h0';cases hd:(b9 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[H9];have d3:f.all (h8 (p^^^b9 f))=false:=by{rw[List.all_eq_false];exact⟨w,ca _ (ca _ v),by simp[c1]⟩};simp[d3]
lemma H1 {l d e c:W H}{a b w:H}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ b6 d e c:=by rw[f] at j;unfold b6;simp only[bg,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Hm {g:W H}(c:(g.map H.tt).Nodup){x y:H}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[bq,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma To {r p s m:W H}{a b i h:H}(f:(r.map H.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:H->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ b6 p s m,P w=true:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,H1 g (bs.mp d).1 h1.1 h1.2,(bs.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,H1 g (bs.mp c).1 h2.1 h2.2,(bs.mp c).2⟩};exfalso;have e:((r.filter P).map H.tt).Nodup:=f.sublist (List.filter_sublist.map H.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[bq,List.map_nil,az,BT] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,bq,AL,bq] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=true:=by{rw[<- Hm f (g ▸ (bs.mp c).1) (by simp) a0];exact (bs.mp c).2};have a2:P b=true:=by{rw[<- Hm f (g ▸ (bs.mp d).1) (by simp) q];exact (bs.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,ci] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,cb] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma Tn {m p q l:W H}{a b j i g:H}{us:W H}(s:(m.map H.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:H->aa)(r:m.filter P=j::i::g::us):∃ w ∈ b6 p q l,P w=true:=by have c:((m.filter P).map H.tt).Nodup:=s.sublist (List.filter_sublist.map H.tt);rw[r] at c;simp only[bq,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,H1 o (bs.mp f).1 c1.1 c1.2,(bs.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,H1 o (bs.mp e).1 c2.1 c2.2,(bs.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,H1 o (bs.mp d).1 z.1 z.2,(bs.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Jy {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c7 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=false:=by rw[e.hs1,e.hlo,e.hhi,aq,p9,p8];have f:¬ r < c.length:=by{omega};simp[f]
lemma Ao {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->Z->aa)(i:W H)(a4:∀ w ∈ i,c7 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (a6 r) (O r)=c8 M g l (2^d.length - 1) e (m+2) false v q r)(b3:c=true->∀ v q r,r.length=succ i.length->nK v q (a6 r) (O r)=c8 M g l (2^d.length - 1) e (m+2) false v q r)(h:(o2 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>c8 M g l (2^d.length - 1) e (m+2) false s.ls s.pz s.ws)=true):q5 M (2^d.length - 1) e (a6 i) ls pz c nD nK (O i)=true:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Hn _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold E9 at p;dsimp only at p;cases y:A0 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:q4 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Jr,List.any_cons,any_nil,BY,ble_eq.mpr c0,ai,<- c2,j2,ad] at p;have b1:beq (lor (a6 i) a.s1) t=true:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (a9 false z) (a9 false o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (a6 i) a.s1=t:=by{intro x hx d1;rw[j2];apply ao;intro r;rw[g3,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=true:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- g3,h,ap];simp[hr]);rw[<- hx] at b2;have c3:a9 false i|||a.s1=((a9 false z|||a9 false o)|||a.a0)|||a.s0:=by{rw[hs,w5,N0,p3,<- Uy qa];apply ao;intro j;simp only[an,d6];cases (a9 false z).testBit j<;>cases (a9 false o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,j8,l7 qa];have h0:i.any (fun w=>(d6 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=true;rw[l6 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold q5;apply (Ix _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Jc M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[j2] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[j2] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma Sc {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->Z->aa}{d:W H}{u1 u2:H}(a2:∀ w ∈ d,c7 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:h8 ((2^c.length - 1)^^^b9 d) u1=false)(a3:h8 ((2^c.length - 1)^^^b9 d) u2=false):q5 q (2^c.length - 1) m (a6 d) ls pz f nD nK (O d)=false:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,h8 (e^^^b9 d) u=false->∃ r,e.testBit r=true/\(a6 d).testBit r=false/\∀ a ∈ d,a≠u->a.s1.testBit r=false:=by{intro u hu hv;unfold h8 at hv;simp only[BK] at hv;have h4:∃ r,(land (e^^^b9 d) u.a0).testBit r=true:=by{by_contra k;push Not at k;have hz:land (e^^^b9 d) u.a0=0:=ao fun r=>by{rw[ch];cases h:(land (e^^^b9 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2};rcases h4 with ⟨r,hr⟩;rw[g6,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=true/\u.s0.testBit r=false:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=true->u.s1.testBit r=true:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=true:=by{have h3:r < c.length:=by{by_contra n;rw[Jy j r (cp n)] at g;cases g.1};change (2^c.length - 1).testBit r=true;rw[ap];exact decide_eq_true h3};have z:(b9 d).testBit r=false:=by{have h1':=hr.1;rw[s] at h1';cases hd:(b9 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=false:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (G7 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[j2,j8];cases h:d.any (fun w=>(d6 false w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[d6,g.2])};{have b1:=a2 a ha;rw[d6,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,f7,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (a6 d) a.s1) e=false:=fun a ha=>k6 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[g3,an,k2,e1 u1 h1 b0,f7] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[g3,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->I0 q e m (a6 d) ls pz f nD nK (O p) v p0=false:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[I0,O];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma Ur {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:f9)(f:(c.ws.map H.tt).Nodup)(i:∀ w ∈ c.ws,c7 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=c5 c.pz l)(a1:c.ws.length<=k+4):(k4 d c.ws||(p4 M (2^b2.length - 1) (h5 a4.length) (k+2) (nb,c)).any (fun q=>c8 M d g (2^b2.length - 1) (h5 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->c8 M d g (2^b2.length - 1) (h5 a4.length) (k+3) nb c.ls c.pz c.ws=true:=by intro h;set m:=2^b2.length - 1;set gd:=h5 a4.length;set r5:=e8 M d g m gd k;unfold c8;dsimp only;rw[E7,x5];rw[ad] at h;cases d2:k4 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold p4 at t;rw[x5] at t;have e0:c.ws.length=k+4->(if beq (a9 false c.ws) m then (l9 M m gd false (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(false,s)) else []).any (fun q=>c8 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=true->(e8 M d g m gd (succ k)).fTight c.ls c.pz (a6 c.ws) (O c.ws)=true:=fun i0 hk=>by{dsimp only[e8];cases a3:beq (a6 c.ws) m;rw[<- j2,a3] at hk;simp at hk;dsimp only;rw[<- j2,a3] at hk;simp only[f8,AT,bj] at hk;rw[If];obtain⟨o,a,p,b,j,z,e,v⟩:=(B1 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Ht e i0).mpr v;apply (v9 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Az false i0 z).trans hP⟩;exact inr ⟨y,(Az true i0 z).trans hP⟩};cases nb;{simp only[ah,aj,f8] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[e8];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (a6 c.ws) m=true/\H2 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (O c.ws)=true:=by{cases a3:beq (a6 c.ws) m;rw[<- j2,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- j2,a3] at t;simp only[f8,AT,bj] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(B1 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Ic e c0).mpr v;exact (Hv c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,H4 d h1,d2,l0.1];exact l0.2;simp only[k6 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bj,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[e8];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:O3 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (a6 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (O c.ws)=true:=by{unfold O3;rw[f3,ad];rcases t with hB | hU;{left;rw[o8];obtain⟨o,a,p,b,j,z,e,v⟩:=(B1 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Io e g0).mpr v;apply (v9 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Bo false rfl g0 z).trans hP⟩;exact inr ⟨y,(Bo true rfl g0 z).trans hP⟩};{right;exact Ao g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact B5 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact B5 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,H4 d h1,d2];exact k0;simp only[k6 h1];exact k0};{dsimp only[e8];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(o2 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>c8 M d g m gd (k+2) false s.ls s.pz s.ws)=true->q5 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (O c.ws)=true:=fun hU=>Ao g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=B5 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(B2 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (a6 c.ws) m->(l9 M m gd true (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>c8 M d g m gd (k+2) true s.ls s.pz s.ws)=true->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,i9 c.ls a.tt b.tt (d5 gd e a b).tt=true/\(n5 M d g m gd k c.pz e a b c.ws (b6 o p j)=true\/(l8 M d g m gd k c.pz d0 e a b c.ws (b6 o p j)=true/\(d0=true\/i1 m (d5 gd e a b::a::b6 o p j)=true\/i1 m (d5 gd e a b::b::b6 o p j)=true))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(B1 ..).mp hB;simp only[AE] at v;rw[D9] at v;dsimp only at v;simp only[k6 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),d6,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,f7,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold n5;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨f7,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:a9 false (d5 gd e a b::a::b::b6 o p j)=lor (a6 c.ws) (d5 gd e a b).s0:=by{rw[Ai,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have v8:b ∈ c.ws:=by{rw[z];simp};have k1:a6 c.ws=m:=Sx e i t0 v8 (beq_eq.mp (by rwa [<- l2]));have p0:d0=true:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (d5 gd e a b).s0=a9 false (d5 gd e a b::a::b::b6 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ b6 o p j->h8 (m^^^b9 c.ws) w=false->¬ (i1 m (d5 gd e a b::a::b6 o p j)=true\/i1 m (d5 gd e a b::b::b6 o p j)=true):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[He f i z (inl rfl) hw hv] at r0;cases r0};{rw[He f i z (inr rfl) hw hv] at k0;cases k0}};unfold Cg;cases a3:beq (a6 c.ws) m;{dsimp only[Nat.add];rw[Ke];cases hf:c.ws.filter (fun w=>!h8 (xor m (b9 c.ws)) w) with | nil =>{rw[f3,ad];rcases t with hB | hU;{left;rw[o8];apply (v9 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;have hK:=a0.elim E0 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(B4 false false a2 z (by simp)).trans hK⟩;exact inr ⟨y,(B4 false true a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[f3,ad];rcases t with hB | hU;{left;rw[Jp,o8];apply (v9 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (n5 M d g m gd k c.pz e a b c.ws (b6 o p j)) (l8 M d g m gd k c.pz false e a b c.ws (b6 o p j)) (beq b.tt u1.tt)) (l8 M d g m gd k c.pz false e a b c.ws (b6 o p j)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact E0 hd};{cases h0};{have s0:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by{by_contra hnot;push Not at hnot;have e3:=bs.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (H1 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Bd false a2 z).trans b4⟩;exact inr ⟨y,(Bd true a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:q5 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (O c.ws)=false:=by{have q0:((u1::u2::k3).map H.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map H.tt);have e3:=bs.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bs.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact Sc i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Jq,o8];apply (v9 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (n5 M d g m gd k c.pz e a b c.ws (b6 o p j)) (AA (n5 M d g m gd k c.pz e a b c.ws (b6 o p j)) (l8 M d g m gd k c.pz false e a b c.ws (b6 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (n5 M d g m gd k c.pz e a b c.ws (b6 o p j)) (l8 M d g m gd k c.pz false e a b c.ws (b6 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact E0 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=To f z (fun w=>!h8 (m^^^b9 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Be false a2 z).trans b4⟩;exact inr ⟨y,(Be true a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[T8,o8];apply (v9 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:n5 M d g m gd k c.pz e a b c.ws (b6 o p j)=true:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=Tn f z (fun w=>!h8 (m^^^b9 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(M8 false a2 z).trans hd⟩;exact inr ⟨y,(M8 true a2 z).trans hd⟩}}}};{rw[f3,ad];rcases t with hB | hU;{left;rw[o8];apply (v9 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 true a3.symm hB;have hK:=a0.elim E0 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(B4 true false a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(B4 true true a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[e8];have j0:=beq_eq.mp h3;unfold Cf;rw[f3,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(B1 ..).mp hB;simp only[AE] at v;rw[D9] at v;dsimp only at v;simp only[O1 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),z6 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,k6 (by omega:succ c.ws.length≠succ (succ (succ k))),d6,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (a6 c.ws) m;{rw[T8,o8];apply (v9 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:E2 M d g m gd k c.pz e a b c.ws (b6 o p j)=true:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold E2;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Ib _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Ib _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(As false j0 z).trans hD⟩;exact inr ⟨y,(As true j0 z).trans hD⟩};{have hF:w7 M d g m gd k c.pz e a b c.ws (b6 o p j)=true:=by{unfold w7;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [S5,u5] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [S5,u5] at b0,e4⟩,hf⟩,hn⟩}};exact (Im j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Ao g gd (succ (succ (succ k))) c.ls c.pz k false _ _ c.ws i c0 (z6 (by omega)).symm (fun _ _ r hr=>(B2 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[f8] at t;exact e0 (beq_eq.mp h4) t}}
lemma Vs {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W H}(j0:(t.map H.tt).Nodup)(f0:∀ w ∈ t,c7 M q f w)(z2:m8 m0 f (k+3) nb.toNat pz t)(zi:j6 (d7 M) (e6 M) o nb.toNat ls zs (t.map H.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map H.tt≠[o]):∃ (c:f9) (nb':aa),(if !nb||beq t.length (k+4) then a9 false t=2^q.length - 1/\nb'=false/\c ∈ l9 M (2^q.length - 1) (h5 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ l9 M (2^q.length - 1) (h5 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ o2 M (2^q.length - 1) (h5 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c7 M q f w)/\m8 m0 f (k+2) nb'.toNat c.pz c.ws/\j6 (d7 M) (e6 M) o nb'.toNat c.ls k3 (c.ws.map H.tt).toFinset:=by have xg:=l5 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=S2 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=h5 f.length;have x4:∀ l < f.length,32<=c5 pz l:=(y5 f.length pz z2.1).mp (H0 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:g1 (d7 M) (e6 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W H),(g.map H.tt).Nodup->(∀ w ∈ g,c7 M q f w)->(g.map H.tt).toFinset=insert z m->(chkT=true->g.length=k+3)->(chkS=true->g.length=k+2)->⟨cls,b0,g⟩ ∈ w9 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold w9;cases chkT;{simp only[h9];cases chkS;{simp};{simp[Aj hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[G9 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:H) (r:W H),a9 d (nw::x::r)=y->beq (lor (d6 d nw|||a9 d r) (d6 d x)) y=true:=by{intro d nw x r hc;rw[beq_eq,g3,<- hc,p3,p3];apply ao;intro i;simp only[an];cases (d6 d nw).testBit i<;>cases (a9 d r).testBit i<;>cases (d6 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=l5 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=n2 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg H.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:H} {l0 l1 a1:W H},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map H.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ d7 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->j6 (d7 M) (e6 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c7 M q f w)->(g.map H.tt).toFinset=insert z m->a9 d g=y)->∃ c ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c7 M q f w)/\m8 m0 f (k+2) nu_out c.pz c.ws/\j6 (d7 M) (e6 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=l5 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BJ;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BJ (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=fun hm=>(az.mp s1).1 (ca _ hm);have t0:b.tt ∉ r.map H.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map H.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,c7 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:q4 M z t=true:=Jh b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:i9 ls a.tt b.tt z=true:=Xc ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)};let nw:H:=d5 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:c7 M q f nw:=by{have xn:shiftRight gd 5=n8 f.length:=Tr f.length;cases e<;>(simp only[nw,d5,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact Xg d2 p0 | exact Ye d2 p0)});have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have v8:(t.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- v8,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W H:=match s,k1 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,false=>d1 | true,false=>d1 - a.c | false,true=>d1 - b.c | true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map H.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,c7 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BS,aN,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=Sm (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (Tp z2 zy) x4 s k1;have a2:m8 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=H0 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[y5 f.length d1 e2];intro l hl;have y0:=(y5 f.length b0 a2.1).mp c1 l hl;have e4:=t1 d2;have w0:=t1 p0;have xc:∀ j < f.length,31<=c5 d1 j:=fun j hj=>by{have hq:c5 d1 j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((t1 e3).2 j hj).1;omega};have hsub_le:c5 b0 l<=c5 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(m5 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(m5 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=m5 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=m5 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:a9 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d a1)=a9 d r:=by{simp[r,w5,bc]};have xf:⟨z,b0,g⟩ ∈ m6 M y gd d (k+3) t.length ls pz t a b (d6 d a) (d6 d b) (lor (lor 0 (a9 d l0)) (a9 d l1)) r a1 e:=by{unfold m6;have hpor':i9 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[g6,g3,<- o0] using zw};have hfr':(if e then E8 M z t else E4 z t)=true:=by{cases e<;>simp only[↓reduceIte,ac];exact Sr qa;exact Ta qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=Vo (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BQ])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,d5] using h1};have r5:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=d6 d nw|||a9 d r:=by{rw[k2,g3,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,h9,bg];have w2:∀ (x:H),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (d6 d nw|||a9 d r) (d6 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||t7 y (a9 d r) nw.s0 nw.a0 x.s0 x.a0) then w9 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have f7:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||t7 y (a9 d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact Ui hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,f7,xl,Bool.or_true,CA,f8];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have f7:beq (d6 d nw|||a9 d r) y=true:=by{simpa[beq_eq,p3] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (a9 d r) nw.s0) y||beq (lor (a9 d r) nw.a0) y))=true:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact Uh hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,f7,xm,CA,f8];exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CA,f8];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ l9 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply Tc l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show b6 (l0.reverse++[]) l1.reverse a1=r from by simp[b6,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->j6 (d7 M) (e6 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c7 M q f w)->(g.map H.tt).toFinset=insert z m->a9 d g=y)->∃ c ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c7 M q f w)/\m8 m0 f (k+2) nu_out c.pz c.ws/\j6 (d7 M) (e6 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=Wr zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (Wm M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=true;{have zo:a9 false t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Am hp f0 xg;simp at zl};{exact G9 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:j6 (d7 M) (e6 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:ab ℕ) m;have:=cm wa.tt {wb.tt};simp at this;omega};exact Sv k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Am hp a0 (e1 ▸ l5 h4));exact⟨c,false,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=false:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>M7 hp a0 (e1 ▸ l3));exact⟨c,true,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:j6 (d7 M) (e6 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=l5 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=n2 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({a.tt}:ab ℕ) m;rw[bv] at this;omega};have qa:q4 M z t=true:=Jh b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:A0 ls a.tt z=true:=Wq ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BB zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BJ};have v0:((a::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=(az.mp v0).1;have r0:(r.map H.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,c7 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:c7 M q f nw:=by{subst z1;exact Xh (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have v8:(t.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- v8,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=Ss (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map H.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,c7 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BS,aN,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=H0 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[y5 f.length (pz - a.c) e2];intro l hl;have y0:=(y5 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=t1 d2;have zf:=m5 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:a9 false g=y:=Am hp a0 (e1 ▸ x1);have k2:lor (lor 0 (a9 false l0)) (a9 false a1)=a9 false r:=by{simp[r,w5]};have xq:⟨z,b0,g⟩ ∈ E9 M y gd (k+3) t.length ls pz t a (lor 0 (a9 false l0)) r a1:=by{unfold E9;simp only[show A0 ls a.tt (xor M a.tt)=true from by simpa[q9,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,show q4 M (xor M a.tt) t=true from by simpa[q9,<- z1] using qa,ag,h9,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw from by simp[nw,z1],show lor (lor (lor 0 (a9 false l0)) (a9 false a1)) a.a0=d6 false nw|||a9 false r from by rw[k2,g3,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (d6 false nw|||a9 false r) y=true from by simpa[beq_eq,p3] using q0]};{right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have f7:beq (lor (d6 false nw|||a9 false r) a.s0) y=true:=a3 false nw a r q0;simp only[r2,y1,f7,CA,f8,BT];rfl}};have zm:⟨z,b0,g⟩ ∈ o2 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ o2 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=Uo l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=false:=k6 (by omega);exact⟨⟨z,b0,g⟩,false,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Iu {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=true/\a3.testBit pq.1=true/\M.testBit pq.2=true/\a3.testBit pq.2=false)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W H),(i.map H.tt).Nodup->(∀ w ∈ i,c7 M b3 a4 w)->m8 avM_fn a4 k r.toNat pz i->j6 (d7 M) (e6 M) a3 r.toNat ls zs (i.map H.tt).toFinset->zs.length<=k->c8 M a3 (M^^^a3) (2^b3.length - 1) (h5 a4.length) k r ls pz i=true:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=S2 e d;cases r<;>simp[c8,E6,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact An e (l5 d) f};{exact An e (l5 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Ip e (fun w hw=>(o w hw).sub) c1 b2 (l5 d) f};{exact Ip e (fun w hw=>(o w hw).sub) c1 b2 (l5 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=n2 (l5 d);rw[br e,bt] at hc;omega};have q:∀ l < a4.length,32<=c5 pz l:=(y5 a4.length pz m.1).mp (H0 a0 e o m (l5 d) f);apply @Ur M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map H.tt=[a3];{left;simp[E6,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=Vs hp a0 e o m d f hg;unfold p4;simp only[x5];by_cases v:(!r||beq i.length (k+4))=true;{simp only[v,f8] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (a9 false i) (2^b3.length - 1)=true:=beq_eq.mpr z;simp only[a1,f8,AT,bj,bp];exact⟨c,b1,ih false c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih true c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih false c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def z4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*z4 tt rest
def z5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*z5 tt rest
lemma Th (e:ℕ)(c:W (ℕ×ℕ)):O4 (z4 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[z4],fun l g=>by simp at g⟩ | cons p d h =>{unfold z4;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[n4];simp only[AZ];have i:((if beq (land e p.1) 0 then 1 else 0)+64*z4 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,g6] using j} | succ l =>{rw[n3];have m:((if beq (land e p.1) 0 then 1 else 0)+64*z4 e d)/64=z4 e d:=by{omega};rw[m];simpa[BA] using h.2 l (ct g)}}}
lemma Ti (e:ℕ)(c:W (ℕ×ℕ)):O4 (z5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[z5],fun l g=>by simp at g⟩ | cons p d h =>{unfold z5;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[n4];simp only[AZ];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*z5 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,g6] using j} | succ l =>{rw[n3];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*z5 e d)/64=z5 e d:=by{omega};rw[m];simpa[BA] using h.2 l (ct g)}}}
lemma O0 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W H}(p:∀ w ∈ g,c7 M f c w)(h:g.length<=63):f4 g < 64^c.length/\∀ l < c.length,c5 (f4 g) l=g5 g l/\g5 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f4,g5,T5],by simp[g5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,c7 M f c x:=fun x r=>p x (ca _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=t1 m
  have j:=Ah c.length w.c (f4 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change c5 (w.c+f4 d) l=c5 w.c l+g5 d l /\
   c5 w.c l+g5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def g8:ℕ:=36
def b5:ℕ:=68719476735
def e9:ℕ:=5938294397
lemma Wo:b5=2^g8 - 1:=by decide +kernel
lemma B9 (r:ℕ):b5.testBit r=decide (r < g8):=by rw[Wo,ap]
def Kc:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Yy (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def z8:W (W aa):=Kc.map Yy
def e7:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def L0 (M:ℕ):ab ℕ:=(e7.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def T6 (M k:ℕ):Prop:=¬ i4 (d7 M) (e6 M) (e9&&&M) k 1 (L0 M)
def F3 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o6 e w.tt)&&beq w.hi (o5 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (z4 w.tt d)&&beq w.b (z5 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n8 d.length) w.c)
def L1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=o6 e w
 let hi:=o5 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=z4 w d
 let b:=z5 w d
 let c:=lor a b
 let nc:=xor (n8 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t5:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then t5 xs d else t5 xs (x::d)
lemma T4 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:H} (h:F3 M d c w=true):c7 M d c w:=by
 unfold F3 at h;simp only[af,cc,beq_eq,g6,g3,q9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact Th w.tt c
 . rw[p];exact Ti w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (H:W (W aa)) (i:ℕ):ℕ:=v6 (H.map fun w=>w.getD i false)
lemma Vd (H:W (W aa)) (i r:ℕ):(H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by simp only[cn,BW];cases H[r]?<;>simp
lemma u6 (H:W (W aa)) (i r:ℕ):(f6 H i).testBit r=(H.getD r []).getD i false:=by rw[f6,Bm,Vd]
lemma Bv {H:W (W aa)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by simp only[cn,co h,Option.getD_some];exact bu h
lemma Bu {H:W (W aa)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by simp[BF h]
lemma Vf {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i false=w.getD i false:=by
 simp only[step,cn];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BF (by simp;omega),BF (by omega)]
lemma Ve {w:W aa} {g:Gate}:(step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by simp[step]
lemma Jt (H:W (W aa)) (g:Gate) (r:ℕ):(H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cn,BW];by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma Ci {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):f6 (H.map (fun w=>step w g)) i=f6 H i:=by
 apply ao;intro r;rw[u6,u6,Jt];by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[Vf (by rw[c _ (Bv h)];exact d)]
 . simp only[h,↓reduceIte];rw[Bu (cp h)]
lemma Vx {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) {i:ℕ} (d:L<=i):f6 H i=0:=by
 apply ao;intro r;rw[u6,ch];by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Bv h)];exact d)
 . rw[Bu (cp h)];rfl
lemma Wu {H:W (W aa)} (hN:H.length=g8) (i r:ℕ) (hr:g8<=r):(f6 H i).testBit r=false:=by rw[u6,Bu (by omega)];rfl
lemma Ka {x:ℕ} (c:∀ r,g8<=r->x.testBit r=false):x&&&b5=x:=by apply ao;intro r;rw[al,B9];by_cases h:r < g8<;>simp[h];exact c r (cp h)
lemma Kd {x:ℕ} (c:∀ r,g8<=r->x.testBit r=false):x|||b5=b5:=by apply ao;intro r;rw[an,B9];by_cases h:r < g8<;>simp[h];exact c r (cp h)
def Cm (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma z7 {H:W (W aa)} {L:ℕ} (d:∀ w ∈ H,w.length=L) (e:H.length=g8) (g:Gate) (z:ℕ) (c:∀ r,(r < g8->z.testBit r=g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false))/\(g8<=r->z.testBit r=false)):f6 (H.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[u6,Jt];by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=Ve (w:=H.getD r []) (g:=g);rw[d _ (Bv h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Kg:GateOp->aa
 | GateOp.not=>true
 | _=>false
def u8 (gs:W Gate):ℕ:=(gs.filter fun g=>Kg g.op).length
lemma Sk (C:Circuit):u8 C.gates=PEqualNP.NotBracket.notCount C:=by unfold u8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma Vz {H:W (W aa)} {L:ℕ} (t:∀ w ∈ H,w.length=L) (o:H.length=g8) (av:ab ℕ) (c:∀ i,g9 b5 av (f6 H i)) (g:Gate) (hg:Cm g):∃ z,(g9 b5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d7 b5 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ e6 b5 a))/\f6 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=Wu o;have s:∀ r,g8<=r->b5.testBit r=false:=fun r f=>by rw[B9];simp;omega
 have hmk':∀ r,r < g8->b5.testBit r=true:=fun r f=>by rw[B9];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨b5,inl (inr (inl rfl)),z7 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),z7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b5,inl (inr (inl rfl)),z7 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f6 H i,inl (c i),z7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u6,GateOp.eval],m i r⟩
  . refine ⟨f6 H i,inl (c i),z7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u6,GateOp.eval],m i r⟩
  . refine ⟨b5^^^f6 H i,?_,z7 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b5^^^f6 H i=0
        . exact inl (inl e)
        . by_cases d:b5^^^f6 H i=b5
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f6 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,u6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f6 H i&&&f6 H j,?_,z7 t o _ _ ?_⟩
    . by_cases e:f6 H i&&&f6 H j=0
      . exact inl (inl e)
      . by_cases d:f6 H i&&&f6 H j=b5
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bf,Ka (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Ka (m i)];exact c i
            . by_cases he:f6 H i=f6 H j
              . left;rw[he,ce];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u6,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨f6 H i|||f6 H j,?_,z7 t o _ _ ?_⟩
    . by_cases e:f6 H i|||f6 H j=0
      . exact inl (inl e)
      . by_cases d:f6 H i|||f6 H j=b5
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,BV];exact c j
          . rw[b0,bd,Kd (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,cl];exact c i
            . rw[a0,Kd (m i)] at d;exact absurd rfl d
            . by_cases he:f6 H i=f6 H j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u6,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨b5^^^f6 H i,?_,z7 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b5^^^f6 H i=0
        . exact inl (inl e)
        . by_cases d:b5^^^f6 H i=b5
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f6 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,u6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def O7 (gs:W Gate) (H:W (W aa)):W (W aa):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma Wf (c:W Gate):∀ H,O7 c H=H.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro H;simp[O7]
 | cons g c d=>intro H;show O7 c (H.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma Wg (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Cm g)
  (m:tgt≠0) (l:tgt≠b5) :
  ∀ (L:ℕ) (H:W (W aa)) (av:ab ℕ),(∀ w ∈ H,w.length=L)->H.length=g8 ->
   (∀ i,g9 b5 av (f6 H i))->∀ o,f6 (O7 gs H) o=tgt ->
   i4 (d7 b5) (e6 b5) tgt gs.length (u8 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=Vz hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=g8:=by simp[hN]
  have e:u8 gs<=u8 (g::gs):=by
   unfold u8;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,g9 b5 av (f6 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ci hl g hi];exact d i
    exact inl (E1 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,g9 b5 (insert z av) (f6 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Ci hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E1 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,g9 b5 (insert z av) (f6 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Ci hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:u8 (g::gs)=u8 gs+1:=by
     unfold u8;rw[AR,ite_eq_left (by simp[Kg,j])];simp
    have h:u8 (g::gs) - 1=u8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Yh:z8.length=g8:=by decide +kernel
lemma Kf:∀ w ∈ z8,w.length=12:=by decide +kernel
lemma At:e9≠0/\e9≠b5/\e9&&&b5=e9:=by decide +kernel
lemma Wx:(AF 12).all (fun i=>let x:=f6 z8 i
 beq x 0||beq x b5||(e7.map (fun u=>land u b5)).contains x)=true:=by decide +kernel
def T1 (i j w:Nat):Nat:=R6 (CD 2 i) fun pi=>R6 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q2R (i j w:Nat):T1 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold T1;rw[Cv,Cv,W2,W2];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Tw (i j w k:Nat):(T1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q2R];by_cases e:i=j
 . subst j;simp
 by_cases d:k=i
 . subst k;simp only[Equiv.swap_apply_left];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,aq,an,Nat.testBit_two_pow_self,aj];cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases c:k=j
 . subst k;simp only[Equiv.swap_apply_right];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,aq,an,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne d c]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm d),
      Nat.testBit_two_pow_of_ne (Ne.symm c)]
def j9:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>T1 i j (j9 xs w)
def Ba:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Ba xs)
lemma M6 (c:W (Nat×Nat)) (w k:Nat):(j9 c w).testBit k=w.testBit (Ba c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (Tw i j _ k).trans (e _)
lemma Tt (c:W (Nat×Nat)):Function.Injective (j9 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Ba c).surjective k;simpa only[M6] using congrArg (fun z:Nat=>z.testBit j) d
lemma Ts (c:W (Nat×Nat)) (a b:Nat):j9 c (a&&&b)=j9 c a&&&j9 c b:=by apply ao;intro j;simp only[M6,al]
lemma Ud (c:W (Nat×Nat)) (a b:Nat):j9 c (a|||b)=j9 c a|||j9 c b:=by apply ao;intro j;simp only[M6,an]
lemma Tu (c:W (Nat×Nat)) (a b:Nat):j9 c (a^^^b)=j9 c a^^^j9 c b:=by apply ao;intro j;simp only[M6,aq]
lemma Tj (c:W (Nat×Nat)):j9 c 0=0:=by apply ao;intro j;simp[M6]
lemma Hu (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):i4 (d7 m) (e6 m) g k nu s->i4 (d7 (j9 i m)) (e6 (j9 i m)) (j9 i g) k nu (s.image (j9 i)):=by
 let f:=j9 i;have t:Function.Injective f:=Tt i;have z0:f 0=0:=Tj i
 have d {x:Nat} (y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AS f h
 | succ k p =>
  rintro (j | ⟨a,r,b,hb,ne,z,q,n⟩ | ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inl ⟨f a,AS f r,f b,AS f hb,
     fun e=>ne (t e),f z,ba.mpr ⟨?_,d o⟩,?_⟩)
    . rcases aN.mp c with rfl | h
      . exact aN.mpr (inl (Ts i a b))
      . rcases bb.mp h with rfl;exact aN.mpr (inr (bb.mpr (Ud i a b)))
    . simpa only[BP] using p nu _ n
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,ba.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bb.mp c with rfl;exact bb.mpr (Tu i m a)
    . simpa only[BP] using p (nu - 1) _ n
def i2 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def k5 (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ i4 (d7 M) (e6 M) (e9&&&M) k 1 (i2 M A)
def C5:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::C5 xs (am/2) else C5 xs (am/2)
def I (am:ℕ):W ℕ:=C5 e7 am
lemma Tv {M k:ℕ} (h:k5 M e7 k):T6 M k:=h
lemma Bh (L:W ℕ):∀ (d a:ℕ),a ∈ C5 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[C5] at c
 | cons x xs e =>
  intro d a c;simp only[C5] at c;split_ifs at c
  . rcases aw.mp c with rfl | f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
def J (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ i2 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ j6 (d7 M) (e6 M) (e9&&&M) 1 0 zs S
lemma Ac {M K:ℕ} {A:W ℕ} (h:J M A K []):k5 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=Ir g;exact h e S d i (fun _ f=>nomatch f) c
lemma Uq (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=true) (h1:J M s K e) (z:J M A K (w::e)):J M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aw.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[i2,ba,au,ar] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def J5 (M:ℕ) (d:W ℕ) (l:W H):aa:=d.all (fun r=>(l.map H.tt).contains (land r M))
def i3 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=q6 M d (AF g8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t5 raw []).map (L1 e f)
def E3 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=q6 M d (AF g8)
 beq (land M b5) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (h5 e.length) &&
 beq j (i8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (F3 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def n6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=q6 M d (AF g8)
 beq (land M b5) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (h5 e.length) &&
 beq i (i8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma Uj (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W H) (A:W ℕ):E3 M c f i g h K e d A=(n6 M c f i g h K e&&decide (d.map H.tt).Nodup&&d.all (F3 M (q6 M c (AF g8)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map H.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Jk:∀ (d c:W ℕ) (y:ℕ),y ∈ t5 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[t5]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=true
  . have g:x ∈ c:=bl.mp e;rw[t5,ite_eq_left e,f,aw];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[t5,ite_eq_right e,f,aw,aw];tauto
lemma Uk:∀ (d c:W ℕ),c.Nodup->(t5 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[t5];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=true
  . rw[t5,ite_eq_left e];exact f c h
  . rw[t5,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma Yu (c d:W (ℕ×ℕ)) (w:ℕ):(L1 c d w).tt=w:=rfl
lemma Wc (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (L1 c d)).map H.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bq,e,Yu]
lemma Jv (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(i3 M c d A).map H.tt=t5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Wc _ _ _
lemma Vy {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=false) (f:beq y M=false):F3 M c d (L1 c d y)=true:=by unfold F3 L1;simp only[e,g,f,ah,CC,BZ]
lemma Ju {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:H} (e:w ∈ i3 M c d A):∃ x ∈ A,w=L1 (q6 M c (AF g8)) d (land x M)/\beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[i3,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Jk _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bs,ar,af,
  cc] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Ax {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:n6 M c e i f g K d=true):E3 M c e i f g K d (i3 M c d A) A=true:=by
 rw[Uj,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Jv];exact Uk _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Ju l;exact Vy (by rw[g6,g6,be,ce]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((i3 M c d A).map H.tt).contains (land x M))=true
   rw[Jv];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Jk _ _ _).mpr;left;simp only[bs,ar,af,cc];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Ju l;exact bl.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma V {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=Wk d c
lemma Sp {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:k5 M A d):k5 M A e :=
 fun f=>h (H7 f c (le_refl 1))
lemma Tk {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:J M A K c):J M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma Se {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:k5 M A K):J M A K d:=by intro zs S e f _ c;exact h (M9 (H7 (Hp (l5 c)) e (le_refl 1)) f)
def c9 (Q M:Nat) (A:W Nat) (k:Nat):=¬ i4 (d7 M) (e6 M) (Q&&&M) k 1 (i2 M A)
def F2 (Q:Nat) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=q6 M d (AF g8)
 beq (land M b5) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (h5 e.length) &&
 beq j (i8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (F3 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Ki (Q:Nat) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ i2 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ j6 (d7 M) (e6 M) (Q&&&M) 1 0 zs S
lemma Jd {Q:Nat} {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:F2 Q M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,c9 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>J5 M k0 l&&v4 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ j6 (d7 M) (e6 M) c 1 0 zs (l.map H.tt).toFinset):Ki Q M A K k0:=by
 unfold F2 at h2
 simp only[af,cc,beq_eq,ble_eq,g6,q9,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=q6 M c (AF g8)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Bb M c (AF g8)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (c&&&p.1) (p.2 - 1) 1 (i2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=Q&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have b0:(l.map H.tt).Nodup:=by
  have r2:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt List.filter_sublist;exact zc.sublist r2
 have i:∀ w ∈ l,c7 M g d w:=fun w hw =>
  T4 (zb w (bs.mp hw).1)
 have e4:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[i2,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':j6 (d7 M) (e6 M) c 1 0 zs (l.map H.tt).toFinset:=e4 ▸ o0;have htr':=l5 hpor'
 have h3:l.length<=K+1:=by
  have:=n2 htr';rw[br b0,bt] at this;omega
 have t2:=S6 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=O0 i (by omega)
 have b1:=m5 d.length (i8 K d) (f4 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:m8 (fun M'=>i2 M' A) d K 1 (o - f4 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,i2 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have f7:(o - f4 l)&&&m=m:=by
  rw[l2];exact H0 (avM_fn:=fun M'=>i2 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=M7 v i htr';rw[hl,C2] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < g8,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < g8
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,B9] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < g8,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < g8
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,B9] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Aq,N8,BH,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:v4 k1 m o K l=true:=by
  unfold v4;simp only[zi,ah,ai,af,ble_eq,beq_eq,g6];refine ⟨⟨⟨h3,f7⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact M7 v i htr'
    . simp only[ag];exact G9 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Aj v b0 i htr' t h
    . rfl
 have k2:J5 M k0 l=true:=by
  simp only[J5,bk,g6,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>J5 M k0 l&&v4 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma Vc {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:E3 M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>J5 M k0 l&&v4 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ j6 (d7 M) (e6 M) c 1 0 zs (l.map H.tt).toFinset):J M A K k0:=Jd (Q:=e9) h2 hL m1
lemma Sw {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W H} {A:W ℕ} (h4:E3 M c b1 e1 m g K d e A=true) (hL:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (k2:v4 e1 m g K e=true->!c8 M c b1 e1 m K true 0 (sub g (f4 e)) e=true):J M A K A:=by
 unfold E3 at h4
 simp only[af,cc,beq_eq,ble_eq,g6,q9,
  decide_eq_true_eq,bk,ad,bl] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have f7:c≠M:=fun he=>by simp[he] at m1
 let r:=q6 M c (AF g8)
 have o:∀ pq ∈ r,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Bb M c (AF g8)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (c&&&p.1) (p.2 - 1) 1 (i2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=e9&&&p.1:=by
   rw[s,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,o1,?_⟩
  . rw[a2];intro he;simp[he] at s1
  . rw[a2];intro he;simp[he] at s0
  . rw[a2];exact hL p hp
 have z:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d3 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S y l2 u1 l3;rw[<- s] at l3;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have p2:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,a0,b2⟩:=ar.mp (za w hw);have t3:=u1 u a0;rw[b2] at t3;exact decide_eq_true t3
 have j:∀ w ∈ e,c7 M r d w:=fun w hw=>T4 (zc w hw)
 have p1:(e.map H.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[i2,ba,au,ar] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ar.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':j6 (d7 M) (e6 M) c 1 0 zs (e.map H.tt).toFinset:=p1 ▸ l3;have htr':=l5 hpor'
 have k0:e.length<=K+1:=by
  have:=n2 htr';rw[br k,bt] at this;omega
 have r1:=S6 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=O0 j (by omega)
 have b0:=m5 d.length (i8 K d) (f4 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cn,co f];exact bu f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:m8 (fun v2=>i2 v2 A) d K 1 (g - f4 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cn,co f];exact bu f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,i2 (d.getD i (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ar.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,be,bf M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - f4 e)&&&m=m:=by
  rw[d1];exact H0 (avM_fn:=fun v2=>i2 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=M7 o j htr';rw[hl,C2] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < g8,M.testBit b=true/\c.testBit b=true:=by
      by_contra zb;push Not at zb;apply t2;apply ao;intro b;rw[ch];by_cases k1:b < g8
      . by_cases a1:M.testBit b=true
        . exact cw.mpr (zb b k1 a1)
        . have p0:M.testBit b=false:=cw.mpr a1;rw[s,al,p0,bh]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,B9] at this;simp[k1] at this;exact this
        rw[s,al,a1,bh]
     have u3:∃ b < g8,M.testBit b=true/\c.testBit b=false:=by
      by_contra zb;push Not at zb;apply f7;apply ao;intro b;by_cases k1:b < g8
      . by_cases a1:M.testBit b=true
        . have x3:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=false:=cw.mpr a1;rw[s,al,p0,bh]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,B9] at this;simp[k1] at this;exact this
        rw[s,al,a1,bh]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Aq,N8,BH,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:v4 e1 m g K e=true:=by
  unfold v4;simp only[zd,ah,ai,af,ble_eq,beq_eq,g6];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ah];exact M7 o j htr'
    . simp only[ag];exact G9 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Aj o k j htr' y h
    . rfl
 have h1:=Iu (avM_fn:=fun v2=>i2 v2 A) t2 f7 o t K true 0
  (g - f4 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !c8 M c b1 e1 m K true 0 (g - f4 e) e=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Hq {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:n6 M c e i f g K d=true) (l:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (h:([⟨0,sub g (f4 (i3 M c d A)),i3 M c d A⟩]:W f9).all (fun s=>!c8 M c e i f K true s.ls s.pz s.ws)=true):J M A K A :=
 Sw (Ax j) l (fun _=>by simpa using h)
lemma Sz {K m:ℕ} (d:e7.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true) (h:J b5 (I m) K (I m)) (g:W ℕ) (l:g.length<=K):¬ j6 (d7 b5) (e6 b5) e9 1 0 g (I m).toFinset:=by
 have c {x:ℕ} (e:x ∈ I m):x&&&b5=x/\x≠0/\x≠b5:=by
  have f:=bk.mp d x (Bh e7 m x e);simpa[af,g6,and_assoc] using f
 have j:e9&&&b5=e9:=At.2.2;rw[<- j];apply h g (I m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact ba.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
lemma Hc {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:k5 M A d):k5 M A e:=Sp c h
lemma K9 {M k:ℕ} (h:k5 M e7 k):T6 M k:=h
lemma q2W (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=true) (g:J M d K c) (f:J M A K (w::c)):J M A K c:=Uq w e g f
lemma q2V {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:J M A K c):J M A K d:=Tk e h
lemma e5 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:k5 M A K):J M A K c:=Se c h
lemma h7 {M K:ℕ} {A:W ℕ} (h:J M A K []):k5 M A K:=Ac h
def U7 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Hi {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ U7 M A<->x ∈ i2 M A:=by
 simp only[U7,i2,bs,ar,ba,au,
  af,cc,g6]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cw.mpr (fun h=>e (beq_eq.mp h)),cw.mpr (fun h=>d (beq_eq.mp h))⟩
lemma Au:∀ (c:W ℕ) (m:ℕ),c.Nodup->(C5 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[az] at e
  unfold C5
  split_ifs
  . rw[az]
    exact ⟨fun d=>e.1 (Bh c (m/2) x d),Au c (m/2) e.2⟩
  . exact Au c (m/2) e.2
def Ap (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub b5) M_sub&&!beq (land e9 M_sub) 0&&!beq (land e9 M_sub) M_sub&&ble K ((A.filter (fun u=>f5 M_sub u)).length+K_sub)
lemma Sd {M_sub K_sub K m:ℕ} (s:e7.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true) (c3:e7.Nodup) (c:Ap M_sub K_sub K (I m)=true) (hL:k5 M_sub (I m) K_sub):J b5 (I m) K (I m):=by
 unfold Ap at c;simp only[af,cc,beq_eq,ble_eq,g6] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:e9&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:e9&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:e9&&&b5=e9:=At.2.2
 have e {x:ℕ} (hx:x ∈ I m):x&&&b5=x/\x≠0/\x≠b5:=by
  have hp:=bk.mp s x (Bh e7 m x hx);simpa[af,g6,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(I m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[i2,ba,au,ar] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact au.mpr o
  . intro hx;have o:=au.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=l5 l
 have g:∀ t ∈ (I m).toFinset,g9 M_sub (i2 M_sub (I m)) (t&&&M_sub):=by
  intro t p;have o:=au.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Ad j c2 c1 zs 1 (I m).toFinset (i2 M_sub (I m)) b2 g;have v:(I m).Nodup:=Au e7 m c3
 have f:((I m).toFinset.filter (fun w=>f5 M_sub w=true)) =
   ((I m).filter (fun w=>f5 M_sub w)).toFinset:=by
  ext x;simp
 have y:((I m).toFinset.filter (fun w=>f5 M_sub w=true)).card =
   ((I m).filter (fun w=>f5 M_sub w)).length:=by
  rw[f,br (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (H7 d1 d (le_refl 1))
def I1 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W f9
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W f9) []
    (let l:=f.reverse
     AA (motive:=fun _=>W f9) [] [⟨0,pz,l⟩]
      (AA
       (AA true (i1 e l) (beq len K))
       (beq (a9 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AG (motive:=fun _=>W f9) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W f9)
       (AA (motive:=fun _=>W f9) []
        (I1 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W f9) []
       (R6 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W f9) []
         (R6 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W f9) []
           (I1 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def m2 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W f9:=I1 h e K g M d (J0 true d) 0 f 0 []
lemma Vt (d c:W H):f4 (d++c)=f4 d+f4 c:=by
 induction d with
 | nil=>simp[f4]
 | cons w e ih=>change w.c+f4 (e++c)=(w.c+f4 e)+f4 c;omega
lemma Ae {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W H} (f:∀ w ∈ g,c7 M c e w) (r:ℕ) (j:c.length<=r):(a9 d g).testBit r=false:=by
 rw[j8];simp only[BE];intro w h;have i:=Jy (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=true);rw[(f w h).hs0,al,i,bh];decide
 . change ¬ (w.s1.testBit r=true);rw[i];decide
lemma Hr {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W H} (f:∀ w ∈ g,c7 M c e w) (h:a9 false g=2^c.length - 1):a9 true g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,j8,bp] at o;obtain ⟨w,j,d⟩:=o;rw[j8,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=true at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Ae f r i,ap];simp[l]
lemma Hf {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W H} (i:p.Sublist f) (h:∀ w ∈ l,c7 M c d w) (g:∀ w ∈ f,c7 M c d w) (e:a9 true (l++p)=2^c.length - 1):lor (a9 true l) (a9 true f)=2^c.length - 1:=by
 apply ao;intro r;change ((a9 true l)|||(a9 true f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,w5,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[j8,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(a9 true f).testBit r=true:=by
      rw[j8,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Ae h r j,Ae g r j,ap];simp[q]
lemma Tg {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W H} (m:∀ w ∈ p,c7 M l c w) (s:∀ w ∈ q,c7 M l c w) (v:(p++q).length<=K+1) (hg:(i8 K c - f4 (p++q))&&&h5 c.length=h5 c.length):(i8 K c - f4 p)&&&h5 c.length=h5 c.length:=by
 have y:=S6 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,c7 M l c w:=fun w hw=>by
  rcases bg.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=O0 o (by omega);have i:=O0 m (by simp at v;omega)
 have h:=m5 c.length (i8 K c) (f4 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=m5 c.length (i8 K c) (f4 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[y5 c.length _ h.1] at hg;rw[y5 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:g5 p e<=g5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[g5]
  | cons w ws ih=>simp only[cb,g5];exact Nat.add_le_add_left ih _
 omega
lemma Hg {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W H),l2.Sublist s->((c.reverse++s).map H.tt).Nodup->(∀ w ∈ c.reverse++s,c7 M d lanes w)->J5 M c3 (c.reverse++l2)=true->v4 (2^d.length - 1) (h5 lanes.length) (i8 K lanes) K (c.reverse++l2)=true->(⟨0,i8 K lanes - f4 (c.reverse++l2),c.reverse++l2⟩:f9) ∈ I1 (2^d.length - 1) (h5 lanes.length) K c3 M s (J0 true s) c.length (i8 K lanes - f4 c.reverse) (a9 true c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold v4 at v;simp only[af,cc,ble_eq,beq_eq,g6] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=true:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:a9 true c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Hr t l
  unfold I1
  have h0:(!c.isEmpty&&beq (a9 true c.reverse) (2^d.length - 1))=true:=by
   simp[c1,l1]
  have e4:AA
    (AA true (i1 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (a9 false c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=true:=by
   cases h1:c.length.beq (K+1)
   . simp only[k8];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,i8 K lanes - f4 c.reverse,c.reverse⟩:f9) ∈
   AA (motive:=fun _=>W f9) [] [⟨0,i8 K lanes - f4 c.reverse,c.reverse⟩]
    (AA
     (AA true (i1 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (a9 false c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,c7 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:c7 M d lanes w:=t w (BG _ (List.mem_cons_self));have i:∀ x ∈ s,c7 M d lanes x:=fun x hx=>t x (BG _ (ca _ hx))
  have k1:∀ x ∈ c.reverse++l2,c7 M d lanes x:=fun x hx=>by
   rcases bg.mp hx with ha | hl
   . exact g x ha
   . exact t x (BG _ (z.subset hl))
  have h:=v;unfold v4 at h;simp only[af,cc,ble_eq,beq_eq,g6] at h
  have m:a9 true (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Hr k1 l
  rw[Vq true (w::s)];unfold I1;simp only[bg];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=false:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bq,az] at h4;rw[AL,bg] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map H.tt hsub').subset c2)
   have j:lor (a9 true c.reverse) (a9 true s)=2^d.length - 1 :=
    Hf hsub' g i m
   simp only[a1,j,CC]
   have hnd':((c.reverse++s).map H.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map H.tt)
   have hwf':∀ x ∈ c.reverse++s,c7 M d lanes x:=fun x hx=>by
    rcases bg.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aF] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:f4 (w::c).reverse=f4 c.reverse+w.c:=by
    rw[ay,Vt];change f4 c.reverse+(w.c+0)=_;omega
   have e2:sub (i8 K lanes - f4 c.reverse) w.c =
     i8 K lanes - f4 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,c7 M d lanes x:=fun x hx=>by
    rw[ay,bg,BT] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,c7 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(i8 K lanes - f4 (w::c).reverse)&&&h5 lanes.length =
     h5 lanes.length:=by
    apply Tg o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (a9 true c.reverse) w.s1=a9 true (w::c).reverse:=by
    rw[ay,w5];change (a9 true c.reverse)|||w.s1=(a9 true c.reverse)|||(w.s1|||0);simp
   have j:lor (a9 true (w::c).reverse) (a9 true s)=2^d.length - 1:=by
    apply Hf hsub' o i;rw[q];exact m
   simp only[y,k8,↓reduceIte,Cv,e2,g6,a2,CC,b0,j]
   have hnd':(((w::c).reverse++s).map H.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,c7 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma Kh {Q:Nat} {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W H} {A k2:W ℕ} (b2:F2 Q M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,c9 Q p.1 A (p.2 - 1)) (k1:(m2 c2 j f K k2 M m).all (fun s=>!c8 M d a2 c2 j K true s.ls s.pz s.ws)=true):Ki Q M A K k2:=by
 have m1:=b2;unfold F2 at b2
 simp only[af,cc,beq_eq,ble_eq,g6,q9,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=q6 M d (AF g8)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Bb M d (AF g8)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (d7 p.1) (e6 p.1) (d&&&p.1) (p.2 - 1) 1 (i2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,c7 M a1 c w:=fun w hw=>T4 (x w hw);apply Jd m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - f4 l,l⟩:f9) ∈ m2 c2 j f K k2 M m:=by
  unfold m2;rw[d3,r,t]
  have h1:=Hg p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[f4,a9] using h1
 have c3:∀ w ∈ l,c7 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map H.tt).Nodup:=k.sublist (i.map H.tt);have htr':=l5 d2
 have p1:l.length<=K+1:=by
  have:=n2 htr';rw[br e1,bt] at this;omega
 have o0:=S6 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=O0 c3 (by omega)
 have z:=m5 c.length (i8 K c) (f4 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:m8 (fun t2=>i2 t2 A) c K 1 (f - f4 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have f7:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,i2 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,f7.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Iu (avM_fn:=fun t2=>i2 t2 A) s0 r2 h3 o K true 0
  (f - f4 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - f4 l,l⟩ c1;change !c8 M d a2 c2 j K true 0 (f - f4 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Ue {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W H} {A k2:W ℕ} (b2:E3 M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,k5 p.1 A (p.2 - 1)) (k1:(m2 c2 j f K k2 M m).all (fun s=>!c8 M d a2 c2 j K true s.ls s.pz s.ws)=true):J M A K k2:=Kh (Q:=e9) b2 hL k1
lemma S7 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:n6 M c f i e g K d=true) (m:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (h:(m2 i e g K j M (i3 M c d A)).all (fun s=>!c8 M c f i e K true s.ls s.pz s.ws)=true):J M A K j :=
 Ue (Ax l) m h
lemma Uf {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:n6 M c f i e g K d=true) (l:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (h:(m2 i e g K [] M (i3 M c d A)).all (fun s=>!c8 M c f i e K true s.ls s.pz s.ws)=true):k5 M A K :=
 Ac (S7 j l h)
lemma Sl {M c e j g h K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {f:W H} (o:f=i3 M c d A) (l:n6 M c e j g h K d=true) (m:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (i:([⟨0,sub h (f4 f),f⟩]:W f9).all (fun s=>!c8 M c e j g K true s.ls s.pz s.ws)=true):J M A K A:=by subst o;exact Hq l m i
lemma Ih {M c f j e g K:ℕ} {d:W (ℕ×ℕ)} {A l:W ℕ} {i:W H} (q:i=i3 M c d A) (m:n6 M c f j e g K d=true) (o:∀ p ∈ d,k5 p.1 A (p.2 - 1)) (h:(m2 j e g K l M i).all (fun s=>!c8 M c f j e K true s.ls s.pz s.ws)=true):J M A K l:=by subst q;exact S7 m o h
abbrev O9 (cell target ngoal m60 guard k:ℕ) (s:f9):aa :=
 !c8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev I7 (cell target ngoal m60 guard k:ℕ) (q:aa×f9):aa :=
 !c8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
lemma Vm {K v t:ℕ} {g:W ℕ} (b0:n6 b5 e9 t v 0 0 K []=true) (y:e7.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true) (a2:(m2 v 0 0 K [] b5 (i3 b5 e9 [] e7)).all (fun s=>g.any (fun m=>s.ws.map H.tt==I m))=true) (a1:∀ m ∈ g,J b5 (I m) K (I m)):T6 b5 K:=by
 have c:=Ax (A:=e7) b0;have a0:=c;unfold E3 at c
 simp only[af,cc,beq_eq,ble_eq,g6,q9,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=q6 b5 e9 (AF g8)
 have i:∀ w ∈ i3 b5 e9 [] e7,c7 b5 r [] w :=
  fun w hw=>T4 (k w hw)
 apply Tv;apply Ac;apply Vc a0 q3;intro l hl zs hz hp;obtain ⟨d,j⟩:=bs.mp hl;have p:l.Sublist (i3 b5 e9 [] e7):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - f4 l,l⟩:f9) ∈
   m2 v 0 0 K [] b5 (i3 b5 e9 [] e7):=by
  unfold m2
  have h1:=Hg (lanes:=[]) b1 (fun _ h=>by cases h)
   (i3 b5 e9 [] e7) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,h5,i8] using z)
  rw[q];simpa[f4,a9,h5,i8] using h1
 have h:=bk.mp a2 ⟨0,0 - f4 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Sz y (a1 m hm) zs hz hp
lemma Kn {M T ng d gd bi k:Nat} {A:W Nat} {ds:W (Nat×Nat)}
 (h:F2 T M T ng d gd bi k ds (i3 M T ds A) A=true)
 (hs:∀ p ∈ ds,c9 T p.1 A (p.2-1))
 (hd:(m2 d gd bi k [] M (i3 M T ds A)).all
 (fun s=>!c8 M T ng d gd k true s.ls s.pz s.ws)=true):c9 T M A k:=by
 have e:=Kh h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=Ir hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
lemma Wi {M E z:Nat} {A:ab Nat}
  (sub:M&&&E=M) (b:aa)
  (h:U6 (d7 M) (e6 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\U6 (d7 E) (e6 E) b (A.image f) w:=by
 have nonflat (w:Nat) (hw:w&&&M=z) (hz:z≠0/\z≠M):w≠0/\w≠E:=by
  constructor
  . rintro rfl;simp at hw;exact hz.1 hw.symm
  . rintro rfl;rw[bf,sub] at hw;exact hz.2 hw.symm
 cases b with
 | false =>
  obtain ⟨x,y,i,rfl,g⟩:=h;have d:=agree x (by simp);have e:=agree y (by simp);have ne:f x≠f y:=by intro eq;rw[eq,e] at d;exact i d.symm
  have hp:=ba.mp g;rcases aN.mp hp.1 with h0 | h1
  . have eq:(f x&&&f y)&&&M=z:=by rw[y8,d,e,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw[C0,d,e,bb.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
 | true =>
  obtain ⟨x,rfl,hx⟩:=h;have hz:=ba.mp hx;have eq:(E^^^f x)&&&M=z:=by rw[H6 sub,agree x (by simp),bb.mp hz.1]
  exact ⟨_,eq,f x,by simp,ba.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Jx {M E z:Nat} {S S':ab Nat} {b:aa}
  (sub:M&&&E=M) (h:m7 (d7 M) (e6 M) b S z S')
  (f:Nat->Nat) (agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat) (g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   m7 (d7 E) (e6 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h;have ra:r ⊆ S:=by rw[eq];exact cj
 obtain ⟨w,split,hw⟩:=Wi sub b hg f (fun x hx=>agree x (eq ▸ bo _ hx))
 have hn:w ∉ S.image f:=by
  intro h;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h;have old:=agree x hx;rw[he,split] at old;exact fresh (old.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x;have gz:g z=w:=by simp[g]
 have gr:∀ x ∈ r,g x=f x:=by
  intro x hx;have ne:x≠z:=fun h=>fresh (h ▸ ra hx);simp[g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
 . intro x hx;rcases aN.mp hx with rfl | old
   . rw[gz,split]
   . rw[gr _ old,agree _ (ra old)]
 . rw[eq,Finset.image_union]
 . rw[BP,gz,Finset.image_congr gr]
lemma Vv {M E d:Nat} (sub:M&&&E=M) (zs:W Nat) :
  ∀ nu (S:ab Nat) (f:Nat->Nat),
   g1 (d7 M) (e6 M) d nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=d/\vs.length=zs.length/\g1 (d7 E) (e6 E) y nu vs (S.image f):=by
 induction zs with
 | nil =>
  intro nu S f tr ok;change S={d} at tr;subst S;exact ⟨f d,[],ok d (by simp),rfl,by simp[g1]⟩
 | cons z zs ih =>
  intro nu S f tr ok;obtain ⟨S',hb | ⟨hn,hu,h⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Jx sub hb.1 f ok;obtain ⟨y,vs,hy,e,out⟩:=ih nu S' g hb.2 agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Jx sub hu f ok;obtain ⟨y,vs,hy,e,out⟩:=ih (nu-1) S' g h agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inr ⟨hn,step,out⟩⟩
def x9 (d:Nat):Nat:=2^(36+d)-1
def B0 (j:Nat):Nat:=e9+68719476736*j
lemma Wh (d y:Nat) (hy:y&&&b5=e9) :
  ∃ j<2^d,y&&&x9 d=B0 j:=by
 change y&&&(2^36-1)=e9 at hy;rw[AO] at hy;change y % 68719476736=e9 at hy;unfold x9 B0;rw[AO,Nat.pow_add];change ∃ j<2^d,y%(68719476736*2^d)=e9+68719476736*j;have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:y%(68719476736*2^d)<68719476736*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (68719476736*2^d);refine ⟨z/68719476736,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<68719476736)).2 (cg 68719476736 (2^d) ▸ hb)
 . have h:z%68719476736=e9:=hm.trans hy;rw[<- h];exact (Nat.mod_add_div z 68719476736).symm
def U2 (d j K:Nat) (U':W Nat):Prop :=
 ∀ y zs,y&&&x9 d=B0 j->zs.length<=K ->
  ¬g1 (d7 (x9 d)) (e6 (x9 d)) y 1 zs U'.toFinset
def Bx (d j K m k:Nat) (U':W Nat):aa :=
 (m&&&x9 d==m)&&(B0 j&&&m != 0)&&(B0 j&&&m != m) &&
 decide (K<=k+(U'.toFinset.filter (fun w=>f5 m w=true)).card)
lemma Uu {d j K m k:Nat} {U':W Nat}
  (ok:Bx d j K m k U'=true) (h:c9 (B0 j) m U' k) :
  U2 d j K U':=by
 simp only[Bx,af,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok;obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok;intro y zs hy hl tr;have hp:y&&&m=B0 j&&&m:=by rw[<-hy,be,bf (x9 d),sub]
 have inv:∀ x ∈ U'.toFinset,g9 m (i2 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact inl h0
  by_cases h1:x&&&m=m
  . exact inr (inl h1)
  exact inr (inr (ba.mpr
   ⟨au.mpr (ar.mpr ⟨x,au.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=Ad sub (by rw[hp];exact hn) (by rw[hp];exact hf) zs 1 _ _ tr inv;rw[hp] at proof;exact h (H7 proof (by omega) (le_refl 1))
abbrev By:=Nat×Nat×Nat
def Vw (d K:Nat) (U':W Nat) (b:By):aa :=
 (b.1&&&x9 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K <= b.2.2+(U'.toFinset.filter (fun w=>f5 b.1 w=true)).card)
def Jw (d K:Nat) (U':W Nat) (L:W By):aa :=
 L.all (Vw d K U') &&
  (AF (2^d)).all (fun j=>L.any (fun b=>B0 j&&&b.1==b.2.1))
lemma Aw {d K:Nat} {U':W Nat} {L:W By}
  (ok:Jw d K U' L=true)
  (proofs:∀ b ∈ L,c9 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AF (2^d),U2 d j K U':=by
 simp only[Jw,af,bk,bp,beq_iff_eq] at ok;intro j hj;obtain ⟨b,hb,eq⟩:=ok.2 j hj;apply Uu (m:=b.1) (k:=b.2.2)
 . unfold Bx;rw[eq];exact ok.1 b hb
 . have masked:b.2.1&&&b.1=B0 j&&&b.1:=by rw[<- eq,be,ce]
   simpa only[c9,masked] using proofs b hb
lemma Vk (a d K:Nat) (U':W Nat) (f:Nat->Nat)
  (sub:b5&&&x9 d=b5)
  (ok:(I a).all (fun w=>f (w&&&b5)&&&b5==w&&&b5)=true)
  (eq:(i2 b5 (I a)).image f=U'.toFinset)
  (all:∀ j ∈ AF (2^d),U2 d j K U'):J b5 (I a) K (I a):=by
 intro zs S hl hs e tr
 have es:S=i2 b5 (I a):=by
  apply Finset.Subset.antisymm hs;intro x hx;simp only[i2,ba,au,ar] at hx;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx;exact e w hw
 have agree:∀ x ∈ S,f x&&&b5=x:=by
  intro x hx;have vv:=hs hx;simp only[i2,ba,au,ar] at vv;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv;exact beq_iff_eq.mp (bk.mp ok w hw)
 have h:=l5 tr;rw[At.2.2] at h;obtain ⟨y,vs,hy,hv,tr'⟩:=Vv sub zs 1 S f h agree;obtain ⟨j,hj,out⟩:=Wh d y hy;rw[es,eq] at tr';exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
def Ch:Nat->Nat->W (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Ch n (p/4096)
def V4 (code M M' T T':Nat) (A A':W Nat):aa :=
 let f:=j9 (Ch 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (U7 M A).all (fun w=>(U7 M' A').contains (f w))
lemma q2S (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
  (ok:V4 code M M' T T' A A'=true)
  (h:c9 T' M' A' k):c9 T M A k:=by
 unfold V4 at ok;dsimp only at ok;simp only[af,beq_iff_eq,bk,bl] at ok;obtain ⟨⟨hm,ht⟩,coverage⟩:=ok;intro b;have on:=Hu (Ch 64 code) M (T&&&M) k 1 (i2 M A) b;rw[hm,ht] at on;apply h;apply M9 on;intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Hi.mp (coverage x (Hi.mpr hx))
lemma G (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
 (p:c9 T' M' A' k) (ok:V4 code M M' T T' A A'=true:=by decide +kernel):c9 T M A k:=q2S code ok p
lemma d4 {M T k:Nat} {A:W Nat} (d:Nat)
 (h:F2 T M T (M^^^T) d 0 0 k [] (i3 M T [] A) A=true:=by decide +kernel)
 (hd:(m2 d 0 0 k [] M (i3 M T [] A)).all
 (fun s=>!c8 M T (M^^^T) d 0 k true s.ls s.pz s.ws)=true:=by decide +kernel):c9 T M A k :=
 Kn h q3 hd
lemma a7 {M T k:Nat} {A:W Nat} {ds:W (Nat×Nat)} (d gd bi:Nat)
 (hs:∀ p ∈ ds,c9 T p.1 A (p.2-1))
 (h:F2 T M T (M^^^T) d gd bi k ds (i3 M T ds A) A=true:=by decide +kernel)
 (hd:(m2 d gd bi k [] M (i3 M T ds A)).all
 (fun s=>!c8 M T (M^^^T) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel):c9 T M A k :=
 Kn h hs hd
lemma Dd (a d K:Nat) (U':W Nat) (f:Nat->Nat)
 (all:∀ j ∈ AF (2^d),U2 d j K U')
 (sub:b5&&&x9 d=b5:=by decide +kernel)
 (ok:(I a).all (fun w=>f (w&&&b5)&&&b5==w&&&b5)=true:=by decide +kernel)
 (eq:(i2 b5 (I a)).image f=U'.toFinset:=by decide +kernel):J b5 (I a) K (I a) :=
 Vk a d K U' f sub ok eq all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D6:c9 102 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gs:c9 46 511 [7,56,73,146] 5:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:c9 37 511 [7,56,73,146] 4:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q9:c9 350 511 [7,56,73,146] 7:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R0:c9 334 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C9:c9 342 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V9:c9 358 511 [7,56,73,146] 5:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J6:c9 285 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:c9 374 511 [7,56,73,146] 5:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:c9 375 511 [7,56,73,146] 5:=d4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A3:c9 485 511 [7,56,73,146] 4:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:c9 326 511 [7,56,73,146] 5:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:c9 359 511 [7,56,73,146] 3:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:c9 484 511 [7,56,73,146] 3:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:c9 47309 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(53469,6),(57582,6),(60942,6),(56784,6),(61152,6),(45243,5),(47883,5),(56589,4),(48048,4)]) 0x7fffffffffffffff 9150170671482912 10579815011596515 (V (G 0x820c31041851c63073883c9 Mn) (V (G 0x410820c31441851c63473883c9 Mm) (V (G 0x410820c32442852c63473883c9 V9) (V (G 0x1011821c32042852c63073883c9 V9) (V (G 0x1411821c32442852c63473883c9 V9) (V (G 0xc31041451c63073483c9 A3) (V (G 0xc32042452c63073483c9 A3) (V (G 0x820c32042852c63073883c9 oB) (V (G 0x1011421c32042452c63073483c9 Mp) q3)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:c9 229 511 [7,56,73,146] 7:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P0:c9 84 511 [7,56,73,146] 7:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:c9 1818 4095 [15,240,273,546,1092] 8:=d4 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:c9 2902 4095 [15,240,273,546,1092] 8:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oE:c9 39 511 [7,56,73,146] 3:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:c9 45 511 [7,56,73,146] 2:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oG:c9 47 511 [7,56,73,146] 2:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:c9 2477 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(45243,6),(57582,6),(48048,6),(60942,5),(56784,5),(61152,5),(53469,4),(47883,3),(56589,3)]) 0x7fffffffffffffff 9150170671482912 10865756771334371 (V (G 0x410c31441c63473083c9 Gs) (V (G 0x410820c31441851c63473883c9 Gs) (V (G 0x1011421c32042452c63073483c9 Gs) (V (G 0x810c32842452c63873483c9 Gt) (V (G 0x2012822c31041851c63073883c9 Gt) (V (G 0x1411821c32442852c63473883c9 Gt) (V (G 0x820c31041851c63073883c9 oE) (V (G 0xc32042452c63073483c9 oF) (V (G 0x820c32042852c63073883c9 oG) q3)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:c9 45517 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(56784,7),(53469,6),(57582,6),(60942,6),(48048,6),(61152,6),(45243,5)]) 0x7fffffffffffffff 2233928386592 2512078649570 (V (G 0x1011821c32042852c63073883c9 R0) (V (G 0x820c31041851c63073883c9 Mn) (V (G 0x410820c31441851c63473883c9 Mm) (V (G 0x410820c32442852c63473883c9 Mo) (V (G 0x1012023031442453461c72c83c9 V9) (V (G 0x1411821c32442852c63473883c9 Mo) (V (G 0xc31041451c63073483c9 A3) q3)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A4:c9 86 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:c9 29 511 [7,56,73,146] 4:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oJ:c9 14 511 [7,56,73,146] 3:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oK:c9 2476 4095 [15,240,273,546,1092] 8:=d4 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V0:c9 856 65535 [15,240,3840,4369,8738,17476] 8:=d4 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V1:c9 857 65535 [15,240,3840,4369,8738,17476] 8:=d4 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cw:c9 889 65535 [15,240,3840,4369,8738,17476] 8:=d4 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cx:c9 855 65535 [15,240,3840,4369,8738,17476] 6:=d4 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:c9 2364 4095 [15,240,273,546,1092] 8:=d4 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:c9 494 511 [7,56,73,146] 3:=d4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:c9 267 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zc:c9 229 511 [7,56,73,146] 6:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F5:c9 84 511 [7,56,73,146] 6:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:c9 1810 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cy:c9 3021 4095 [15,240,273,546,1092] 7:=d4 0xffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V2:c9 837 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:c9 2237 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F6:c9 2972 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cz:c9 2478 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V3:c9 790 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:c9 2477 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zd:c9 428 65535 [15,240,3840,4369,8738,17476] 8:=d4 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:c9 2075 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:c9 350 511 [7,56,73,146] 6:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:c9 2476 4095 [15,240,273,546,1092] 7:=d4 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:c9 2957 4095 [15,240,273,546,1092] 7:=d4 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:c9 854 4095 [15,240,273,546,1092] 7:=d4 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:c9 854 65535 [15,240,3840,4369,8738,17476] 6:=d4 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:c9 11 511 [7,56,73,146] 3:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:c9 10 511 [7,56,73,146] 2:=d4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:c9 13911 1048575 [15,240,3840,61440,69905,139810,279620] 9:=a7 (ds:=[(987135,7),(1044735,7),(1048335,7),(1048560,7),(721083,4),(917742,4),(723723,4),(855309,4),(855504,4),(921312,4),(905229,4),(974862,4),(766128,4),(905424,4),(768768,4),(978432,4),(723888,3),(975072,3),(908544,3)]) 0x7ffffffffffffffffffffffff 10549428537975522800823865557780512 12527445131256052147179330927732898 (V (G 0x810822852062472c824928a48d40e44f4d0 Cx) (V (G 0x30934a38b3cc40d44e48f4d0 Cx) (V (G 0x412452062872c834930a38b3cc44d40e48f4d0 Cx) (V (G 0x1411021831c42452062872c834930a38b3cc44d40e48f4d0 Zi) (V (G 0xc31041451c64074484c9 n7) (V (G 0x810c31841451c64874484c9 n7) (V (G 0x410c32442052c64474084c9 n7) (V (G 0x810820c32842052c64874084c9 n7) (V (G 0x1811021c32842052c64874084c9 n7) (V (G 0x2811824832441454462c74c9 n7) (V (G 0x820c33043853c64074884c9 n7) (V (G 0x410820c33443853c64474884c9 n7) (V (G 0x3011024033441454463c74c9 n7) (V (G 0x1011821c33043853c64074884c9 n7) (V (G 0x3412424433042054063c72c84c9 n7) (V (G 0x2412822c33443853c64474884c9 n7) (V (G 0x1411021c32442052c64474084c9 Db) (V (G 0x1411821c33443853c64474884c9 Db) (V (G 0x2012822c33043853c64074884c9 Db) q3)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:c9 859 65535 [15,240,3840,4369,8738,17476] 7:=d4 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zl:c9 315 65535 [15,240,3840,4369,8738,17476] 6:=d4 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zm:c9 317 65535 [15,240,3840,4369,8738,17476] 6:=d4 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zn:c9 295 65535 [15,240,3840,4369,8738,17476] 6:=d4 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dc:c9 13 511 [7,56,73,146] 3:=d4 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zo:c9 31 511 [7,56,73,146] 2:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:c9 15 511 [7,56,73,146] 1:=d4 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:c9 3 511 [7,56,73,146] 1:=d4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:c9 18013 1048575 [15,240,3840,61440,69905,139810,279620] 9:=a7 (ds:=[(987135,8),(1044735,7),(1048335,7),(1048560,7),(921102,5),(721083,4),(917742,4),(723723,4),(855504,4),(921312,4),(974862,4),(905424,4),(978432,4),(852189,3),(855309,2),(905229,2),(908544,2)]) 0xffffffffffffffffffffffff 2575544076654180371294889052192 3138944031596178061837468313761 (V (G 0x810822852062472c824928a48d40e44f4d0 Zk) (V (G 0x8108218518638930a34b3cc48d40e44f4d0 Zl) (V (G 0x812852462072c838934a30b3cc48d44e40f4d0 Zm) (V (G 0x18128238348414524634744824930b40c44d40e3cf4d0 Zn) (V (G 0x810c32842452c64874484c9 oI) (V (G 0xc31041451c64074484c9 Dc) (V (G 0x810c31841451c64874484c9 Dc) (V (G 0x410c32442052c64474084c9 oJ) (V (G 0x1811021c32842052c64874084c9 n7) (V (G 0x2811824832441454462c74c9 n7) (V (G 0x810c33843453c64874484c9 Dc) (V (G 0x1811021c33843053c64874084c9 n7) (V (G 0x2812422c33843453c64874484c9 n7) (V (G 0x820c31041851c64074884c9 Zo) (V (G 0x810820c32842052c64874084c9 Km) (V (G 0x810820c33843053c64874084c9 Km) (V (G 0x2813824832043054062c73c84c9 Zp) q3)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:c9 63917 65535 [15,240,3840,4369,8738,17476] 7:=d4 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:c9 63643 65535 [15,240,3840,4369,8738,17476] 7:=d4 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zt:c9 63642 65535 [15,240,3840,4369,8738,17476] 7:=d4 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:c9 1033817 1048575 [31,992,31744,33825,67650,135300,270600] 9:=a7 (ds:=[(913275,8),(980925,8),(1014750,8),(688821,5),(721622,5),(878618,5),(946204,5),(710304,5),(744128,5),(623219,4),(743446,4)]) 0xffffffffffffffffffffffff 37479099070394009632 43334922357309577313 (V (G 0xc31041451862072482892ca34b38c3cd40e48f4d0 Zr) (V (G 0xc210428534630738834934a38b34c3cd48e44f4d0 Zs) (V (G 0x410c21041852061c72482c934a30b38c40d48e44f4d0 Zt) (V (G 0x821031441c52463c74484c9 A3) (V (G 0x1814031c44054462474084c9 A3) (V (G 0xc11033442c53864874084c9 A3) (V (G 0xc10821033443053864874484c9 A3) (V (G 0x2811423c33041c54463872484c9 A3) (V (G 0x1811c22432c43053864074484c9 A3) (V (G 0x411031841452464073c84c9 Za) (V (G 0x410821032c43053864074484c9 Mp) q3)))))))))))
abbrev Xy:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1108237910536,2216475821072]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:J b5 (I 2047) 14 (I 2047):=Dd 2047 6 14 Xy (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=8726282760 then 1108237910536 else if w=17452565520 then 2216475821072 else w) (Aw (L:=[(893990887424,825170731008,7),(795642693952,623844001856,7),(934155389312,279172876288,7),(795652390912,211536576512,7),(481632858112,138001129472,8),(796273147904,74651271168,8),(1349693640704,1100585500672,7),(1581269561387,553787433,9),(1903744441152,761283086912,9),(1904499412992,1861348360192,9)]) (by decide +kernel) (V (G 0x3413824436446857469879c8909 Mq) (V (G 0x2011822c38047858c69c7948909 Q9) (V (G 0x1c12022c37c48058c69879c8909 P0) (V (G 0x4815025c37848058c69479c8909 Q9) (V (G 0x3016024839443456464c798844974a5cb90c oD) (V (G 0x4816027839445056868079c85c974a8cb90c Mr) (V (G 0x3c13024438447858c6a07948909 P0) (V (G 0xc31443053463c744860964a6cb74c94d98ea0f910 Ms) (V (G 0x1813027839442053868079c82493ca84ba0ca0d44e8cf910 oH) (V (G 0x6013027839446853868079c86c93ca84ba0c74d44e8cf910 oC) q3)))))))))))
abbrev Xz:W Nat:=[137438953535,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:J b5 (I 4093) 14 (I 4093):=Dd 4093 6 14 Xz (fun w:Nat=>if w=63 then 137438953535 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (Aw (L:=[(755915555141,618476339269,7),(893353996480,549755822144,7),(893354529088,274878955584,7),(893355594304,824635818560,7),(2830386594560,2272040845824,7),(2831460598592,74091332160,8),(1443276825216,1099511636480,7),(2822868566336,623845048384,7),(1993290913344,23135808,9),(893355061696,893354254400,8),(2566243050880,2272037774336,8)]) (by decide +kernel) (V (G 0x4814821835041852069c7948909 Q9) (V (G 0x4813021834c43451c69c7988909 P0) (V (G 0x3013829834845059c6208909 P0) (V (G 0x5413c22434843051869c7988909 Mq) (V (G 0x841542243804505206a479c8909 Q9) (V (G 0x4815425039c4785846807a4880980b90c Mr) (V (G 0x6c13c22436443451c6a07988909 P0) (V (G 0x4815029c3784805a46208909 Q9) (V (G 0x5817024032844856063073085496ca3cb6cc9cda0e98f910 Ms) (V (G 0x3013823439844855064c79c84c94ca9cb90c oK) (V (G 0x8817c2803a4440534638798828998a90c Yz) q3))))))))))))
abbrev Ya:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,140754940920848,281509881841696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:J b5 (I 4095) 14 (I 4095):=Dd 4095 13 14 Ya (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else if w=67645734912 then 4465692246016 else if w=1090785345 then 8797183807553 else if w=2181570690 then 17594367615106 else if w=4363141380 then 35188735230212 else if w=8726282760 then 70377470460424 else if w=17452565520 then 140754940920848 else if w=34905131040 then 281509881841696 else w) (Aw (L:=[(26869315403971,17729624997953,6),(26869315403971,17867063951425,6),(26869315403971,17798344474689,6),(26869315403971,17935783428161,6),(44461501448517,68719476805,6),(44461501448517,35253091565637,6),(53257594470790,18004502904836,6),(53257594470790,53188874993668,6),(27144193323011,9414568321025,6),(44736379375621,9345848836101,6),(150289495691281,8864812564497,6),(159085588717586,206158503952,6),(44873818329408,44530220924992,6),(53669911355776,35459250003968,6),(53669911355776,36009005817856,6),(161147475009536,143005231161344,6),(53532472401926,17798344482820,6),(44873818329408,35734127902784,6),(80058190434880,9414568313408,6),(28106266783744,9895604658176,6),(28106266783744,27487790702592,6),(46523169636672,35527986249792,6),(107271106379776,70987222614016,6),(108920575098880,72567770578944,6),(425030769115136,140806744899584,6),(163365523628032,145135534940160,6),(89404041855616,17935785525760,6),(54494546649088,35802848436224,6),(53807350309254,962072682500,7),(427005648571392,285873023224832,6),(53257594470790,53051436040196,6),(213649255826944,142936511612416,6),(47347804667904,9964341952512,6),(44461501448517,343597383749,6),(311231106514944,29756095463424,7),(45835892314117,1649268490245,7),(167881681743891,755914317841,7),(47897560502272,45698469855232,7),(356628314458624,74766790691328,6),(55731596320774,55181739827204,7),(429480355233792,426679768121344,7),(188085565652992,149533603397632,7),(178464816628992,37383395345408,6),(169943584813056,143555003752448,7),(222720243634176,81982352588800,7),(297522602053632,290341416730624,7),(63565517844928,1374390591552,8),(195506917172608,274883224576,8),(110582523019264,70922794958848,6),(251337191309312,246294899654656,7),(29343266910211,28656038584321,7),(168843759398912,26388283334656,7),(187260926428480,37727009506368,7),(88991722414730,687194776072,7),(291989065437184,9414576832512,6),(62053687493063,18073222381637,7),(63977950281735,206175207429,7),(27693949911043,18691697672193,6),(169118637307072,1099515896896,8),(63153200955847,17592187093061,8),(62328565428231,9552007274501,7),(183159215964160,178743654023168,7),(159085588717586,17798344548368,6),(88441966559882,17729624998408,6),(27419071230147,824633729089,7),(437727782764544,422214092455936,7),(221895197038144,8796099380800,8),(63290639937536,28106267041792,7),(47897560502272,44598958227456,7),(187810682328384,35184388932672,8),(182609460068352,142940806578176,6),(438002660674624,140739115748416,8),(152076487230528,140806224610368,6),(163090645648512,162727720911872,6),(115242562540352,44873818309184,7),(221620319129600,79164843556864,7),(31682900013248,4948876075072,7),(62053687493063,53257594470469,7),(115792321708864,43980468257344,7),(47072925471040,46797980434496,7),(231791231346304,2199023330816,8),(185748745704789,549755880533,8),(336244409788800,274887485440,8),(222995121542720,70368761022016,8),(182609460068352,147338853089280,6),(62466004382144,44873818316864,7),(45011257282885,44873818308677,7),(234017735681664,4398046586368,8),(28106266783744,10445360472064,6),(45973331267904,44873819357248,7),(120341765817165,5371855437,9),(169256076260563,137443222609,9),(135034023506880,135033788572224,9)]) (by decide +kernel) (V (G 0x419431c4185986b07ac8909 A4) (V (G 0x1c11829831841c5946b07ac8909 A4) (V (G 0x419431c4185986b07ac8909 C9) (V (G 0x1c11829831841c5946b07ac8909 C9) (V (G 0x82943184205986ac7b48909 Zb) (V (G 0x81202b43b44185ac6947988909 J6) (V (G 0x410829431c4205986b07b48909 D6) (V (G 0x819432041c5986b47b08909 Zc) (V (G 0x301302ac3344305b069c7948909 R0) (V (G 0x301302ac3384ac5b469c7948909 A4) (V (G 0x302ac3104405bc69479c8909 J6) (V (G 0x1019434043459c6bc7b08909 J6) (V (G 0x301182ac3384205b469c7988909 D6) (V (G 0x2011c29833843459c6b47b08909 F5) (V (G 0x3813429c32041c5986b47b08909 D6) (V (G 0x701402bc3644345b06a479c8909 C9) (V (G 0x410829433443859c6b07b48909 R0) (V (G 0x381202b43304185ac69c7988909 F5) (V (G 0x301182ac33c4245b869c7988909 C9) (V (G 0x481302ac34c4345b06a079c8909 F5) (V (G 0x4c1342b03484305ac6a079c8909 D6) (V (G 0x201182983684605a46b47ac8909 C9) (V (G 0x3c1542b83384505b469c7a08909 C9) (V (G 0x6c1542b83684505b46a47a08909 A4) (V (G 0x401702bc3444745c069c7a48909 J6) (V (G 0x881402bc37c4345b06a879c8909 A4) (V (G 0x1c12429834c4545a06b07b88909 C9) (V (G 0x3813429c35044c5a06b47b08909 R0) (V (G 0x413421c3b041c5386207b489499ca98b90c Kj) (V (G 0x8c12c2c03884285bc6a87988909 A4) (V (G 0x201082b431c4b45b06987948909 D6) (V (G 0x701282bc36c4245b86a47988909 A4) (V (G 0x481502a03604685a46ac7b48909 R0) (V (G 0x181202983184985946ac7b48909 J6) (V (G 0x601642743a444854c65c7a08ac9b0ac0b90c Cy) (V (G 0x501382b44485306507ac8a099ca94b90c V2) (V (G 0x1011039444053463079c8bc9b0aacb90c Kk) (V (G 0x481302603ac4505386687b48a099caa4b90c F6) (V (G 0x841242b838c42c5c06a87988909 A4) (V (G 0x41642343b04345686387b48949a4a9cb90c F6) (V (G 0x8c1442743c04885406707bc8a899caa4b90c Cz) (V (G 0x481582503a04605706687a48ac9bcab4b90c V3) (V (G 0x681202b43704285bc6a47988909 F5) (V (G 0x4013023439c4705606647a48bc9acab0b90c Da) (V (G 0x3013c24039c46056c6707a48ac9b8abcb90c F6) (V (G 0x601302783ac47454468c7c08a499caa8b90c Kk) (V (G 0x1c12021839844c5506487a0834938a30b9ccb0db4eacf910 Zd) (V (G 0x2811c22039845854c6507a0840934a38b9ccbcdb0eb4f910 V1) (V (G 0x3c13829c3844805a86b87b48909 F5) (V (G 0x3814023c39c4805886847a88b49bcab8b90c Kj) (V (G 0x601302603ac4645346307b08a499ca94b90c Da) (V (G 0x3413024039c44c5486587a08b09acabcb90c V2) (V (G 0x201182283984685606707a48b49acabcb90c Cz) (V (G 0x3c10c2243b84345b861c7b089c994a98b90c V3) (V (G 0x3014429c34845c5a06ac7c08909 C9) (V (G 0x419441c5186207988b09acab4b90c Cz) (V (G 0x82944605686647a48ac9b4ab0b90c Ze) (V (G 0x4c1b034844c5ac6a07948909 F5) (V (G 0x5814824c3a044053063479c828934a9cb98cbcdaceb0f910 V1) (V (G 0x411c24c3b044c5206507b48b4950a48bacc94d98ea0f910 V0) (V (G 0x9443053463879c8ac9b0ab4b90c Da) (V (G 0x381682803b44405706887bc89c9a4aa8b90c F6) (V (G 0x411029433444059c6b07bc8909 Zf) (V (G 0x410c29431c4245986b07b88909 A4) (V (G 0x301182303ac43451c6b089c998a94b90c V3) (V (G 0x741702603a448c5886787a88c09bcaacb90c V2) (V (G 0x181482303ac4285586407bc824954a3cbb8c98da0e9cf910 Cw) (V (G 0x4c1482503a043453063879c8b09acab4b90c F6) (V (G 0x301482603ac4385506687b489c9a0aa4b90c Zg) (V (G 0x201382683b44185306607ac828940a70bbcc98d9cea4f910 V0) (V (G 0x701682a43884805a86bc7b48909 F5) (V (G 0x281702883bc4185606787ac82c974a8cbc0c98da4ea8f910 Cw) (V (G 0x281702bc3184605ac6987a48909 J6) (V (G 0x881282bc37c41c5b06a87988909 D6) (V (G 0x1812022439843053863c79c8ac9b4ab8b90c Kl) (V (G 0x541482583a043c53064079c8b89acabcb90c V2) (V (G 0x301782183ac43457c61c7b089c9a8a98b90c V3) (V (G 0x819442051c6988b49b0aacb90c Cy) (V (G 0x201182243984505486547a08b49acab8b90c Zh) (V (G 0x601302183ac4685386207b48a499ca98b90c Kl) (V (G 0x7016426c3a442851c624798840934a3cb9ccbcdb0eb8f910 V0) (V (G 0x4013023839c440638794828938a98cbcdaceb4f910 Cw) (V (G 0x2c11c22039845c54c6507a0844934a38b9ccc0db0eb4f910 V1) (V (G 0x2413c26c3b84185306607ac828940a70bbcc98d9cea4f910 V1) (V (G 0x881802a83704685a46bc7b48909 D6) (V (G 0x3013823439c41852061c7988ac9b4ab0b90c F6) (V (G 0x181302183ac4205386b489899ca94b90c Cy) (V (G 0x8817c2843a842851c624798840934a3cb9ccbcdb0eb8f910 V0) (V (G 0x3013429c34844c5a06ac7b08909 D6) (V (G 0x201382503b44185306487ac89899caa0b90c F6) (V (G 0x820c394418520624798848950a54ba0c78d80e84fa90ad1b52b93914 Zj) (V (G 0x1039441851c628798830934a40b9cc48d4ce58fa10ad1b12bd3914 Zq) (V (G 0x1811c22032449853063473883c99ca60b64c68d6cea4fad0b11b52b93914 Zu) q3))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma It:e7.all (fun x=>(Nat.land x b5==x)&&(x != 0)&&(x != b5))=true:=by decide +kernel
lemma Un:e7.Nodup:=by decide +kernel
abbrev F (M a k:Nat):=c9 e9 M (I a) k
abbrev J3 (a:Nat) (ds:W (Nat×Nat)):=∀ p ∈ ds,F p.1 a (p.2-1)
lemma U {a:Nat}:J3 a []:=q3
lemma B {M a k:Nat} {ds:W (Nat×Nat)} (p:F M a k) (q:J3 a ds):J3 a ((M,k+1)::ds) :=
 V (P:=fun x:Nat×Nat=>F x.1 a (x.2-1)) p q
lemma N {M a b k:Nat} (p:F M b k)
 (ok:V4 0 M M e9 e9 (I a) (I b)=true:=by decide +kernel):F M a k :=
 G 0 p ok
lemma a8 {T a:Nat} {ds:W (Nat×Nat)} (p:J3 a ds)
 (ok:ds.all (fun x=>(T&&&x.1)==(e9&&&x.1))=true:=by decide +kernel) :
 ∀ x ∈ ds,c9 T x.1 (I a) (x.2-1):=by
 intro x hx;have e:=beq_iff_eq.mp (bk.mp ok x hx);simpa only[c9,e] using p x hx
lemma a5 {M a k:Nat} (p:c9 (e9&&&M) M (I a) k):F M a k:=by
 simpa only[F,c9,be,ce] using p
lemma c6 {M a k:Nat} {e:W Nat} {ds:W (Nat×Nat)}
 (d gd bi:Nat) (p:J3 a ds)
 (ok:n6 M (e9&&&M) (M^^^(e9&&&M)) d gd bi k ds=true:=by decide +kernel)
 (hd:(m2 d gd bi k e M (i3 M (e9&&&M) ds (I a))).all
 (fun s=>!c8 M (e9&&&M) (M^^^(e9&&&M)) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel) :
 J M (I a) k e:=S7 ok p hd
lemma Cl {M a k:Nat} {ds:W (Nat×Nat)} (d gd bi:Nat) (p:J3 a ds)
 (ok:n6 M (e9&&&M) (M^^^(e9&&&M)) d gd bi k ds=true:=by decide +kernel)
 (hd:([⟨0,Nat.sub bi (f4 (i3 M (e9&&&M) ds (I a))),i3 M (e9&&&M) ds (I a)⟩]:W f9).all
 (fun s=>!c8 M (e9&&&M) (M^^^(e9&&&M)) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel) :
 J M (I a) k (I a):=Hq ok p hd
lemma b7 (w:ℕ) {M K:ℕ} {A d c:W ℕ}
 (g:J M d K c) (f:J M A K (w::c))
 (e:A.all (fun a=>a==w||d.contains a)=true:=by decide +kernel):J M A K c:=q2W w e g f
lemma b8 {M K:ℕ} {A d c:W ℕ} (h:J M A K c)
 (e:c.all (fun r=>d.contains r)=true:=by decide +kernel):J M A K d:=q2V e h
lemma g2 {M_sub K_sub K m:ℕ} (p:k5 M_sub (I m) K_sub)
 (h:Ap M_sub K_sub K (I m)=true:=by decide +kernel):J b5 (I m) K (I m) :=
 Sd It Un h p
abbrev cx:=I 4094
abbrev cy:=I 3583
abbrev cz:=I 4031
abbrev da:=I 4093
abbrev db:=I 4091
abbrev dc:=I 3071
abbrev dd:=I 4063
abbrev de:=I 4079
abbrev df:=I 4087
abbrev dg:=I 3839
abbrev dh:=I 4029
abbrev di:=I 4027
abbrev dj:=I 3999
abbrev dk:=I 3837
abbrev dl:=I 3582
abbrev dm:=I 3581
abbrev dn:=I 3579
abbrev dp:=I 3551
abbrev dq:=I 3069
abbrev dr:=I 4030
abbrev dt:=I 3967
abbrev du:=I 3966
abbrev dv:=I 3835
abbrev dw:=I 3575
abbrev dx:=I 3567
abbrev dy:=I 3070
abbrev dz:=I 3067
abbrev ea:=I 3055
abbrev eb:=I 4023
abbrev ec:=I 3965
abbrev ed:=I 3838
abbrev ee:=I 3831
abbrev ef:=I 3807
abbrev eg:=I 3063
abbrev eh:=I 2046
abbrev ei:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ej:=0xfffffffffffffffffffffffff
abbrev ek:=17452565520
abbrev el:=67645734912
abbrev em:=4363141380
abbrev en:=0x7fffffffffffffff
abbrev eo:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ep:=0x7ffffffffffffffffffffffff
abbrev er:=34905131040
abbrev et:=2181570690
abbrev eu:=1056964608
abbrev ev:=8726282760
abbrev ew:=0x31951d42132562972d830f61b7a1
abbrev ex:=1090785345
abbrev ey:=16515072
abbrev ez:=0xffffffffffffffff
abbrev fa:=51266911168
abbrev fb:=24702186944
abbrev fc:=0x841061991da21c25b29e2dd39041251659861f6606a26e17247638228a4
abbrev fd:=0x841061991da21c25b29e2dd3904124994da51b55c59d5de61f6606a26e1724763
abbrev fe:=392000960
abbrev ff:=258048
abbrev fg:=31146235712
abbrev fh:=0x1105d0970c510b16318e1da21425d29a2e03593933d141945f4db55759b5e165c7627e2863
abbrev fi:=34359738367
abbrev fj:=0x820820820820
abbrev fk:=25088061440
abbrev fl:=0x1104d08e0cf1101521971d32142552962d832335f3a03e14224644a14e252355f5a05e461f6606a16e27237647a37e3823863
abbrev fm:=33294251968
abbrev fo:=25088061463
abbrev fp:=0x820820820820820820820820820
abbrev fq:=0x30430850c51061891c920b24b28c31b35939d3da41e45c49d4db51e55959c5da62165f6a36e07247627a27e4824863
abbrev fs:=0x20820820820820820820820820820820820820820820820
abbrev ft:=2233928386592
abbrev fu:=9150170671482912
abbrev fv:=59993193920
abbrev fw:=59993190400
abbrev fx:=0x1f04d09f0d31071591a01ce20d25428e2da3233513a03d745d4a24d75225dc62166069f6e272375f7a47e3
abbrev fy:=0x1f04d0870df1131591a11cf2612952db3203e041445a4a24e052155f59f5dc6236606a16e271f75f7a4863
abbrev fz:=0x1104d08e0cf1101521971d32142552962d831d35939a3db41c45e49b4dc51d55959a5de7a37e3823863
abbrev ga:=57811619840
abbrev gb:=0x820820820820820820820820820820820820820
abbrev gc:=0x20820820820820820820820820
abbrev gf:=68719476735
abbrev gg:=46903767083
abbrev gh:=16110121920
abbrev gi:=0x1061991da21b25c29e2dd4125988a4
abbrev gj:=0x8419f1e02222612a32e439051669c
abbrev gk:=0x50c518b24b3173543953d34164584a34e052155f5a25e461f6606a16e27237647a3863
abbrev gl:=0x30841a11e022225f2a32e430f3904a24e051f5615a35e461f6606a16e27237647a1822
abbrev gm:=0x70490880cb10a14c3133553943d741645865b6dd7e1863
abbrev gn:=0xc524b3d15576dd863
abbrev gp:=49085340480
abbrev gq:=0x1005c09612214a1921de2182a435939341f4db5a1720
abbrev gu:=0x1f0630a10e01221641991dd21b25a29c2de3513d149f4e25215635a05e465c6dd
abbrev gv:=0x20820820820820820820820820820820
abbrev gw:=64340865083
abbrev gx:=0x518b31d35a39b3dc41945e4a34e052156259f5e4
abbrev gy:=66521911357
abbrev ia:=24702185495
abbrev ib:=57797729600
abbrev ic:=51254590400
abbrev ie:=0x10628c41259871e8a4
abbrev ig:=0x1f0600a10e212316449f4e05215625a35e461f6606a16e2723764
abbrev ii:=0x30430850c510618f1cd21124e2922d031b35939d3da41e45c49e4dd51c55b59a5d962165f6a36e07247627a07e28228648a4
abbrev ij:=51266908160
abbrev ik:=25082033623
abbrev il:=24702186967
abbrev im:=0xe0600a00c811415a1911e321424b2972dd30f3613a03d441545b4a04df5215615a05d961f6626a36e07217607a37e4822
abbrev io:=0x180530960d41151571921cd21024e28f2d132435f3a23e04214634974d851855762166369f6e47207627a27e1824863
abbrev ip:=0x150530960d41181571961d52142532972d831b35939c3da41e45d4944d651659862165f6a26e07247637a07e28228a4
abbrev iq:=0x1204f0910cd10e15019e1db21d25929a2dc3243613a33df42046249f4e05215625a35e461c65d69d6de7a47e1823864
abbrev ir:=0x8419f1e02222612a32e439051661f6606a16e2723764822
abbrev it:=0x2104f0c911515b1a01ce20f24e2942da32435239b3da41845e4a24da51b55e59e5dc61f6646a16e072275f7a3864
abbrev iu:=0x1904d0870d311915f19a1ce20e25428d2e031d35139d3d741946349b4dd51955959a5e161c69d7627a27e3823863
abbrev iv:=0x170630910c510b15d1961e221024b2dc31335f3933d74164594944e051f5635a25da61f6616a06e37227607a17e4
abbrev iw:=392000983
abbrev ix:=0xe0600a00c811415a1911e321424b2972dd35f39f3d141345949f4e15205615a05db61f6626a36e07217607e4822
abbrev iy:=8521760
abbrev iz:=50164067246
abbrev ja:=0xfffffffffffffff
abbrev jb:=0x1104f08e0cd11015218b1c924b3233613a03df42246449f4e15205625a35e46236606a16df7227647a27e1863
abbrev jc:=0xc04908a0c710814b19e1db21c25929a2dd3243613a23df42046349a4d951e55d59c5db62366269f6e4721760
abbrev jd:=0xc04908a0c710814b1921cf21024d28e2d13243613a23df4204634a14e452356059f5e26226636a06e172475f
abbrev je:=0x50850c51971d42132552962d83163543973d34154584a34e051f5615a25e461f6606a16e27237647a3823863
abbrev jf:=0xa05009611c1621cd2132992df39441a46059b5e1763
abbrev jg:=0x2104f0950d510915b19f1cd21326129f2d93203943d442045a4a25165a15dc6236606a16e271f75f7a4822
abbrev jh:=0x120640980c611e14c18f1e121525829b2d535f3933d24194534e251659c61f6606a26e47207617e3824864
abbrev ji:=0x1206408c0d810615e18d1df20d2532922d930f3613d541945b4954e25985dc62166069f6e27247607a17e3
abbrev jj:=0x705308d0d910715f1881d420e25a2932e030e3553db41546149a4d651b55c5995e261a6dd7637a07e2863
abbrev jk:=0xffffffffffffff
abbrev jl:=0x60460861061981d32142562952d732435f3a03e24214634974d851759861e65e69e71e7a37e48238a4
abbrev jm:=33286125504
abbrev jn:=0x704808a0c910b14c39051661f6606a26e1723764
abbrev jo:=0x70480890ca10b14c
abbrev jp:=0x31061951d42132562982d730f41261b71e7a18a4
abbrev jq:=545392672
abbrev jr:=0x2106009f0e21231641951d42132562972d830f49f4e05215625a35e461f6606a16e27237647a1
abbrev js:=0x170530950d41161581911cd20f24e2902d231d35939b3da41c45e4964d761a65c6dd7a37e3863
abbrev jt:=0x50850c51971d42132552962d831d35a3993db41c45e4a34e051f5615a25e461c69d7a1822863
abbrev ju:=0x30840c51a11e022226329f2e431b35a39c3dd41945e4a24e052355f5a15e461c69d7a3823863
abbrev jv:=0x2008e0da10815419f1e020d25929f2d332235a3903dc4194564a451655e5a462169c7227a3
abbrev jw:=0x1804609e0cc1121641961cc21c2902e231436439a3e24244604d85195985df65e71e7618a4
abbrev jx:=0xb0450910d711d1631cb20d2532992df3513d541b4614994dd51b55d59a5e06dd7627e3863
abbrev jy:=0x1991da21b25c29d2de4994da51b55c59d5de
abbrev jz:=255652800
abbrev ka:=0x30430841061951d32162542982d730f34f3904124964d562165f6a26e07247637a27e1
abbrev kb:=0x20820820820820820
abbrev kc:=51266908207
abbrev kd:=0x1106308b0d715d18f1e12552db35f3d34594e25dc61f6606a16e27237607e4
abbrev ke:=5938294397
abbrev kf:=0x704808a0c910b14c39051669c822
abbrev kg:=1048575
abbrev kh:=62781182338
abbrev ki:=22554170688
abbrev kj:=0x850c519f1e02232612a22e431f3603a23e342146451755769d6dd
abbrev kk:=0x1f0600a10e212316431f3603a13e242346461f6606a16e2723764
abbrev kl:=0x1f0600a10e21231641991da21b25c29d2de61f6606a16e2723764
abbrev km:=0x1f0600a10e21231641991da21b25c29d2de49f4e05215625a35e4
abbrev kn:=0xa0480870c910b14c1961d42132552972d831039061c69c7a2822
abbrev ko:=0x70490880cb10a14c3133553943d741645861f6616a06e3722764
abbrev kp:=0x70480890ca10b14c1991da21b25c29d2de4994da51b55c59d5de
abbrev kq:=3994560
abbrev kr:=0xffffffffffffffffffffffff
abbrev ks:=0x10618d1ce20f2502922d131935a39b3dc41e45d59871e8a4
abbrev kt:=0x8419f1e02222612a32e439049f4e05215625a35e469c822
abbrev ku:=0x841991da21c25b29d2de3904994da51b55c59d5de69c822
abbrev kv:=0x440841ca20a3133563943d54174584d551665c69c7e2822
abbrev kw:=0x430c51c924b3133553943d741645861f6616a06e3722764
abbrev kx:=0x1040000000000040000000000041001000000000000041
abbrev ky:=0x1000001000000041000000040000000041041041001001
abbrev kz:=0x1000000040001041040041041001001000041001040000
abbrev la:=0x1000000001040001000040001000041000000000000041
abbrev lc:=48330365760
abbrev ld:=22906490880
abbrev lf:=22900985856
abbrev lg:=0x4d0990c711315f1d021c2962e239a41446051d5e3761
abbrev lh:=0x1000000001000041040041000000001001000001000
abbrev li:=0x820820820820820820820
abbrev lj:=0x8410620a28c39041251659861f6606a26e1724763
abbrev lk:=0x40000001000041041040041001041040000000000
abbrev ll:=0x130540960d511715819f1e02222612a32e439069c
abbrev lm:=4294967295
abbrev ln:=0x608518c20b3243603a33e242145f49851761e69d
abbrev lp:=0x604318c1c93243613a03e242345f4984d561e65b
abbrev lq:=0x504318b1c93233613a03e241f4644974d561d65b
abbrev lr:=0x20820820820820820820
abbrev lu:=0x40041041041001001041040040041040040040
abbrev lv:=0x40001001041041000001000000000000001000
abbrev lw:=0x1041000000000000041000040040040041000
abbrev lx:=0x1000000001041000040041000000000001000
abbrev ly:=57797726208
abbrev lz:=49085153280
abbrev ma:=42540625920
abbrev mb:=40359055360
abbrev md:=24696157632
abbrev me:=22548665664
abbrev mf:=20401173696
abbrev mg:=14180156224
abbrev mh:=13962051584
abbrev mi:=12888048384
abbrev mj:=0x1991da21b25c29d2de
abbrev ml:=0x40041041000000000000041041000001001
abbrev mm:=0x40041000000041000000001041000000000
abbrev mn:=0x1f0600a10e212316461f6606a16e2723764
abbrev mo:=0x1041041041001041041041041001041040
abbrev mq:=0x1000001041000040041041000040040000
abbrev mr:=5936196672
abbrev ms:=5936193536
abbrev mt:=5934033472
abbrev mu:=5934030893
abbrev mv:=133152
abbrev mw:=0x40000001040000001001001040001000
abbrev mx:=0x1041000001040041001041001000040
abbrev my:=0x820820820820820
abbrev mz:=0x431c93133553943d641745865b7e1
abbrev na:=0x40041040001041001040041040041
abbrev nd:=0x160540950d311715818a31061c7a2
abbrev nf:=391999488
abbrev nh:=385971671
abbrev ni:=0x3fffffffffffff
abbrev nj:=55616679987
abbrev nk:=54056997248
abbrev nl:=54056996864
abbrev nm:=49073544000
abbrev nn:=47244823296
abbrev np:=46903769792
abbrev nq:=46892494891
abbrev nr:=45332877696
abbrev ns:=45332877314
abbrev nt:=23622411648
abbrev nv:=22900985877
abbrev nx:=20406153216
abbrev ny:=20401172499
abbrev nz:=18253681728
abbrev oa:=15267324800
abbrev ob:=15032443790
abbrev oc:=15032443776
abbrev od:=13962105664
abbrev oe:=13962052416
abbrev og:=13958644544
abbrev oh:=0x41001040000041000000001040
abbrev oi:=0x41001040000000000001041040
abbrev oj:=0x40041000041041041001000001
abbrev ol:=0x40041000040000001001040001
abbrev oo:=0x40000040000000000000041000
abbrev oq:=0x40000000040041041040041000
abbrev os:=0x3ffffffffffff
abbrev ot:=1864128
abbrev ou:=0x1000000000000001041000000
abbrev ov:=7633661952
abbrev ow:=262143
abbrev ox:=0x40001040040000040041041
abbrev oy:=0x40001000000000040040000
abbrev oz:=822284288
abbrev pa:=698613760
abbrev pb:=587345920
abbrev pc:=357912597
abbrev pe:=357912576
abbrev pf:=323825664
abbrev pg:=318844947
abbrev ph:=285282321
abbrev pk:=0x1001000041041000001
lemma s0:F 221512512 4095 5:=a5 <| d4 kg
lemma s1:F 53448278016 4095 5:=G 0x850c61991da21d25e29b2dc31935a39b3dc41d45e51755861f6606a36e4721762 s0
lemma f7:F 357827904 4095 5:=G gn s0
lemma v8:F ny 4095 5:=G ko s0
lemma Hd:F pg 4095 5:=G gm s0
lemma G6:F oe 4095 5:=a5 <| d4 ow
lemma Sb:F 22554084672 4095 5:=G gn G6
lemma Ab:F 22906404864 4095 5:=G kj s0
lemma y4:F 22554169344 4095 5:=G je s0
lemma i5:F 29127 4095 5:=a5 <| d4 kg
lemma G3:F lf 4095 5:=G gu i5
lemma L4:F pe 4095 5:=G js i5
lemma G4:F ld 4095 7:=a5 (a7 gf iy 8788065 (a8 (B Ab (B y4 (B G3 (B L4 U))))))
lemma Z2:F ly 4095 7:=G 0xe09a0c812015419021c2a22d630f35a39b3dc42145549b4da51955c59f5db62166069d6e272375f7a18a4 G4
lemma q2X:F 42530402304 4095 7:=G 0x1004409c0ca1221561911e221d24b2a32d730f35c39b3dd42145549b4dd51956159f5db61c6636a36e27207607a27e18a4 G4
lemma L5:F 47982840576 4095 5:=G jc i5
lemma Z3:F 44722028544 4095 5:=G 0x840c61061991da21c25e29b2dd31935a39e3dd41c45b51655859861f6606a26e4721763 s0
lemma q2Y:F 40358903808 4095 5:=G 0xc61061991da21b25e29c2dd31935a39b3dd41e45c5585988648a4 G6
lemma q2Z:F 39738149184 4095 5:=G 0xc610624c28c3d24125585986de71e8648a4 G6
lemma Gw:F 14180155392 4095 5:=G 0x8419f1e02222612a32e431f3603a13e242346451669c822 s0
lemma r6:F 12483 4095 3:=a5 <| d4 511
lemma Z4:F 79059 4095 4:=a5 (a7 ow 32 32 (a8 (B r6 U)))
lemma q30:F 44034165312 4095 4:=G 0x160620840d010a15c1981e421c25228c2de31335f3963d34184594944e052255f5a45da6226616a06df71f7607a47e3822 Z4
lemma q31:F 630458688 4095 4:=G 0x70490880ca10c14b1991db21a25c29e2dd3133553943d64184574994db51a55c59e5dd65b71e7e18a4 Z4
lemma q32:F 221511693 4095 4:=G 0x1505b0890cf1091611961dc20a25028f2e23133593963d341545f4944da51c55959b5e061b65d7637a07e3822863 Z4
lemma G5:F 221512525 4095 6:=a5 (a7 lm 2080 2144 (a8 (B s0 (B q32 U))))
lemma q33:F 766774080 4095 6:=G jw G5
lemma q34:F 44722031168 4095 6:=G 0x704808a0cc10914b1991da21c25e29b2dd31935a39d3db41e45c51655859861f6606a26e47217638228648a4 G5
lemma q35:F 49085156160 4095 8:=a5 (a7 ja kb 0x218638e28a28a28a2 (a8 (B G6 (B s0 (B L5 (B Z3 (B q2Y (B q2Z (B Gw (B q30 (B q31 (B q33 (B q34 U)))))))))))))
lemma Rq:F 26850201600 4095 5:=G 0x170530960d41151581911cd21024e28f2d232335f3a23e04214644954d751755762266169f6e37207647a07e2823863 i5
lemma R1:F me 4095 5:=G gk s0
lemma Gx:F 30064887552 4095 5:=G 0xb04908a0c710814c1911cf21024d28e2d23233613a23df4204644a24e352056159f5e461f6606a16e27237647a37e1822863 i5
lemma Gy:F 77843 4095 3:=a5 <| d4 255
lemma q36:F 1311045 4095 3:=G jj Gy
lemma n1:F 1835463 4095 4:=a5 (a7 kg 32 32 (a8 (B q36 U)))
lemma Z5:F 3461952 4095 4:=G jf n1
lemma R2:F 95703 4095 6:=a5 (a7 fi 32 32 (a8 (B i5 U)))
lemma q37:F 26850203200 4095 6:=G iv R2
lemma q38:F 13962104832 4095 4:=G jg n1
lemma Z6:F 13958697792 4095 4:=G fy n1
lemma R3:F od 4095 6:=a5 (a7 gf iy 8788064 (a8 (B G6 (B Z5 (B q38 (B Z6 U))))))
lemma Rr:F fg 4095 8:=a5 (a7 en fu 9436252034705570 (a8 (B y4 (B Sb (B G6 (B Rq (B R1 (B Gx (B Z5 (B q37 (B R3 U)))))))))))
lemma Rs:F lc 4095 8:=G ie Rr
lemma Rt:F 23622410240 4095 3:=G im r6
lemma q39:F 22548664320 4095 3:=G 0x1f04d09f0c71131591a11cf21f25f2952db3233513933d541745d4a04d75235605da6226636a16df72075f7a4822 r6
lemma Ru:F 20401172480 4095 3:=G ix r6
lemma q3a:F 7516221440 4095 3:=G 0x1f04d09f0c71131591a11cf21f25f2952db3203a03e041445a4a24e052155f59f5dc6236606a26e171f75f7a4823 r6
lemma Z7:F 23622410262 4095 5:=G 0x90470880cb10a14c1881c93153533943d74164584944d562165f6a06e37227647a07e1 s0
lemma D7:F 117469191 4095 5:=G jy i5
lemma Gz:F ov 4095 5:=G km i5
lemma Ha:F nv 4095 6:=G 0x1f04d0990c711f1531a11cf21b25b2992d532335139d3d941f4574a04df51a55d5a35df62266269c7217617a47e3 R2
lemma D8:F 221565760 4095 6:=a5 (a7 fi 2080 2144 (a8 (B s0 (B Z5 U))))
lemma q3b:F 23991509014 4095 6:=G 0x90470880cb10a14c1881c931b35939a3dd41c45e49a4db51955c59d5de62165f6a06e37227647a17e1 D8
lemma Z8:F 218157888 4095 3:=a5 <| d4 ow
lemma q3c:F 218157901 4095 4:=a5 (a7 gf 32 32 (a8 (B Z8 U)))
lemma q3d:F 25081937943 4095 4:=G 0x470990df10d1531991c921b26128f2d531935b39a3e041b45449f4e151c5625a05e269d6e37607e3823864 q3c
set_option maxHeartbeats 0 in
lemma Rv:F 25082032151 4095 8:=a5 (a7 ez lr 0x238618a28a49249228a2 (a8 (B G3 (B v8 (B Hd (B Rt (B q39 (B Ru (B q3a (B Z7 (B D7 (B Gz (B Ha (B q3b (B q3d U)))))))))))))))
lemma Rw:F 58254 4095 5:=G 0x418a31049661c7a2 i5
lemma Z9:F ot 4093 5:=a5 <| d4 ow
lemma q3e:F ot 3839 5:=G 0x1604a09011c1621951c920f25029b2e13133553933d641945f49459a5e061a65b7637a07e1 Z9
lemma q3f:F 119304192 3839 5:=G 0x1605c09010a1621951db20f25028f2e13133593933d641545f4944da51955c59b5e061b65d7637a07e3823 Z9
lemma L6:F 3728256 4095 5:=G nd i5
lemma q3g:J jz dg 8 []:=e5 [] (show F jz 3839 8 from a5 (a7 ja jq 579479650 (a8 (B (N s0) (B (N D8) (B q3e (B q3f (B (N L6) U))))))))
lemma q3h:F 187478016 3583 5:=G 0x1505b08f0cf1091611961dc21024f28f2e23133593933d541645f4944da51955b59c5e061c65d7637a07e3823863 Z9
lemma f1:F 24966 4094 4:=a5 <| d4 255
lemma v7:F 1864135 4094 7:=a5 (a7 fi iy 9054433 (a8 (B (N i5) (B (N r6) (B (N n1) (B f1 U))))))
lemma Rx:F kq 3583 7:=G jf v7
lemma q3i:J jz cy 8 [em]:=c6 ja mv 133282 (B (N s0) (B q3h (B Rx U)))
lemma j1:F 29127 4091 6:=a5 <| d4 kg
lemma q3j:F 58254 4091 6:=G 0x418a31049661c7a2 j1
lemma q3k:F 234939278 4091 7:=a5 (a7 lm 32 32 (a8 (B q3j U)))
lemma q3l:F 251720640 3967 7:=G lg q3k
lemma q3m:F 3728256 3967 6:=G 0x1605008a11c1621951cf29b2e131441a4605995df763 j1
lemma q3n:J jz dt 8 [em,ev]:=c6 ja 2080 2144 (B q3l (B q3m U))
lemma j5:F pg 4091 6:=a5 <| d4 kg
lemma Ry:F 318846144 4091 6:=G jo j5
lemma L7:F 385971648 4091 7:=a5 (a7 fi 32 32 (a8 (B Ry U)))
lemma q3o:F 221565760 4031 7:=G 0x1405a08e0da1081601961dc21025a29a2e23133593933d441645f4974dd51655c59a5e361c65b7617a37e1823863 L7
lemma q3p:J jz cz 8 [et,em,ev]:=c6 ja 32 32 (B q3o U)
lemma R4:F 184595136 4095 5:=G 0x704808a0c910b14c1991da21c25b29d2de3904994da51c55b59d5de822 i5
lemma R5:F 2929344 4095 5:=G kn i5
set_option maxHeartbeats 0 in
lemma q3q:J jz e7 8 [ex,et,em,ev]:=c6 ja jq 579475618 (B s0 (B L6 (B D8 (B R4 (B R5 U)))))
lemma q3r:J jz e7 8 [et,em,ev]:=b7 ex q3p (b8 q3q)
lemma q3s:J jz e7 8 [em,ev]:=b7 et q3n (b8 q3r)
lemma q3t:J jz e7 8 [em]:=b7 ev q3i (b8 q3s)
lemma q3u:J jz e7 8 []:=b7 em q3g (b8 q3t)
lemma q3v:F jz 4095 8:=K9 (h7 q3u)
lemma q3w:F 50344128 4095 3:=G kp r6
lemma Rz:F 85197120 4095 3:=G 0x70490880ca10b14c1991db21a25c29d2de3133553943d64174584994db51a55c59d5de65b7e1 r6
lemma q3x:F 318846144 4095 5:=G 0x430c51c924b3133553943d741645865b6dd7e1863 s0
lemma q3y:F 374956032 4095 4:=G fh n1
lemma L8:F pf 4095 5:=G fz i5
lemma Hb:F 385971648 4095 6:=G 0x1004409c0ca1161621911d621d24b2972e330f35c39b3dd41546149b4dd51955959b5df61c65b7607a17e2822863 D8
lemma Sa:F 391906752 4095 6:=G 0x1604409c0ca1101621971d021d24b2912e331435139a4604d65195575df65c6dd7617e2863 D8
lemma q3z:F fe 4095 8:=a5 (a7 en fu 9436184389503138 (a8 (B f7 (B L4 (B q3w (B Rz (B q3x (B q3y (B L8 (B Hb (B Sa U)))))))))))
lemma d8:F 77843 4094 4:=a5 <| d4 255
lemma K0:F 3408704 4093 4:=G gm d8
lemma Eb:F 3408717 4093 5:=a5 (a7 16383 32 32 (a8 (B K0 U)))
lemma oT:F 15032442880 3967 4:=G 0x206008e0c811415a1881e22102962dc30e36141545b4a04df5215625a05d961f6636a16e27207607a37e4 f1
lemma oU:F 58240 3967 4:=G 0x204808e0d411a16018e1c920f25529b2e13143553903d641c4624964d55995df61a65b69c7637a07e1822 f1
lemma Mw:F oa 3967 6:=a5 (a7 134217727 2080 2145 (a8 (B oT (B oU U))))
lemma Ec:F oa 3583 6:=G 0x4408419f1e22202612a32e431f3613a23e04234644d651665c69c Mw
lemma oV:F 108160 4093 4:=G 0xa0480870c910b14c18920a31039049651661c69c7a2822 d8
lemma Ed:F 503441280 4093 6:=a5 (a7 lm 32 33 (a8 (B oV U)))
lemma oW:F 15267267470 3839 6:=G 0xd0470990df10d15318f1c921b2612992d531036139c3e241f45649f4d951d5635a25e262165b6e07207617a3864 Ed
lemma K1:F 11811205824 4095 5:=G 0x704808a0c910b14c19f1e02222612a32e439049f4e05225615a35e461f6606a16e2723764822 i5
lemma oX:F 16106189760 4031 7:=G fy v7
lemma oY:F ph 4095 3:=G iu Gy
lemma o7:F 352407573 4094 5:=a5 (a7 kg 32 33 (a8 (B (N oY) U)))
lemma oZ:F 30064885788 4094 5:=G 0x30430841891c920a30f34f3904954d551662165f6a26e07237647a27e1 o7
lemma Mx:F 12884951808 4093 4:=G 0x704908a0c810b14c18d1cf21024e2912d231f3613a23e042346449f4e15225605a35e461f6626a06e1723764 f1
lemma W4:F og 4093 4:=G 0xa0490880cb10714c18b24b3223613a03e341f4644a34e052155f5a25e461f6616a06e27237647a2863 d8
lemma pA:F 12884902668 3839 4:=G 0x2104908f0d510f15b19f1df20d2532a12d93223533903d641545c4a04df52055f5a25da6236616a06e271f75f7a47e3822 d8
lemma pB:F oa 3839 6:=G 0x431c931f3613a03e24234644d565b Mw
lemma Ee:F 184594443 4095 5:=G ku i5
lemma My:F 15032386446 4095 4:=G gl n1
lemma W5:F 7516221888 4095 5:=G ig i5
lemma Ef:F 10737459210 4094 4:=G 0x8419f1e02222612a32e439049f4e05215625a35e461f6606a26e1723764 f1
lemma W6:F 100687878 4094 4:=G jy f1
lemma P2:F 172074 4094 4:=G 0x408410618a20a28c31039041249651659861c69c71e7a28228a4 d8
lemma Eg:F 155686 4094 4:=G 0x310618928c30f41249559861b71e7a18a4 d8
lemma F8:F 47982837804 4094 5:=G 0x30430841061891c920a28c31b35939c3da41e45d49c4db51a55959d5de62165f6a26e0724763 o7
lemma W7:F 47244820524 4094 5:=G 0x30430841061891c920a28c30f34f3904124954d551659862165f6a26e07247637a27e1 o7
lemma Mz:F 50164064302 4094 8:=a5 (a7 en er 37086968035 (a8 (B Ef (B W6 (B P2 (B Eg (B F8 (B W7 U))))))))
lemma pC:F 12884902668 3583 4:=G 0xa0620900d611615c1df20d2532932d93613d541545b49f4e05215605a25da61f6636a16e27207607e4863 d8
lemma g7:F 1311045 4093 4:=a5 <| d4 255
lemma pD:F 172074 3583 4:=G 0x604c0920d811e1641981ca21025629c2e23243583a43d341945f4a24d651859a5e061f6626a46e07247617a18a4 g7
lemma Na:F 174720 3583 4:=G 0xc0460920d811e16418a1d821025629c2e23163623963d341945f4984e452256459a5e062065f6a46e27247617a27e18a4 g7
lemma P3:F 323825683 4095 6:=a5 (a7 gf 2080 2080 (a8 (B L8 (B Hd U))))
lemma pE:F 49392312366 4095 6:=G ji P3
lemma Eh:F 251720640 4093 6:=a5 (a7 lm 32 32 (a8 (B (N R4) U)))
lemma pF:F 234939278 3583 6:=G lg Eh
lemma pG:F iz 3583 9:=a5 (a7 ep ft 2373582997667 (a8 (B (N L5) (B Ec (B pC (B pD (B Na (B (N pE) (B pF U)))))))))
lemma pH:F nt 3839 6:=G 0x1106308b0c511715d18e1e02202632942da30f3613a03d441545b4a04df5215615a05d961f6626a36e07217607a37e4822 j1
lemma pI:F 23622410262 3839 6:=G 0x1106308b0d715d18d1df20d2532912d930f3613d545b4954e25dc62166069f6e27237607e4 j5
lemma Ei:F 47982840576 4063 6:=G jc j1
lemma Nb:F 56707203072 4063 6:=G iq j1
lemma Nc:F 14176801600 4091 6:=a5 (a7 fi 2080 2209 (a8 (B (N Z6) (B (N Z8) U))))
lemma Ej:F 119304199 4094 7:=G mj v7
lemma pJ:F 357826581 4095 4:=G 0x1505b0890cf1091611971dd20b2512e33133593973d341545f4944da51d55959b5e065c69d7627a07e2823 Z4
lemma l4:F pc 4094 7:=a5 (a7 fi 2080 2209 (a8 (B o7 (B (N pJ) U))))
lemma W8:F mh 4087 4:=G 0x160530940d71151581971d62132552942d832235f3a03e34214644954d751655762366269f6e17207647a17e3822863 d8
lemma pK:F 9666036288 4087 4:=G 0xa0480870c910b14c1961d42132552972d83133543953d64174584a24e051f5615a35e46216606a26df723764 g7
lemma Ek:F 5453905920 4087 4:=G 0x2106009f0e21231641951d42132562972d831f3603a13e242346449b4da51955c59d5de61b7a1 g7
lemma pL:F 5370020160 4087 4:=G 0x2106009f0e21231641951d42132562972d831f3603a13e242346462166069f6e2723764 g7
lemma pM:F 153354816 4087 4:=G 0xa0480870c910b14c1961d42132552972d83133543953d641745849c4da51955b59d5de61b69c7a2822 g7
lemma El:F 3408704 4087 4:=G 0x150530940d71161581941d52132562972d83133543953d74164584954d561b65b6dd7a17e1863 d8
lemma W9:F 14180155392 4087 6:=G 0x1f0620a00e312116419f1e32222612a02e43133563943d741545849f4e15235605a25e465c69c6dd7e2822863 j5
lemma Em:F 221512512 4087 6:=G gm j5
lemma P4:F mg 4087 8:=a5 (a7 fi fj 0x8618e38e38e3 (a8 (B W8 (B pK (B Ek (B pL (B pM (B El (B W9 (B Em U))))))))))
lemma En:F ki 4063 8:=G jt P4
lemma Nd:F 58240 3583 4:=G 0x405008a0d611c16218a1cf25529b2e13103d441a4604965995df61c7637a2 f1
lemma Nf:F 3728256 4091 6:=G nd j1
lemma Ng:F 2929344 4091 6:=G kn j1
lemma pN:J kq dn 8 []:=e5 [] (show F kq 3579 8 from a5 (a7 fi mv 137315 (a8 (B (N Nd) (B (N Nf) (B (N Ng) U))))))
lemma r3:F 119304192 3951 7:=a5 <| d4 ow
lemma Nh:F ot 3835 7:=G 0x204319a1db21925c29d2de3143553933d641745849b4d951a55c59d5de61a65b7a07e1 r3
lemma pO:J kq dv 8 [ev]:=c6 fi 32 32 (B Nh U)
lemma pP:F ot 4027 7:=G 0x219a1d921b25c29d2de31935a39b3dc41d45e49461a7a0 r3
lemma pQ:J kq di 8 [em,ev]:=c6 fi 32 32 (B pP U)
lemma Ni:F 1597824 4091 4:=G 0xd04f08e0d01111521c93133553943d64174584d565b7e1 f1
lemma Eo:F 798912 4091 4:=G 0xf04d08e0d01111521951d32142562972d83143553933d64174584954d561b65b7a17e1 f1
lemma pR:J kq db 8 [ex,em,ev]:=c6 fi iy 9320545 (B Nf (B Ng (B Ni (B Eo U))))
lemma pS:J kq db 8 [em,ev]:=b7 ex pQ (b8 pR)
lemma pT:J kq db 8 [ev]:=b7 em pO (b8 pS)
lemma pU:J kq db 8 []:=b7 ev pN (b8 pT)
lemma r4:F kq 4091 8:=h7 pU
lemma K2:F nf 4079 8:=G 0x20c518e1cd20f2512902d231a35939b3dd41c45e49455761a6dd7a0863 r4
lemma pV:F 391999511 4079 9:=a5 (a7 ez 32 32 (a8 (B K2 U)))
lemma pW:F 28998219456 4063 9:=G jn pV
lemma pX:J fm dd 10 []:=e5 [] (show F fm 4063 10 from a5 (a7 ej 2080 2081 (a8 (B En (B pW U)))))
lemma F9:F oe 3581 7:=a5 (a7 ow 2080 2210 (a8 (B (N W4) (B (N K0) U))))
lemma Nj:F od 3581 8:=a5 (a7 gf 32 32 (a8 (B F9 U)))
lemma pY:J gh dm 9 []:=e5 [] (show F gh 3581 9 from a5 (a7 en 32 32 (a8 (B Nj U))))
lemma pZ:F oc 3965 7:=G 0x41961d42152532972d83104a24e052155f5a35e46226606a16df723764 r3
lemma qA:J gh ec 9 [ev]:=c6 en 32 33 (B pZ U)
lemma qB:F 16110060480 4029 8:=G 0x230450970cb11115d19f1e321325f28d2d93203513943e345a4a24e051655f5a35dc62465d69c6e47a17e3 Nj
lemma qC:J gh dh 9 [et,ev]:=c6 en 32 32 (B qB U)
lemma Nk:F oc 3837 7:=G 0x40431961d52142532972d83223613a03df42346449f4e05215625a35e461f6606a16e27237647a27e1 r3
lemma qD:J gh dk 9 [ex,et,ev]:=c6 en 32 33 (B Nk U)
lemma qE:F 11814089408 4093 7:=G 0x704808a0c910b14c19f1e02222612a32e439051661f6606a26e1723764 v7
lemma qF:J gh da 9 [ex,et,em,ev]:=c6 en ft 2305920223524 (B W4 (B Mx (B K0 (B (N W5) (B (N L6) (B Z9 (B qE U)))))))
lemma qG:J gh da 9 [ex,et,ev]:=b7 em qD (b8 qF)
lemma qH:J gh da 9 [et,ev]:=b7 ex qC (b8 qG)
lemma qI:J gh da 9 [ev]:=b7 et qA (b8 qH)
lemma qJ:J gh da 9 []:=b7 ev pY (b8 qI)
lemma P5:F gh 4093 9:=h7 qJ
lemma Nl:F gh 4087 9:=G ew P5
lemma qK:J fg dm 9 []:=e5 [] (show F fg 3581 9 from a5 (a7 en 32 33 (a8 (B F9 U))))
lemma Ep:F 323747840 3071 4:=G 0x505d0970cb11116319d1da21425a28e2e03113593933dd45f4974db55b5e165c7627a37e2 f1
lemma Nm:F 289669137 3071 4:=G 0x1705d08b0d11631941da21a24e29d2e03133593943d341745f4954db51a55b59d5e161b65c7627a17e2822 d8
lemma Nn:F ph 3071 4:=G 0x1105d08b0d716318e1da21a25429d2e03593993d345f4994db51a55a59d5e165c7627e2822 d8
lemma v5:F 12483 4091 4:=a5 <| d4 511
lemma Eq:F 289738752 4079 4:=G fz v5
lemma X0:F 323825683 3055 8:=a5 (a7 gf iy 9320675 (a8 (B (N Ep) (B (N Nm) (B (N Nn) (B (N Eq) U))))))
lemma No:F 31138633536 3837 8:=G fx X0
lemma qL:J fg dk 9 [ev]:=c6 en 32 32 (B No U)
lemma Er:F 22554084672 3069 7:=G gn F9
lemma qM:J fg dq 9 [em,ev]:=c6 en 32 33 (B Er U)
lemma qN:F 22554084672 4029 7:=G 0x50c518b24b3113d14a34e052155f5a25e461d6dd7a2863 F9
lemma qO:J fg dh 9 [em,ev,ek]:=c6 en 32 33 (B qN U)
lemma K3:F 5506368 4093 4:=G 0x70490880ca10b14c3133553943d641745865b7e1 d8
lemma qP:F mi 4093 4:=G 0x160530950d411715818a1ca3143563953d34174584a24df5215605a35e462265f6a16e07237647a07e2 g7
lemma K4:F 22548579648 4093 4:=G 0xb0490880ca10714c3233613a03e241f46449f4e05215625a35e46236616a06e271f764 d8
lemma qQ:F 26850203200 4093 7:=G jn l4
lemma qR:J fg da 9 [ex,em,ev,ek]:=c6 en ft 2307011004708 (B Mx (B K0 (B W4 (B K3 (B qP (B K4 (B qQ U)))))))
lemma qS:J fg da 9 [em,ev,ek]:=b7 ex qO (b8 qR)
lemma qT:J fg da 9 [em,ev]:=b7 ek qM (b8 qS)
lemma qU:J fg da 9 [ev]:=b7 em qL (b8 qT)
lemma qV:J fg da 9 []:=b7 ev qK (b8 qU)
lemma P6:F fg 4093 9:=h7 qV
lemma Np:F fg 4087 9:=G ew P6
lemma qW:J fm df 10 [el]:=c6 ej 2080 2080 (B Nl (B Np U))
lemma Nq:F ph 4091 4:=G 0x50850c51911ce20d24f2902d231039149d4da51955b59c5de61c69d7a3823863 g7
lemma X1:F 5857280 4091 4:=G 0xe04f08d0d011115218f1cd20e2502912d23143553933d64174584944d561a65b7a07e1 d8
lemma Es:F 90134 4091 4:=G 0xe04f08d0d01111521881c930f34f4944d561a65b7a07e1 d8
lemma Et:F 79040 4091 4:=G 0xe04d08f0d011115218d1ce20f2502912d230e49461a7a0 d8
lemma P7:F 95703 4091 7:=a5 (a7 fi mv 141472 (a8 (B j1 (B Es (B Et U)))))
lemma qX:F 6123543 4091 7:=G ew P7
lemma qY:F 798723 4091 4:=G 0xf04d08e0d01111521951d32142562972d830e34f4944d561b65b7a17e1 f1
lemma Nr:F 24966 4091 4:=G 0xd04f08e0d01111521c94d565b7e1 f1
lemma qZ:F 1863687 4091 6:=G ew j1
lemma A7:F 1864135 4091 8:=a5 (a7 fi er 36030003425 (a8 (B j1 (B Ni (B Eo (B qY (B Nr (B qZ U))))))))
lemma Eu:F 119304199 4091 8:=G mj A7
lemma rA:F 391999511 4091 9:=a5 (a7 ez fj 0x8219249238e2 (a8 (B j5 (B (N L8) (B (N L4) (B Nq (B X1 (B Es (B qX (B Eu U))))))))))
lemma Ns:F 32220243840 4091 9:=G 0x150540960d31171581961d42132552972d830f3906216606a26df7237647a2822 rA
lemma rB:J fm db 10 [ey,el]:=c6 ej 2080 2081 (B r4 (B Ns U))
lemma rC:J fm da 10 [ff,ey,el]:=c6 ej 2080 2080 (B P6 (B P5 U))
lemma P8:F 15036112896 4095 5:=G 0x150540960d31171581a11e022225f2a32e430f39049651662266069f6e1723764 i5
lemma P9:F 7518056448 4095 5:=G jr i5
lemma Ev:F 16110060480 4095 6:=G 0xb0450970e311115d1cb21325f28d2d93513943e045a4d75615db65d6e47e3 R3
lemma rD:F gh 4095 8:=a5 (a7 en fj 0x8628a28a28a1 (a8 (B R3 (B K1 (B W5 (B L6 (B R5 (B P8 (B P9 (B Ev U))))))))))
lemma rE:F 39738146816 4087 4:=G 0x180530940d61151571971d82132562942d532435f3a03e24214634954d751859862366469f6e27207617a17e38248a4 d8
lemma rF:F 35995779072 4087 4:=G 0x1e05a0990db11c15d1981d42132552962d731d35a39e3d941b45c4a44e051f5615a25e36226606a36e471f7617a48248648a4 g7
lemma Nt:F pa 4087 4:=G 0x160530940d51181571951d62132542972d831c35939a3db41e45d4944d551659861b65c7a27e28228a4 d8
lemma rG:F 630456320 4087 4:=G 0x150530940d61181571941d52132562972d831b35939a3dc41e45d59861a65b7a17e18a4 d8
lemma rH:F 44722028544 4087 6:=G 0x1905c09a0db11e15d1991db21c25a29d2de3133563943d54184574994da51b55c59e5dd61f6626a06e1724763 j5
lemma rI:F 47994372096 4087 5:=G ip o7
lemma K5:F lz 4087 8:=a5 (a7 fi fu 9717728102201569 (a8 (B W9 (B W8 (B Ek (B rE (B rF (B Nt (B rG (B rH (B rI U)))))))))))
lemma Nu:F ki 3071 8:=G 0x200940ce11a1481a21ce21625029c2d03243983d241e4a34da51755e59d5dc61f6606a36e471f7627a1864 K5
lemma Ew:F fb 3071 9:=a5 (a7 ez 32 32 (a8 (B Nu U)))
lemma rJ:J fb dc 9 []:=e5 [] Ew
lemma Nv:F nz 4031 4:=G 0x1f04d09f0d31071591a01ce20d25428e2da3233513a03d745d4a14e051f55f5a35db6226636a16df72075f7a4822 d8
lemma rK:F 5370020160 4031 4:=G 0x70530870cd11f1591881d421324e2a02da3133553943d442145b4954d65a25dc62066269f6e17237637a27e18a4 d8
lemma Nw:F 5506368 4031 4:=G 0xb0450970d111d1631cb21324d2992df31935d3943dd41a4604d755759b5e16dd7627e3863 g7
lemma Nx:F 1835456 4031 4:=G 0x530870cd11915f1931d421424e29a2e03133553943d441b4614d659c5e265c69c7637e2822 f1
lemma Ey:F 79040 4031 4:=G jx g7
lemma Ny:F 29120 4031 4:=G 0x4d0870d311915f1cf25529b2e13d441a46059c5e2763 f1
lemma Ez:F 18258068544 4031 4:=G 0x1f05309f0cd1071591a01d421324e2942da3233573a03d141445d4a14d551f5605a15db6226606a36df72175f7a47e3822 d8
lemma Fa:F 20406075392 4031 4:=G 0x5309f0c710d1591931d422025428e2da3573a33d745d49f4d55215605a35db61f6606a26e17237617e2824 f1
lemma Nz:F mf 4031 6:=G 0x110630850d710b15d18f1e120b2552db35f3913d34594e25175dc61f6606a36e27217607e4 j5
lemma Fb:F nx 4031 6:=G 0x110630970c510b15d18e1e02142632a02da35f3933d141f4594e15575a15db61f6626a16e07237607e4863 j1
set_option maxHeartbeats 0 in
lemma X2:F fb 4031 9:=a5 (a7 ez 0x820820820820820820 0x8a29249249249248e3 (a8 (B (N P9) (B (N y4) (B Nv (B rK (B Nw (B Nx (B Ey (B Ny (B Ez (B Fa (B Nz (B Fb U))))))))))))))
lemma X3:F fb 3839 9:=G ew X2
lemma rL:J fb dg 9 [ek]:=e5 [ek] X3
lemma X4:F 7518056896 3967 8:=G 0xa0500960e212215c1cd21325f29f2d93943e042045a5615a15db61f6606a16e3722762864 r4
lemma Oa:F fb 3967 9:=a5 (a7 ez 32 32 (a8 (B X4 U)))
lemma rM:J fb dt 9 [em,ek]:=e5 [em,ek] Oa
lemma rN:J fb cz 9 [et,em,ek]:=e5 [et,em,ek] X2
lemma Fc:F nx 4063 6:=G fl j1
lemma Ob:F nt 4063 6:=G jb j1
lemma rO:F 7518056896 4063 7:=G mn v7
lemma rP:F fb 4063 9:=a5 (a7 ez iy 8792224 (a8 (B En (B Fc (B Ob (B rO U))))))
lemma rQ:J fb dd 9 [ex,et,em,ek]:=e5 [ex,et,em,ek] rP
lemma Oc:F 23628177408 4091 6:=G 0x150540930d61171581931d42152562972d830f49562166069f6e2723764 j5
lemma rR:F mf 4091 6:=G 0x70480890ca10b14c61f6606a16e2723764 j5
lemma rS:F 7518056896 4091 8:=G mn A7
lemma rT:F fb 4091 9:=a5 (a7 ez jq 545925412 (a8 (B X1 (B Et (B Oc (B rR (B rS U)))))))
lemma rU:J fb db 9 [el,ex,et,em,ek]:=e5 [el,ex,et,em,ek] rT
lemma rV:J fb dq 9 []:=e5 [] (N Ew)
lemma rW:J fb dk 9 [ek]:=e5 [ek] (N X3)
lemma rX:J fb ec 9 [em,ek]:=e5 [em,ek] (N Oa)
lemma rY:J fb dh 9 [et,em,ek]:=e5 [et,em,ek] (N X2)
lemma K6:F 79040 4093 4:=G jo d8
lemma Od:F 1331520 4093 4:=G 0x80490870ca10b14c18e1cf20d2502912d23143553933d64174584944d561a65b7a07e1 f1
lemma Oe:F 5370020160 4093 4:=G kk g7
lemma X5:F md 4095 7:=G 0x1004408a0d612215c1921dc20c2582a42de30f35839e3d542145b49e4d551b55e59f5d965e69c7207a17e2824864 G4
lemma rZ:J fb da 9 [ex,et,em,ek]:=c6 ez ft 2307011000612 (B K4 (B K3 (B (N W5) (B K6 (B Od (B Oe (B (N X5) U)))))))
lemma sA:J fb da 9 [et,em,ek]:=b7 ex rY (b8 rZ)
lemma sB:J fb da 9 [em,ek]:=b7 et rX (b8 sA)
lemma sC:J fb da 9 [ek]:=b7 em rW (b8 sB)
lemma sD:J fb da 9 []:=b7 ek rV (b8 sC)
lemma sE:F fb 4093 9:=h7 sD
lemma sF:J fb da 9 [ff,el,ex,et,em,ek]:=e5 [ff,el,ex,et,em,ek] sE
lemma Of:F 7518028224 4095 4:=G kk n1
lemma sG:F 20406076608 4095 4:=G 0x704808b0c910a14c19f1e02232612a22e431f3603a13e242346451755761f6606a36e1722764822863 n1
lemma sH:F 23628088704 4095 4:=G 0x150540970d31161581a11e022325f2a22e43173543963d54134584a34e052256159f5e46216606a36df7227647a3822 n1
lemma X6:F nx 4095 5:=G fl i5
lemma Fd:F nt 4095 5:=G jb i5
lemma Og:F 24702185472 4095 7:=G 0x100440960ca12215c1921dc21824c2a42de3503933d241f4594d65585a15db65e7207e2864 G4
lemma sI:F 24702092736 4095 6:=G 0xa0440960e211015c1ca21325f28d2d931f3623943e042245a4d65615a15db65c6e4724863 R3
set_option maxHeartbeats 0 in
lemma sJ:J fb e7 9 [4032,ff,el,ex,et,em,ek]:=c6 ez 0x820820820820820820 0x8a18e39249238e38e1 (B X5 (B y4 (B Sb (B R1 (B P9 (B Of (B sG (B sH (B X6 (B Fd (B Og (B sI U))))))))))))
lemma sK:J fb e7 9 [ff,el,ex,et,em,ek]:=b7 4032 sF (b8 sJ)
lemma sL:J fb e7 9 [el,ex,et,em,ek]:=b7 ff rU (b8 sK)
lemma sM:J fb e7 9 [ex,et,em,ek]:=b7 el rQ (b8 sL)
lemma sN:J fb e7 9 [et,em,ek]:=b7 ex rN (b8 sM)
lemma sO:J fb e7 9 [em,ek]:=b7 et rM (b8 sN)
lemma sP:J fb e7 9 [ek]:=b7 em rL (b8 sO)
lemma sQ:J fb e7 9 []:=b7 ek rJ (b8 sP)
lemma Fe:F fb 4095 9:=K9 (h7 sQ)
set_option maxHeartbeats 0 in
lemma sR:J fm e7 10 [4032,ff,ey,el]:=c6 ej my 0x821924924924864 (B R5 (B Rr (B Gx (B Rq (B G6 (B K1 (B L6 (B P8 (B rD (B Fe U))))))))))
lemma sS:J fm e7 10 [ff,ey,el]:=b7 4032 rC (b8 sR)
lemma sT:J fm e7 10 [ey,el]:=b7 ff rB (b8 sS)
lemma sU:J fm e7 10 [el]:=b7 ey qW (b8 sT)
lemma sV:J fm e7 10 []:=b7 el pX (b8 sU)
lemma sW:F fm 4095 10:=K9 (h7 sV)
lemma sX:F 50478382016 4095 10:=G ie sW
lemma G0:F ma 4095 9:=G gi Fe
lemma sY:F 6442475526 4091 4:=G 0x31a11e021f2622a32e430f49f4e05215625a35e462166069f6e2723764 v5
lemma sZ:F 18253680657 4091 4:=G 0x50850c51911ce20d24f2902d23103914a34e051f5615a25e46226606a36df7217647a1822863 g7
lemma tA:F 21474918420 4091 4:=G 0x50450c51911cd20f24e2902d23103514a34df5215605a25e46226636a16df7207647a07e2863 g7
lemma Ff:F ny 4091 6:=G 0x61f6606a16e2723764 j5
lemma tB:F 7516221888 4091 6:=G ig j1
lemma Oh:F 23622410262 4091 6:=G 0x318930f49562166069f6e2723764 j5
lemma Oi:F 24696157655 4091 9:=a5 (a7 en fj 0x8a28a4924861 (a8 (B (N X5) (B P7 (B sY (B sZ (B tA (B Ff (B tB (B Oh U))))))))))
lemma Oj:F ib 4063 9:=G 0xc04908b0c810714a19e1db21d25a2992dc3243613a33e041f46249a4d951e55d59c5db61b65e69c71e7a27e38228a4 Oi
lemma Ok:F 117469191 4091 6:=G jy j1
lemma Ol:F 23622321536 3071 4:=G 0x506308b0d111715d1a31e022024e2942da3143613a03e041545b4974df52355f5d96236626a16e071f7607e4822 f1
lemma X7:F me 3071 6:=G fx j5
lemma D4:F 221512512 3581 6:=a5 (a7 kg 32 33 (a8 (B (N K0) U)))
lemma tC:F mf 3069 6:=G kw D4
lemma Q0:F md 3069 8:=a5 (a7 gf jq 562444515 (a8 (B (N K4) (B (N K6) (B (N Ol) (B (N X7) (B tC U)))))))
lemma tD:F ly 2031 8:=G 0x450c51061991dd21b25a29e2dc3513d14124994de51b55d59c5da65c6de71e7e38638a4 Q0
lemma tE:F pb 3967 4:=G 0x1204609e0cc11816418e1e421a2642942e030f35e39b3da41546149b4e151955e59b5df61a66069c6e471e7627a08228a4 g7
lemma tF:F ov 3967 6:=G 0x1f04d0990df1071531a11cf21b25929b2d532039a3e041a4544a24e051c55f5995df62369d6e17637a4823 j1
lemma K7:F 42530402304 3951 8:=a5 (a7 gf 2080 2147 (a8 (B (N tE) (B (N tF) U))))
lemma Om:F ly 3055 8:=G 0x450c51cb24b3513d14d755765d6dd7e3863 K7
lemma tG:F ly 4015 8:=G 0x60430850c510619e1db21d25a2992dc3243613a33e041f46249c4dd51955b59e5da61a69e6dd7a27e38228a4 Q0
lemma On:F oz 4079 4:=G 0x1905d09a0db11e15c1991de21d25a29c2db3513913d14124994dc51e55d59b5da65b69c6de71e7e38238638a4 d8
lemma tH:F pb 4079 4:=G 0x1905a09b0dc11e15d1991da21b25c29d2de4124994da51b55c59e5dd8a4 d8
lemma Oo:F 40349204480 4079 4:=G 0x1e05b09a0dc11915d19d1da21b25c29e2d93243613a03e241f4634994db51a55c59d5de6236606a16e272475f d8
lemma Op:F 318844928 4095 3:=G 0xe05a09a0c81141601911dd21424b2972e33593993d141345f4994db51a55b59a5e165c69d7627e2822863 r6
lemma tI:F 3221237763 4095 3:=G 0x19f1e02212622a32e449f4e05215625a35e461f6606a16e2723764 r6
lemma Fg:F 22548665685 4095 6:=G gk G5
lemma Fh:F 24696157655 4095 8:=a5 (a7 en ft 2306959616162 (a8 (B Z7 (B v8 (B i5 (B X5 (B R2 (B tI (B Fg U)))))))))
lemma Oq:F 143395 4094 4:=G ie d8
lemma tJ:F 53435633713 4095 6:=G 0x850c61991da21d25e29b2dc31935a39b3dc41d45e4994da51d55e59b5dc61f6606a36e4721762823864 G5
lemma tK:F 54761041971 4094 6:=a5 (a7 fi 2080 2145 (a8 (B Oq (B d8 U))))
lemma tL:F nj 4094 8:=a5 (a7 en iy 8788195 (a8 (B d8 (B Oq (B (N tJ) (B tK U))))))
lemma tM:F 21810462720 4091 4:=G 0xd04f0910ce1101521991db21d25a29c2de31f3613a33e042246449f4e25205635a15e465d69c f1
lemma Q1:F lf 4091 6:=G gu j1
lemma tN:F ov 4091 6:=G km j1
lemma Fi:F 18538893312 4091 4:=G 0x1905d09a0db11c15e19f1e32202612a22e43513913d14994dc51d55a59b5de61f6626a36e07217647e3823863 v5
lemma Os:F 53435633664 4091 6:=G 0x1905d09a0db11e15c1991de21d25a29c2db3513913d14124994dc51e55d59b5da61f6636a06e1724762 j5
lemma Ot:F 38168309760 4091 6:=G 0x1905a09b0dc11e15d1991da21b25c29d2de4124994da51b55c59e5dd61f6606a16e27247638a4 j5
lemma tO:F 37581107235 4091 6:=G 0x10628c41259861f6606a16e2724763 j5
lemma Ou:F oz 4091 4:=G 0x1104d08e0cf1121501921d120d24e2902cf31d35939a3db41e45c49b4dc51e55d59a5d961a65b69c6de71e7a37e38238638a4 d8
lemma Ov:F pb 4091 4:=G 0xe04d08f0d011215118d1ce20f2502912d231a35939b3dc41e45d4994da51b55c59d5de61a71e7a08a4 d8
lemma tP:F 143395 4091 4:=G 0xe04d08f0d011215118828c49459861a71e7a08a4 d8
lemma Q2:F 855846963 4091 7:=a5 (a7 lm iy 9054368 (a8 (B j5 (B Ou (B Ov (B tP U))))))
lemma tQ:F nj 4091 9:=a5 (a7 en er 36012960034 (a8 (B Ff (B Fi (B Os (B Ot (B tO (B Q2 U))))))))
lemma tR:F 39728449856 2047 4:=G 0x704709f0cd11315918c1d92242522982de31935e3a03de41445a4a44df5215605a15db61a6a26de7207a27e4823 g7
lemma Fj:F lf 3067 7:=a5 (a7 kg 2080 2210 (a8 (B (N tM) (B (N Fi) U))))
lemma tS:F 22900987200 3067 8:=a5 (a7 gf 32 32 (a8 (B Fj U)))
lemma tT:F 20406153235 3999 8:=G 0xb0490880ca10714c3233613a03e241f46449d4db51a55c5995de tS
lemma tU:J ia dj 9 []:=e5 [] (show F ia 3999 9 from a5 (a7 en 32 32 (a8 (B tT U))))
lemma tV:F 24702185472 4023 8:=G 0x504508510618b1cb20b28c32335f3a03e242446149d4d951a55c59e5db61e65d69e71e7a47e38248a4 K7
lemma tW:J ia eb 9 [el]:=c6 en 32 32 (B tV U)
lemma tX:F ia 4091 9:=G ew Oi
lemma tY:J ia di 9 [ey,el]:=e5 [ey,el] (N tX)
lemma Ow:F 798723 4094 4:=G ew f1
lemma Ox:F 289669137 4031 4:=G 0x190530870cd11915f19a1d421424e2932e031d3573933d141946349b4d555b59a5e161c65b7627a27e1863 d8
lemma Oy:F pg 4031 6:=G 0x1105d08b0d716318f1db2552e13593d345f4dc5e2760 j5
lemma X8:F 323825683 4030 8:=a5 (a7 gf iy 8796387 (a8 (B (N d8) (B (N Ow) (B (N Ox) (B (N Oy) U))))))
lemma tZ:F 20406153235 4030 8:=G 0x61f6606a16e2723764 X8
lemma uA:J ia dr 9 [ff,ey,el]:=c6 en 32 32 (B tZ U)
lemma uB:F 77843 4031 4:=G 0x504b0910d711d16319d1dd20d2532992df3113513d541b4614994dd51b55d59a5e061a6dd7627a37e3863 g7
lemma Fk:F 18253680657 4031 4:=G 0x1f04d0870d311f1591a01ce20e25428d2da3233513a33d741f45d4a14e351f55f5a05db6226606a36df72175f7a47e1863 d8
lemma uC:F ny 4031 6:=G kd j5
lemma uD:J ia cz 9 [63,ff,ey,el]:=c6 en er 37120780516 (B Fa (B (N P9) (B Fb (B uB (B Fk (B uC U))))))
lemma uE:J ia cz 9 [ff,ey,el]:=b7 63 uA (b8 uD)
lemma uF:J ia cz 9 [ey,el]:=b7 ff tY (b8 uE)
lemma uG:J ia cz 9 [el]:=b7 ey tW (b8 uF)
lemma uH:J ia cz 9 []:=b7 el tU (b8 uG)
lemma Q3:F ia 4031 9:=h7 uH
lemma uI:F ib 3071 9:=G 0xb04908c0c810714a1cc20a3233613a43e041f46249d4db51e55a5995dc65e69c7e4822 Q3
lemma uJ:F mf 4095 5:=G kw s0
lemma uK:F 352408896 4095 4:=G 0x704908b0c810a14c1991db21d25a29c2de31935c39a3dd41b45e4994da51b55c59d5de65b69d6dd7e1823863 n1
lemma uL:F 38168309760 4095 5:=G 0x430c61061991db21a25e29c2dd31935a39b3dd41e45c4994db51a55c59d5de61f6616a06e47227637e18638a4 s0
lemma uM:F 56706993408 4095 5:=G 0xc04908b0c710814a19e1db21d25929a2dc3243613a33df4204624994da51b55c59d5de6226636a06e472175f i5
lemma Oz:F 22548579648 3071 4:=G 0x704709f0cd11315918b1d32232512972dd3133573a03d741445a4a34df5215605a15db61f6636a26e17207617a0824863 g7
lemma Q4:F nz 3071 4:=G 0x110630850d710b15d18e1e02232542a02da35f3913d341f45949f4e15205605a35db61f6626a36e07217607e4863 d8
lemma Q5:F me 3039 7:=a5 (a7 kg 2080 2210 (a8 (B (N Oz) (B (N Q4) U))))
lemma uN:F 22554169344 3039 7:=G ew Q5
lemma Pa:F ld 3039 8:=a5 (a7 gf 32 32 (a8 (B uN U)))
lemma uO:J fk (I 3039) 9 []:=e5 [] (show F fk 3039 9 from a5 (a7 en 32 32 (a8 (B Pa U))))
lemma Pb:F fk 4079 9:=a5 (a7 en 32 32 (a8 (B K2 U)))
lemma Pc:F fk 3967 9:=G gq Pb
lemma uQ:J fk (I 3935) 9 [ek]:=e5 [ek] (N Pc)
lemma uR:F ld 3807 8:=G 0x1405a08e0da1201481951db20f24e2a12cf3133593933d441f4554964dc51c55a5a25d965e69c7247a27e4822864 Q0
lemma uS:J fk ef 9 [et,ek]:=c6 en 32 32 (B uR U)
lemma Fl:F 22554083328 4063 4:=G 0x1f0630a00e212116419f1e12232622a02e43133573943d641545849f4e05215625a35e461f6616a36e2720764 d8
lemma uT:F 21810462720 4063 4:=G gu f1
lemma Pd:F 22554169344 4063 6:=G 0x170530940d61151581951d72132562942d832335f3a03e24214644944d551762166369f6e27207647a07e1823 j5
lemma uU:F 7635496960 4063 7:=G kl v7
lemma uV:J fk dd 9 [et,em,ek]:=c6 en ft 2304863516898 (B Fc (B (N G3) (B (N P9) (B Fl (B uT (B Pd (B uU U)))))))
lemma uW:J fk dd 9 [et,ek]:=b7 em uS (b8 uV)
lemma uX:J fk dd 9 [ek]:=b7 et uQ (b8 uW)
lemma uY:J fk dd 9 []:=b7 ek uO (b8 uX)
lemma Pe:F fk 4063 9:=h7 uY
lemma Fm:F fk 3071 9:=G gq Pe
lemma uZ:J ib dj 9 []:=e5 [] (N Oj)
lemma vA:J ib (I 4015) 9 [el]:=c6 en 32 32 (B tG U)
lemma vB:F 53435633664 4027 7:=G 0x60850c510619e1da21d25b2992dc3243603a33e141f46249c4da51955d59e5db61b69e6de71e7a28228638a4 Q5
lemma vC:J ib di 9 [eu,el]:=c6 en 32 33 (B vB U)
lemma vD:F me 4029 6:=G gk D4
lemma vE:F 39728601408 4029 6:=G 0x60c610618c24c28c3183543953d34164574a44e052155f5a25e36226606a16e372475f D4
lemma Fn:F 53435636800 4031 7:=G 0x120640860d811e14c18e1e022425429a2e035f3923d341945f49f4e152056059b5e466369e6de7637e2824 Q2
lemma Pf:F 57797512512 4031 7:=G 0x1f05f0990cd1071531a01df21a24e29f2d432336039d3d141f4574a44e451e5575a46216616dd7217a27e3 l4
lemma vF:J ib dh 9 [ff,eu,el]:=c6 en iy 8788130 (B vD (B vE (B (N Fn) (B (N Pf) U))))
lemma Fo:F 285283392 4031 4:=G 0x1904d0990d310715f19a1ce20d25428e2e031d35139a3d746349b4da51955959d5e161c65d7627a27e3822 d8
lemma vG:F 35987263488 4031 4:=G 0x1f04d09f0c71191531a01ce20d24e29a2d43243523933d441e4584a14e151f56459b5df6226616a06df71f7647a37e4822 d8
lemma vH:J ib cz 9 [4032,ff,eu,el]:=c6 en ft 2513151858787 (B (N G3) (B (N Z2) (B Pf (B Fn (B (N R1) (B Fo (B vG U)))))))
lemma vI:J ib cz 9 [ff,eu,el]:=b7 4032 vF (b8 vH)
lemma vJ:J ib cz 9 [eu,el]:=b7 ff vC (b8 vI)
lemma vK:J ib cz 9 [el]:=b7 eu vA (b8 vJ)
lemma vL:J ib cz 9 []:=b7 el uZ (b8 vK)
lemma Fp:F ib 4031 9:=h7 vL
lemma Pg:F ia 3071 9:=G 0xb04a0880cc1071491cc20a3233623a03e441f46149d4dc51a55e5995db65e69c7e4822 Fp
lemma vM:J fo dc 10 []:=e5 [] (show F fo 3071 10 from a5 (a7 ej 2080 2080 (a8 (B Fm (B Pg U)))))
lemma vN:F 21474918420 3839 4:=G 0x2104f0890d510915b19f1cd21f2532a12d93233513a13d741f45d4a04df52355f5a15da6226616a06df72375f7a47e3822 d8
lemma Fq:F 85196805 3839 4:=G 0x1505b0890cf1091611941da21a24e29b2e03133593943d341545f4964dc51959c5e261c65d7637a27e3823 d8
lemma Fr:F 90134 3839 4:=G 0x504b0910d711d1631911c920f25529b2e131d35139d3d341945f49b4dd51955d59a5e061a6dd7627a37e1823863 g7
lemma vO:F 41610 4095 3:=G 0x408418a20a31039049651661c69c7a2822 r6
lemma vQ:F 187432971 4095 4:=G 0x841991da21c25b29d2de31935a39b3dc41d45e51669c822 n1
lemma Ph:F 187478731 4095 7:=a5 (a7 jk jq 579745889 (a8 (B Ee (B R5 (B r6 (B vO (B vQ U)))))))
lemma vR:F 7635496967 4095 7:=G gj Ph
lemma Pi:F pc 4095 6:=G 0x1705d0910cb1631951db20f24f2912e13133593933d541745f4944da51955b59d5e061b65c7627a07e2822 R2
lemma Fs:F 22554169365 4095 6:=G je G5
lemma Ft:F 22906404885 4095 6:=G kj G5
lemma Pj:F 22906490901 4095 8:=a5 (a7 ni jq 562436129 (a8 (B Ha (B G4 (B Pi (B Fs (B Ft U)))))))
lemma vS:F ld 3831 8:=G 0x2004e09a0ce1141481a11cf21b25a2952db32335139d3d44174554a251c5575da62465c69e6dd7e3824863 Q0
lemma vT:J fk ee 9 []:=e5 [] (show F fk 3831 9 from a5 (a7 en 32 32 (a8 (B vS U))))
lemma vU:J fk eg 9 [em]:=e5 [em] (N Fm)
lemma vV:F 18543280128 4087 4:=G 0x1905d09a0db11c15e19f1e32202612a22e43133573943d54164584994dc51d55a59b5de61f6626a36e07217647e2823 v5
lemma Pk:F 102260736 4087 4:=G 0x130540950d61171581991da21b25c29d2de f1
lemma Pl:F 85217280 4087 4:=G 0x140530950d611715818e1cd20f2502912d231a35939b3dc41d45e61a7a0 f1
lemma vW:F 5857280 4087 4:=G 0x150540930d61171581931d42152562972d830f49561b7a1 d8
lemma vX:F 25087967232 4087 7:=G 0x4508519f1e32202622a12e43133573943d641545849f4e15235625a05e465d69d7e3823 L7
lemma vY:J fk df 9 [em,ek]:=c6 en kb 0x219249248e38e4861 (B (N Og) (B (N G4) (B Ek (B (N y4) (B (N L4) (B (N L8) (B vV (B Pk (B Pl (B vW (B vX U)))))))))))
lemma vZ:J fk df 9 [em]:=b7 ek vU (b8 vY)
lemma wA:J fk df 9 []:=b7 em vT (b8 vZ)
lemma Pm:F fk 4087 9:=h7 wA
lemma wB:F fk 3839 9:=G gq Pm
lemma wC:J fo dg 10 [ek]:=c6 ej fj 0x8218a59658e4 (B (N D7) (B pI (B vN (B Fq (B Fr (B (N vR) (B (N Pj) (B wB U))))))))
lemma Pn:F 119304199 3967 8:=G 0x1c05009610a1621991cd21325c2992df31a39441a46049b59b5e161d7637a3 r4
lemma wD:J fo dt 10 [em,ek]:=c6 ej 2080 2144 (B Pc (B Pn U))
lemma Fu:F nf 4031 8:=G fh A7
lemma wE:J fo cz 10 [et,em,ek]:=c6 ej 2080 2144 (B Q3 (B Fu U))
lemma wF:J fo dd 10 [ex,et,em,ek]:=c6 ej 32 32 (B Pe U)
lemma wG:J fo de 10 [el,ex,et,em,ek]:=c6 ej 32 32 (B Pb U)
lemma wH:J fo df 10 [eu,el,ex,et,em,ek]:=c6 ej 32 32 (B Pm U)
lemma G1:F 90134 4094 4:=G 0x318930f49561b7a1 d8
lemma Fv:F nv 4094 7:=G gx l4
lemma Fw:F ia 4095 8:=G ew Fh
lemma wI:J fo cx 10 [ey,eu,el,ex,et,em,ek]:=c6 ej fu 9440788611225762 (B l4 (B Ej (B d8 (B (N D7) (B (N Ft) (B (N Fs) (B G1 (B Fv (B (N Fw) U)))))))))
lemma wJ:J fo db 10 [63,ey,eu,el,ex,et,em,ek]:=c6 ej 32 33 (B Eu U)
lemma Po:F 20406075411 4095 4:=G 0x850c519f1e02232612a22e431f3603a23e342146451755761f6606a16e2723764823863 n1
lemma Pp:F 1863687 4095 5:=G ew i5
lemma wK:F 119275527 4095 4:=G 0x1991da21b25c29d2de31935a39b3dc41d45e n1
lemma wL:F 23997186048 4095 3:=G 0x30430c51951d32142572962d831b35939a3dd41c45e4944d562165f6a06e3722764863 Z8
set_option maxHeartbeats 0 in
lemma wM:J fo e7 10 [63,ff,ey,eu,el,ex,et,em,ek]:=c6 ej 0x20820820820820820820820 0x269649618e38e4924921862 (B G4 (B Pj (B Rv (B Z7 (B y4 (B X6 (B Hd (B Ft (B Ha (B Pi (B Fw (B Po (B Pp (B wK (B wL U)))))))))))))))
lemma wN:J fo e7 10 [63,ey,eu,el,ex,et,em,ek]:=b7 ff wJ (b8 wM)
lemma wO:J fo e7 10 [ey,eu,el,ex,et,em,ek]:=b7 63 wI (b8 wN)
lemma wP:J fo e7 10 [eu,el,ex,et,em,ek]:=b7 ey wH (b8 wO)
lemma wQ:J fo e7 10 [el,ex,et,em,ek]:=b7 eu wG (b8 wP)
lemma wR:J fo e7 10 [ex,et,em,ek]:=b7 el wF (b8 wQ)
lemma wS:J fo e7 10 [et,em,ek]:=b7 ex wE (b8 wR)
lemma wT:J fo e7 10 [em,ek]:=b7 et wD (b8 wS)
lemma wU:J fo e7 10 [ek]:=b7 em wC (b8 wT)
lemma wV:J fo e7 10 []:=b7 ek vM (b8 wU)
lemma wW:F fo 4095 10:=K9 (h7 wV)
lemma wX:F 18258137088 4063 4:=G fl v5
lemma X9:F mb 4063 8:=G 0x60860c61061981d42132552962d73173543983d34154564a44e051f5615a25e36216606a26e372475f P4
lemma wY:F ga 4063 9:=a5 (a7 en er 34973034660 (a8 (B Fl (B Nb (B Pd (B (N s1) (B wX (B X9 U))))))))
lemma Pq:F mh 4063 4:=G 0x1f0620a00e312116419f1e32222612a02e43133563943d741545849f4e15235605a25e461f6626a06e37217647e3822 d8
lemma wZ:F 9666072576 4063 4:=G 0x2006209f0e112316418e1d020d24f2912d23143563933d54174584a24e152055f5a35e462066269f6e17237647a27e1 f1
lemma Pr:F 44034330624 4063 6:=G io j1
lemma xA:F 49073541120 4063 7:=G 0x604308410619e1db21c25a2992dd3243613a23e041f46349d4dc51a55b59e5d96236626a06e172475f7a37e28228a4 L7
lemma Ps:F 49085337600 4063 9:=a5 (a7 ez er 36013492448 (a8 (B X9 (B (N Z3) (B Pq (B wZ (B Pr (B xA U))))))))
lemma Pt:F pa 4079 4:=G 0x1905c09a0db11e15d1991db21c25a29d2de3133563943d54184574994da51b55c59e5dd65b69c71e7e28228a4 d8
lemma Y0:F 49073541120 4095 6:=G jv D8
lemma xB:J ga (I 2031) 9 []:=e5 [] (show F ga 2031 9 from a5 (a7 en 32 32 (a8 (B tD U))))
lemma Pu:F ld 3823 8:=G 0x1405a08e0da1081601961dc21025a29a2e23133593933d441645f4984de51f5605a25e461f65b6a46df71e7617a27e18a4 K7
lemma xC:J ga (I 3823) 9 [er]:=c6 en 32 32 (B Pu U)
lemma xD:J ga ea 9 [em,er]:=c6 en 32 32 (B Om U)
lemma Pv:F 630456320 4079 4:=G 0x1905b09a0dc11e15d1991da21b25c29d2de3133553943d64184574994db51a55c59e5dd65b71e7e18a4 d8
lemma Fx:F 5453905920 4079 4:=G 0x1f0600a10e21231641991da21b25c29d2de31f3603a13e2423464 g7
lemma Fy:F pe 4079 6:=G js j1
lemma xE:J ga de 9 [em,ek,er]:=c6 en fu 9730992034957411 (B (N s1) (B (N Z2) (B Oo (B (N G3) (B (N Ab) (B Eq (B Pv (B Fx (B Fy U)))))))))
lemma xF:J ga de 9 [em,er]:=b7 ek xD (b8 xE)
lemma xG:J ga de 9 [er]:=b7 em xC (b8 xF)
lemma xH:J ga de 9 []:=b7 er xB (b8 xG)
lemma xI:F ga 4079 9:=h7 xH
lemma xJ:F mb 2047 8:=G 0x200940ce10815a1a21ce2162502902dc3233973d145d4a44da51855d59c5de61f6606a46e372275f7a1863 K5
lemma xK:J ga dz 9 []:=e5 [] (show F ga 3067 9 from a5 (a7 en 32 33 (a8 (B Fj U))))
lemma xL:F ld 3835 8:=G 0x2004e09a0ce1081541a21d021c24e28e2d632335139d4574a44d751e55762165d6dd7e3863 K7
lemma xM:J ga dv 9 [ek]:=c6 en 32 32 (B xL U)
lemma Pw:F 21480161280 4091 4:=G 0x170530950d41161581911cd20f24e2902d23163573953d34144584a34df5215605a25e462365f6a16e07227647a27e3 g7
lemma Fz:F 35987263488 4091 4:=G 0x1e05a0990db11c15d1921ce20d24f2902d131d35a39e3d941b45c4a44e051f5615a25e361b69c6dd71e7a38248638a4 g7
lemma Px:F 38664290304 4091 4:=G 0x180530950d41161571921cd20f24e2902d13173583953d34144564a44df5215605a25e361f6606a16e27237647a47e48648a4 g7
lemma xN:F nz 4091 4:=G 0xb0480870c910a14c1911ce20d24f2902d230f3903d14a34e051f5615a25e46226606a36df7217647a1822863 g7
lemma Y1:F ki 4091 7:=a5 (a7 fi iy 9050210 (a8 (B Pw (B (N y4) (B (N R1) (B xN U))))))
lemma Py:F mb 4091 7:=G gi Y1
lemma xO:J ga db 9 [em,ek]:=c6 en fj 0x8649248a3922 (B Q1 (B Ou (B (N y4) (B Os (B Pw (B Fz (B Px (B Py U))))))))
lemma xP:J ga db 9 [ek]:=b7 em xM (b8 xO)
lemma xQ:J ga db 9 []:=b7 ek xK (b8 xP)
lemma xR:F ga 4091 9:=h7 xQ
lemma xS:F mh 3583 4:=G 0x150430a10c910f15b1961c92222902dc3143613a03e242145a4d551f59f5d961f6606a36e27217617e3824 g7
lemma Pz:F pa 3583 4:=G jw g7
lemma xT:F 56707203072 4095 5:=G iq i5
lemma Ga:F lz 3583 7:=G 0x2009a0c811414e1a11da21b25b2952cf32235a39c3db41645b4a44da51e55c5985db62369d6de8238638a4 Y1
lemma xU:F 48330362880 4095 6:=G it P3
lemma xV:F 44722196480 4095 6:=G 0x1905c09a0db11e15d1991db21c25a29d2de3133563943d54184574d551661f6626a06e17247637e2822 P3
lemma xW:F 49085337600 4091 8:=a5 (a7 ez iy 8788001 (a8 (B (N Y0) (B Py (B (N xU) (B (N xV) U))))))
lemma xX:F 49085337600 3583 8:=G 0x2009a0ce1081541a321d2512d732239c4564a451e621 xW
lemma Qa:F 57811402752 4031 8:=G 0x1409a0e010814e1951da21b26129b2cf31636039c3e242146251955f5995df69d6e3761864 P4
lemma Y2:F 44034330624 4095 5:=G io i5
lemma xY:F 426086425 4094 7:=G 0x8420a39051669c822 l4
lemma Gb:F ob 4094 7:=G gl v7
lemma Qb:F 44034330665 4094 7:=G lj l4
lemma Gc:F 47244823340 4094 7:=G ka l4
lemma Gd:F 47982840620 4094 7:=G 0x304308410618f1cd21024e2922d131b35939c3da41e45d49a4dc51955b59e5dd62165f6a26e07247637a17e18228a4 l4
lemma xZ:F 56706993460 4094 7:=G ii l4
lemma Qc:F 56707203124 4094 7:=G fq l4
lemma Ge:F pg 3070 6:=G gm D4
lemma yA:F 6123543 3071 7:=G 0x1104b0970dd1631901ca21625c29d2e23503933d945f4d655b5e165c7607e2 l4
lemma Gf:F 391999511 3070 9:=a5 (a7 ez jq 562710817 (a8 (B (N l4) (B (N Nm) (B (N G1) (B Ge (B (N yA) U)))))))
lemma yB:F 49392315310 2046 9:=G 0x30841061951d42162532982d730f3904124965166216606a26df7247637a2822 Gf
lemma yC:J iz eh 10 []:=e5 [] (show F iz 2046 10 from a5 (a7 ep 32 32 (a8 (B yB U))))
lemma Gg:F 167813130 4094 4:=G ku f1
lemma m4:F 1331205 4030 3:=a5 <| d4 511
lemma Qd:F 201327372 3838 3:=G 0x304308418f1cd21024e2912d231b35939c3da41d45e49a4dc51955b59d5de7a17e1822 m4
lemma yD:F 234881934 3838 4:=a5 (a7 ow 32 32 (a8 (B Qd U)))
lemma yE:F 369100182 3838 4:=G gn yD
lemma Qe:F 369190294 3838 7:=a5 (a7 fi mv 141474 (a8 (B (N W6) (B (N Fr) (B yE U)))))
lemma Qf:F 45801971754 3582 7:=G fd Qe
lemma yF:J iz dl 10 [er]:=c6 ep ft 2376804477090 (B (N Gc) (B (N Gb) (B (N Gd) (B (N Ef) (B (N Rw) (B (N Gg) (B Qf U)))))))
lemma yG:F 49392312366 3966 8:=G ji X0
lemma yH:J iz du 10 [ev,er]:=c6 ep 32 33 (B yG U)
lemma yI:J iz cx 10 [et,ev,er]:=c6 ep fu 9722197049759842 (B Gd (B Mz (B Gg (B W6 (B P2 (B Eg (B W7 (B Gb (B Gc U)))))))))
lemma yJ:J iz cx 10 [ev,er]:=b7 et yH (b8 yI)
lemma yK:J iz cx 10 [er]:=b7 ev yF (b8 yJ)
lemma yL:J iz cx 10 []:=b7 er yC (b8 yK)
lemma Qg:F iz 4094 10:=h7 yL
lemma Qh:F 40349204517 2047 5:=G 0x1904709f0d910d15319e1cc2242532922d831a3583a03de41845449b4e452155f5a05e161c65b6a271e75f7e4823 Eb
lemma Qi:F 38654853156 2047 4:=G 0x1206408c0d810615e18d1df20d2532922d930f3613d541945b4a14e051f5605a45da61f6626a16e07227607e3864 d8
lemma A8:F 352408917 4094 7:=a5 (a7 fi 32 33 (a8 (B o7 U)))
lemma Y3:F 44711448617 4094 7:=G fd A8
lemma Y4:F 49073541165 2046 9:=a5 (a7 en iy 8800483 (a8 (B (N F8) (B (N Qh) (B (N Qi) (B (N Y3) U))))))
lemma yM:J gy eh 10 []:=e5 [] (show F gy 2046 10 from a5 (a7 ep 32 32 (a8 (B Y4 U))))
lemma yN:F ph 4031 4:=G iu d8
lemma Qj:F 85196805 4031 4:=G 0x190530870cd11915f19a1d421424e2932e031b3553943d441a46149c4d659b5e261d65b69c7637a37e2822 d8
lemma D5:F pc 4030 8:=a5 (a7 fi iy 9320739 (a8 (B (N Ox) (B m4 (B (N yN) (B (N Qj) U))))))
lemma Qk:F nv 3070 8:=G gx D5
lemma Ql:F 31625170973 3070 9:=a5 (a7 ez 32 32 (a8 (B Qk U)))
lemma yO:J gy dy 10 [er]:=c6 ep 32 32 (B Ql U)
lemma Qm:F 43620761640 3582 3:=G 0x404408610618a1ca20c28c32235f3a43e042146349c4d951e55a59b5dd6206626a36df7247617a27e28248a4 m4
lemma yP:F 42949836840 3582 3:=G 0x404408610618a1ca20c28c32235f3a43e04214634a04e252355f5a45e161f6606a16e27237647a27e28248a4 m4
lemma Qn:F 13086228492 3582 3:=G 0x404418a1ca31c35939b3da41d45e4a24df5215605a35e461a65c7a07e2 m4
lemma yQ:F 12884951052 3582 3:=G 0x404418a1ca3103504a24df5215605a35e46206626a16df723764 m4
lemma yR:F 9663713289 3582 3:=G 0x408418a20a3103904a24e051f5615a35e46216606a26df723764 m4
lemma yS:F 151031817 3582 3:=G 0x408418a20a31039049c4da51955b59d5de61b69c7a2822 m4
lemma Gh:F 83906565 3838 3:=G 0x318930f49b4da51955c59d5de7a1 m4
lemma Y5:F 20805 3838 3:=G ew m4
lemma Gi:F 218157901 3838 6:=a5 (a7 gf mv 141474 (a8 (B Qd (B Gh (B Y5 U)))))
lemma yT:F 14176800781 3582 6:=G kt Gi
lemma Y6:F 44023582761 4094 5:=G lj o7
lemma Gj:F 49073541165 3582 9:=a5 (a7 en kb 0x238a59659659638e1 (a8 (B (N Y3) (B (N W7) (B (N F8) (B Qm (B yP (B Qn (B yQ (B yR (B yS (B yT (B (N Y6) U)))))))))))))
lemma yU:J gy dl 10 [ek,er]:=c6 ep 32 32 (B Gj U)
lemma Qo:F 56707203124 3838 8:=G fq D5
lemma yV:J gy ed 10 [ev,ek,er]:=c6 ep 32 33 (B Qo U)
lemma yW:F 62159818809 4030 9:=G ln Y4
lemma yX:J gy dr 10 [em,ev,ek,er]:=c6 ep 32 32 (B yW U)
lemma Qp:F 419532825 4094 5:=G 0x8420a39051669c822 o7
lemma yY:F 56706990132 4094 5:=G fq o7
lemma yZ:J gy cx 10 [ex,em,ev,ek,er]:=c6 ep fu 0x249249249228a2 (B Y3 (B Fv (B Qc (B F8 (B Y6 (B oZ (B o7 (B Qp (B yY U)))))))))
lemma zA:J gy cx 10 [em,ev,ek,er]:=b7 ex yX (b8 yZ)
lemma zB:J gy cx 10 [ev,ek,er]:=b7 em yV (b8 zA)
lemma zC:J gy cx 10 [ek,er]:=b7 ev yU (b8 zB)
lemma zD:J gy cx 10 [er]:=b7 ek yO (b8 zC)
lemma zE:J gy cx 10 []:=b7 er yM (b8 zD)
lemma zF:F gy 4094 10:=h7 zE
lemma zG:J iw dy 10 []:=e5 [] (show F iw 3070 10 from a5 (a7 ej 32 32 (a8 (B Gf U))))
lemma zH:F 335626260 3838 3:=G 0x30430850c51891c920b24b31b35939d3da41c45e49d4db51c55959a5de61c65d69d6dd7a17e1823863 m4
lemma Qq:F 335545620 3838 3:=G 0x30430850c518f1cd21124e2902d231b35939d3da41c45e49c4dd51a55b5995de61a65c69c6dd7a17e1823863 m4
lemma Y7:F 1311045 4031 4:=G jj d8
lemma Qr:F 1331525 4030 5:=a5 (a7 65535 32 32 (a8 (B (N Y7) U)))
lemma Qs:F 1331525 3838 5:=G ew Qr
lemma K8:F 22554169365 4030 7:=a5 (a7 lm 2080 2274 (a8 (B (N Fk) (B m4 U))))
lemma zI:F 357827925 3838 7:=G 0x308518f1ce21125028d2d231b35a39d3dc41945e4994da51b55c59d5de6216606a36e271f7647a3823 K8
lemma zJ:F 357913941 3838 9:=a5 (a7 ni fj 0x863965961921 (a8 (B (N A8) (B (N Fq) (B (N l4) (B Y5 (B zH (B Qq (B Qs (B zI U))))))))))
lemma zK:J iw ed 10 [ek]:=c6 ej 32 32 (B zJ U)
lemma Gk:F 1864135 3967 8:=G jf r4
lemma zL:F iw 3967 10:=a5 (a7 ej 2080 2145 (a8 (B Pn (B Gk U))))
lemma zM:J iw du 10 [em,ek]:=e5 [em,ek] (N zL)
lemma zN:F 357827925 4095 6:=G gn G5
lemma zO:J iw cx 10 [et,em,ek]:=c6 ej fu 0x238a49659628a2 (B l4 (B A8 (B v7 (B Ow (B G1 (B d8 (B (N D7) (B Ej (B (N zN) U)))))))))
lemma zP:J iw cx 10 [em,ek]:=b7 et zM (b8 zO)
lemma zQ:J iw cx 10 [ek]:=b7 em zK (b8 zP)
lemma zR:J iw cx 10 []:=b7 ek zG (b8 zQ)
lemma Qt:F iw 4094 10:=h7 zR
lemma Qu:F gg 4094 10:=G fc Qt
lemma zS:F 23622411670 3838 8:=G 0x31951d42132562972d830f62166069f6e2723764 X8
lemma zT:J ik ed 10 []:=e5 [] (show F ik 3838 10 from a5 (a7 ej 32 33 (a8 (B zS U))))
lemma zU:J ik dy 10 [em]:=c6 ej 32 33 (B Qk U)
lemma zV:F 385970199 3966 8:=G 0x1105d08b0d71631901dc20a2562972e23593903d345f4db5165e169c760822 X0
lemma zW:J ik du 10 [em,ek]:=c6 ej 32 33 (B zV U)
lemma zX:F nh 4030 9:=a5 (a7 ez jq 596527202 (a8 (B (N Oy) (B (N A8) (B (N d8) (B (N D7) (B (N i5) U)))))))
lemma zY:J ik dr 10 [et,em,ek]:=c6 ej 32 32 (B zX U)
lemma zZ:F 16357786575 4094 6:=a5 (a7 ez 32 33 (a8 (B (N My) U)))
lemma qb:F 25081939415 4094 6:=G gn zZ
lemma qc:J ik cx 10 [ex,et,em,ek]:=c6 ej fj 0x8e38a4965862 (B A8 (B (N Fh) (B G1 (B d8 (B (N D7) (B Fv (B (N Fg) (B qb U))))))))
lemma qd:J ik cx 10 [et,em,ek]:=b7 ex zY (b8 qc)
lemma qe:J ik cx 10 [em,ek]:=b7 et zW (b8 qd)
lemma qf:J ik cx 10 [em]:=b7 ek zU (b8 qe)
lemma qg:J ik cx 10 []:=b7 em zT (b8 qf)
lemma qh:F ik 4094 10:=h7 qg
lemma qi:F 95703 3071 7:=G 0x1105708b0dd1631901d620a25c29d2e230f35539c3db41d46149c4dc51b55959d5df61b65c7607a17e1822 l4
lemma qj:F nh 3070 9:=a5 (a7 ez iy 8788258 (a8 (B Ge (B (N G1) (B (N A8) (B (N qi) U))))))
lemma Qv:F nq 2046 9:=G fd qj
lemma qk:J gw eh 10 []:=e5 [] (show F gw 2046 10 from a5 (a7 ej 32 32 (a8 (B Qv U))))
lemma ql:F 52344913968 3070 3:=G 0x50450860c510618b1cb20c24b28c32335f3a43e042146249d4d951e55a59b5dc6216636a26df7247607a27e48228a4 m4
lemma qm:F ny 3070 6:=G ko D4
lemma qn:F 53435633713 3070 7:=G 0x50860c618b20c24c3233603a43e141f46249d4da51e55b5995dc69c6de822864 K8
lemma qo:F 18253680657 3071 4:=G 0x1106308b0d715d18e1e02202542a32da35f39f3d345949f4e15205605a35db61f6626a16e07237607e4822 d8
lemma Qw:F nj 3070 9:=a5 (a7 en er 39217420578 (a8 (B Ge (B (N Nn) (B ql (B qm (B qn (B (N qo) U))))))))
lemma qp:J gw dy 10 [er]:=c6 ej 32 32 (B Qw U)
lemma qq:F 62159818809 3582 9:=G ln Gj
lemma qr:J gw dl 10 [ek,er]:=c6 ej 32 32 (B qq U)
lemma qs:F 28991139867 3966 8:=G kd X0
lemma qt:J gw du 10 [ev,ek,er]:=c6 ej 32 33 (B qs U)
lemma qu:F nj 4031 9:=G 0x1206408c0d811e18f1e125529b35f3d34194e259c663 tQ
lemma qv:F gw 4031 10:=a5 (a7 ej 32 32 (a8 (B qu U)))
lemma qw:J gw dr 10 [et,ev,ek,er]:=e5 [et,ev,ek,er] (N qv)
lemma qx:J gw cx 10 [ex,et,ev,ek,er]:=c6 ej er 39285299364 (B Qp (B Y3 (B tL (B P2 (B d8 (B Y6 U))))))
lemma qy:J gw cx 10 [et,ev,ek,er]:=b7 ex qw (b8 qx)
lemma qz:J gw cx 10 [ev,ek,er]:=b7 et qt (b8 qy)
lemma q10:J gw cx 10 [ek,er]:=b7 ev qr (b8 qz)
lemma q11:J gw cx 10 [er]:=b7 ek qp (b8 q10)
lemma q12:J gw cx 10 []:=b7 er qk (b8 q11)
lemma q13:F gw 4094 10:=h7 q12
lemma q14:J il dc 10 []:=e5 [] (show F il 3071 10 from a5 (a7 ep 2080 2080 (a8 (B Ew (B Pg U)))))
lemma q15:F 24696157655 3839 9:=G ew Q3
lemma q16:J il dg 10 [ek]:=c6 ep 2080 2080 (B X3 (B q15 U))
lemma q17:J il dt 10 [em,ek]:=c6 ep 2080 2145 (B X4 (B Gk U))
lemma q18:J il cz 10 [et,em,ek]:=c6 ep 2080 2080 (B Q3 (B X2 U))
lemma q19:F 23622321558 4095 4:=G 0x30850c51a11e022325f2a22e430f3913d14a34e052256159f5e462266069f6e3721764 n1
lemma q1a:F 7518056903 4095 7:=G ir Ph
set_option maxHeartbeats 0 in
lemma q1b:J il e7 10 [ex,et,em,ek]:=c6 ep li 0x8a58658e38e5924924860 (B Fe (B Fh (B Z7 (B v8 (B Pp (B i5 (B n1 (B Fs (B Fg (B R2 (B Po (B Fw (B q19 (B q1a U))))))))))))))
lemma q1c:J il e7 10 [et,em,ek]:=b7 ex q18 (b8 q1b)
lemma q1d:J il e7 10 [em,ek]:=b7 et q17 (b8 q1c)
lemma q1e:J il e7 10 [ek]:=b7 em q16 (b8 q1d)
lemma q1f:J il e7 10 []:=b7 ek q14 (b8 q1e)
lemma Qx:F il 4095 10:=K9 (h7 q1f)
set_option maxHeartbeats 0 in
abbrev Mt:=[(50164064302,9),(fo,11),(pc,8),(426086425,8),(ob,8),(44034330665,8),(47244823340,8),(47982840620,8),(56706993460,8),(56707203124,8),(iz,11),(gy,11),(gg,11),(iw,11),(ik,11),(gw,11),(il,11),(352408917,8)]
def Du:List H:=[⟨4032,0x3fffffffffffc000000000000000000000000000000ffff0000,0x100c0180600300300600400c01804000000000000003001801800800c0800000002000266330010,0x3fffffffffffc00000000000000000000000000000099cc0000,0x100c0180600300300600400c01807fffffffffffc003001801800800c0800000002000299cc0010,0x100c0180600300300600400c01804000000000000003001801800800c0800000002000200000010,ox,0,ox,0x41001040001001041001000000⟩,⟨0x3f000,0x1fffffffc00000000000000000000000000000000000001ffff00000000,0x60300e01801c01c0180180000000001c01c01801801c00e00600300301020040044e71c00440122,0x1fffffffc0000000000000000000000000000000000000118e300000000,0x60300e01801c01c018019fffffffc01c01c01801801c00e0060030030102004004518e300440122,0x60300e01801c01c0180180000000001c01c01801801c00e00600300301020040044000000440122,0x1040000000000,0,0x1040000000000,0x41041041041040001041041041⟩,⟨0xfc0000,0xfffffffffffe000000000000000000000000000000000000000003fffe000000000000,0x18040300200000000000000300600806006006002006003001800c00400040099998002000080004,0xfffffffffffe0000000000000000000000000000000000000000026666000000000000,0x1804030020fffffffffffe0300600806006006002006003001800c004000400a6666002000080004,0x18040300200000000000000300600806006006002006003001800c00400040080000002000080004,oj,0,oj,0x1000041000000000040041040⟩,⟨0x3f000000,0x1fffff000000000000000000000000000000000000000000000000001ffc0000000000000000,0xe0780000001e00e00e00e03c0380707803803803c07801c00e00700780200ff02220084008801240,0x1fffff00000000000000000000000000000000000000000000000000100c0000000000000000,0xe0781fffff1e00e00e00e03c0380707803803803c07801c00e0070078020100c2220084008801240,0xe0780000001e00e00e00e03c0380707803803803c07801c00e007007802000002220084008801240,ou,0,ou,0x40041041041041040000041041⟩,⟨0xfc0000000,0xffffe00000000000000000000000000000000000000000000000000003ffe0000000000000000000,0x1c03c0e00700700f01c01c0383801c01c03c03800e007007807803c79002440110809100a400,0xffffe000000000000000000000000000000000000000000000000000003860000000000000000000,0xfffffc03c0e00700700f01c01c0383801c01c03c03800e007007807800387002440110809100a400,0x1c03c0e00700700f01c01c0383801c01c03c03800e007007807800001002440110809100a400,oo,0,oo,0x1041001041041041041000041⟩,⟨0x41041041,0x7fe003ff00000000000000000000000000003ffc0000000000007ffc07e0fc00000000000f0007,0xa000120000040040080080100200802402402800002401200a005000000600c88882104000c0006,0x7fe003ff00000000000000000000000000003ffc0000000000007ffc0780f00000000000030001,0xa7fe123ff0040040080080100200802402402bffc02401200a0057ffc0780f08888210400030001,0xa000120000040040080080100200802402402800002401200a00500000000008888210400000000,0x1041041001000001,0,0x1041041001000001,0x41041041040000000040041040⟩,⟨0x82082082,0x3fc0000000000000000000000000000000000000000ff00000000,0x318c660c632219219231264664cc008c24c24c44648c126093089888c4408111111000e322114889,0x3fc00000000000000000000000000000000000000001c00000000,0x318c660c632219219231264664cffc8c24c24c44648c126093089888c44081111110001c22114889,0x318c660c632219219231264664cc008c24c24c44648c126093089888c44081111110000022114889,oq,0,oq,0x1041041001000000001000041⟩,⟨0x104104104,0xff80000000000000000ffe000000000000000000000000000007ff8003f80000003e000000000078,0x1180500c04a04a0540000881101410810811008810a08504500001183802200026420844220070,0xff80000000000000000ffe000000000000000000000000000007ff8003c000000018000000000008,0xff9180500c04a04a054ffe0881101410810811008810a0850457ff811bc002200018420844220008,0x1180500c04a04a0540000881101410810811008810a08504500001180002200000420844220000,oy,0,oy,0x41001040041041041001001041⟩,⟨0x208208208,0x7ff00000000000000001ffc0000000007ff800000000000007c0000001f00780,0x4422088090490290000250900a00a1210a1000091121050800012212208104400640841001c00700,0x7ff00000000000000001ffc0000000007ff80000000000000180000000300080,0x44220880904902907ff250900a00a1210a11ffc9112105087ff92212208104400180841000300080,0x4422088090490290000250900a00a1210a1000091121050800012212208104400000841000000000,oh,0,oh,0x40001041000041041040001⟩,⟨0x410410410,0x7ff800000001ffc00001ffe000000000fff800000000000000078001f001e003800,0x804010010090000028048120000142400000a0120240000028024024010208806000180018003000,0x7ff800000001ffc00001ffe000000000fff80000000000000001800070006000800,0x80401001009007ffa80481201ffd42401ffea01202400fffa8024024010208801800070006000800,0x804010010090000028048120000142400000a0120240000028024024010208800000000000000000,pk,0,pk,0x41041040040041000000041040⟩,⟨0x820820820,0x1ffc00fff800000001ffe00003ffe000000003fff0000000000000001f038001e000e000c000,0x2000004004008000010020000100100200000080040040040020410020001000080008000,0x1ffc00fff800000001ffe00003ffe000000003fff0000000000000000f018000e00060004000,0x1ffe00fffc00400801fff00203fff001002003fff8004004004002040f018000e00060004000,0x2000004004008000010020000100100200000080040040040020400000000000000000000,oi,0,oi,0x40001041041041040000001⟩]
set_option maxHeartbeats 0 in
lemma aA:Du=i3 b5 ke Mt cx:=by decide +kernel
abbrev oN:=O9 b5 ke kh eo fp
abbrev Dy:List f9:=[⟨0,Nat.sub 0x9a38e38e38e39a69a69a69a68e5 (f4 Du),Du⟩]
abbrev t9:=Dy.flatMap (fun s=>p4 b5 eo fp 13 (true,s))
abbrev x8:=I7 b5 ke kh eo fp 13
abbrev Cj:=I7 b5 ke kh eo fp 12
abbrev Ce:=(t9.take 1).flatMap (p4 b5 eo fp 12)
set_option maxHeartbeats 0 in
lemma Wa:(Ce.take 22).all (Cj)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wb:(Ce.drop 22).all (Cj)=true:=by decide +kernel
lemma Wp:Ce.all (Cj)=true:=L9 Wa Wb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:(t9.take 1).all (x8)=true:=Hs b5 ke kh eo fp 10 (t9.take 1) (by decide +kernel) Wp
set_option maxHeartbeats 0 in
lemma Yj:((t9.drop 1).take 5).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yk:((t9.drop 6).take 1).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
def rssProofYl:PLift (((t9.drop 7).take 1).all (x8)=true):=⟨by decide +kernel⟩
lemma Yl:((t9.drop 7).take 1).all (x8)=true:=rssProofYl.down
set_option maxHeartbeats 0 in
lemma Ym:((t9.drop 8).take 4).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yn:((t9.drop 12).take 5).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yo:((t9.drop 17).take 6).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
def rssProofYp:PLift (((t9.drop 23).take 1).all (x8)=true):=⟨by decide +kernel⟩
lemma Yp:((t9.drop 23).take 1).all (x8)=true:=rssProofYp.down
set_option maxHeartbeats 0 in
lemma Yq:(t9.drop 24).all (x8)=true:=by decide +kernel
lemma aI:t9.all (x8)=true:=L9 Yi (p5 Yj (p5 Yk (p5 Yl (p5 Ym (p5 Yn (p5 Yo (p5 Yp Yq)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR:Dy.all (oN 14)=true:=M3 b5 ke kh eo fp 11 Dy (by decide +kernel) aI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1g:J b5 cx 14 cx:=Sl aA (show n6 gf ke kh eo 164834820905867543762872899340320 195499892568531433709626701015269 14 Mt=true from by decide +kernel) (B Mz (B (N wW) (B l4 (B xY (B Gb (B Qb (B Gc (B Gd (B xZ (B Qc (B Qg (B zF (B Qu (B Qt (B qh (B q13 (B (N Qx) (B A8 U)))))))))))))))))) oR
lemma Qy:F 9666035721 4031 4:=G 0x1f0530870cd11f1591a01d421424e2932da32235639642245c4a14d55a05db6236606a16e271f75f7a47e1 d8
lemma q1h:F 153354249 4031 4:=G 0x190530870cd11915f19a1d421424e2932e031c35639641c46249b4d559a5e161d7637a37e1 d8
lemma q1i:F 14180155405 4031 7:=G 0x1505b0890cf1211491941da21a24e2a02db3133593943d341f4554974dd52055f5a35e161f65c69f6e37227627a17e28a4 Q2
lemma q1j:F 221512525 4031 7:=G 0x1605c0900e210a1621941da20e26029a2dc3133593933df4144564974dd51d56359a5e061d65b6e175f7a0823864 Q2
lemma q1k:F mg 4031 8:=G 0x140880da10e1601971ce20b25d2912e33183603a33de4124645175595985df61f6606a46e4723761823864 K5
lemma q1l:F 14180156237 4031 9:=a5 (a7 os ft 2235019970852 (a8 (B Qj (B Y7 (B Qy (B q1h (B q1i (B q1j (B q1k U)))))))))
lemma q1m:F 22554170709 3071 9:=G jt q1l
lemma q1n:F 13962052429 4030 7:=a5 (a7 134217727 2080 2210 (a8 (B (N Qy) (B (N Y7) U))))
lemma q1o:F 22554084693 4030 7:=G gn q1n
lemma q1p:F 22554170709 4030 9:=a5 (a7 os jq 562452772 (a8 (B (N Fk) (B (N Y7) (B m4 (B K8 (B q1o U)))))))
lemma q1q:F 22906406229 3070 9:=G gx q1p
lemma q1r:F 402753024 3581 3:=G 0xa04708b0c810914c1881ca31c35939d3da41b45e49a4dc51b55959d5de69d7a27e2823 m4
lemma q1s:F 151032384 3581 3:=G 0xa0480870c910b14c18920a31039049c4da51955b59d5de61b69c7a2822 m4
lemma q1t:F 419534400 4093 5:=G kf o7
lemma q1u:F 426088000 4093 7:=G kf l4
lemma Q6:F 153354816 3583 4:=G 0x1605c0840d010a1621941da21c24e29a2e03133593963d341445f4954db59c5e161c65d69c7637a17e3822 d8
lemma q1v:F 494262080 3581 9:=a5 (a7 ez ft 2509931698340 (a8 (B (N K0) (B D4 (B q1r (B q1s (B (N q1t) (B (N q1u) (B (N Q6) U)))))))))
lemma q1w:F 58888249398 3070 9:=G 0x90470880cb10c14a1881c924c28c31b35939a3dd41e45c49a4db51955e59c5dd62165f6a06e37247627a17e18638a4 q1v
lemma q1x:J b5 dy 14 dy:=Cl eo fj 0x9249269a4924 (B Qw (B Ql (B Gf (B (N A8) (B (N l4) (B (N q1m) (B q1q (B q1w U))))))))
lemma Qz:F 53448278016 4031 6:=G 0x180640860cc11e1521941e022426029a2ce31335f3983d44194534954e156459b61b66369e6e37a47e2824 j5
lemma q1y:F 46182346752 4031 8:=G 0x120640980c610c15e18e1e02142642a02da35f3933d241f4594994e251655e5a45dc66169e7227e3824864 A7
lemma q1z:F 460173312 4031 8:=G 0x1105d0970c510b16318e1da21425d29a2e03593933d141945f4994dc51655a59d5e265b6dd7617e1822863 A7
lemma q1A:J b5 cz 14 cz:=Cl eo er 40359581988 (B Q3 (B Fp (B Qa (B Qz (B q1y (B q1z U))))))
lemma q1B:F 11814088715 4091 8:=G ir A7
lemma q1C:F ob 4091 8:=G gl A7
lemma q1D:J b5 db 14 db:=Cl eo ft 2582962657507 (B (N Qx) (B (N sX) (B Eu (B xR (B Ns (B q1B (B q1C U)))))))
lemma Y8:F 21480080640 3071 4:=G 0xb0630850d111715d1df20b24d2932d93133613973d741545b49f4e05235615a05da61f6626a36e07217607e4863 d8
lemma Y9:F 18258068544 3071 4:=G 0x170630850d110b15d1941e022324e2a02da31335f3973d34144594954e15205575a35db6236626a16e071f7607a17e4863 d8
lemma G2:F ki 3069 9:=a5 (a7 fi ft 2513169434785 (a8 (B Er (B (N X7) (B (N K4) (B (N Q4) (B (N K3) (B (N Y8) (B (N Y9) U)))))))))
lemma q1E:F fg 3069 10:=a5 (a7 en 32 32 (a8 (B G2 U)))
lemma q1F:F lc 2045 10:=G ie q1E
lemma q1G:F 357827904 3069 6:=G gn D4
lemma q1H:F 21810382080 4093 4:=G 0x704908b0c810a14c1991db21d25a29c2de31f3613a33e04224644994dc51a55d59b5de61f6636a26e17207647e3822 f1
lemma Gl:F 289670208 3071 4:=G 0x1705d0850d110b1631941da21d24e29a2e03133593973d341445f4954db51a55759d5e161d65c7627a17e2823863 d8
lemma Q7:F 22906406208 3069 9:=a5 (a7 fi fj 0x9248a4924921 (a8 (B Er (B (N K4) (B (N Y8) (B (N Y9) (B (N K3) (B q1G (B (N q1H) (B (N Gl) U))))))))))
lemma Ra:F mg 3581 9:=G gn Q7
lemma q1I:F 14180209472 3581 10:=a5 (a7 jk 32 32 (a8 (B Ra U)))
lemma q1J:F md 3837 8:=G 0x50431061971d52142562982d33233613a03e242445f49d4db51a55c59e5d965b7a48a4 K7
lemma q1K:F 798915 4091 5:=a5 (a7 32767 32 32 (a8 (B Eo U)))
lemma q1L:F 32212256640 3839 5:=G 0xa0620840d011615c18b1e32162512972dd31636139041545b4a34e05225615a05da62065f6a26e17237607a37e4 q1K
lemma Q8:F jm 3837 10:=a5 (a7 jk er 39217158498 (a8 (B Nk (B (N K4) (B (N W4) (B No (B q1J (B (N q1L) U))))))))
lemma q1M:F 50466061248 3965 10:=G 0x604310618c1c928c3243613a03e241f4634984d559861e65b71e7a38a4 Q8
lemma q1N:F 22906406208 4029 9:=G gx G2
lemma q1O:F 91520 3069 3:=G jx m4
lemma Gm:F 6124992 3069 8:=a5 (a7 gf mv 149731 (a8 (B (N K3) (B (N K6) (B q1O U)))))
lemma q1P:J fe dq 9 []:=e5 [] (show F fe 3069 9 from a5 (a7 en 32 32 (a8 (B Gm U))))
lemma q1Q:F ot 3837 7:=G 0x431991db21a25c29d2de3133553943d64174587e1 r3
lemma q1R:J fe dk 9 [ek]:=c6 en 32 33 (B q1Q U)
lemma Rb:F ot 3965 7:=G mj r3
lemma q1S:J fe ec 9 [em,ek]:=c6 en 32 33 (B Rb U)
lemma Rc:F 289670208 4031 4:=G 0x190530990cd10715f19a1d421324e2942e031d35739a3d141446349b4d551955a59b5e161c69d7627a27e1822863 d8
lemma q1T:F 357827904 4031 6:=G 0x1705d0850d110b1631941da21d24e29a2e03133593973d341445f4964dc51c5995e261c65b7617a27e1823 j5
lemma q1U:F 318846144 4031 6:=G 0x1105d0850d710b16318f1db20b2552e13593913d345f4dc5175e269d760823 j5
lemma Rd:F fe 4031 9:=a5 (a7 en fu 9722195974703396 (a8 (B Nx (B Ey (B Ny (B Fu (B (N Rz) (B Fo (B Rc (B q1T (B q1U U)))))))))))
lemma q1V:J fe dh 9 [et,em,ek]:=e5 [et,em,ek] (N Rd)
lemma Re:F 798912 4093 4:=G 0x90480870ca10b14c1951d42132562972d830f49561b7a1 f1
lemma q1W:J fe da 9 [ex,et,em,ek]:=c6 en er 39234193700 (B K3 (B Od (B K6 (B (N Sa) (B (N Hb) (B Re U))))))
lemma q1X:J fe da 9 [et,em,ek]:=b7 ex q1V (b8 q1W)
lemma q1Y:J fe da 9 [em,ek]:=b7 et q1S (b8 q1X)
lemma q1Z:J fe da 9 [ek]:=b7 em q1R (b8 q1Y)
lemma q20:J fe da 9 []:=b7 ek q1P (b8 q1Z)
lemma Gn:F fe 4093 9:=h7 q20
lemma Rf:F mb 2031 9:=G gi G2
lemma q21:J fw (I 2031) 11 []:=e5 [] (show F fw 2031 11 from a5 (a7 ej 32 33 (a8 (B Rf U))))
lemma q22:F 834928640 3071 4:=G 0x1804609e0cc1121641971d221d24b2912e331436439a3d24244604d85195575985df65e6dd71e7617e3864 g7
lemma q23:F 869216256 4079 7:=G 0x1104d08e0cf1121501971d32142552982d631d35939a3db41e45c49c4de51d55959b5da61a65b69c6de71e7a37e38238638a4 P7
lemma Rg:F lf 3071 6:=G 0x1f04d0990df1071531a11cf21b25929b2d532335139d3e141b4574a04db51a56359d5db62266169c6df7227637a47e2823 j1
lemma Go:F 57811402752 3071 7:=G 0x2009a0c811414e1a11da21b25b2952cf32335439d3d54174574a451e55d59862269c8228a4 Y1
lemma q24:F 35995779072 4095 3:=G 0x1f05309f0c711914d1a01d421325429a2ce3243583a43d841e4a14d551f56159b5e46226616a06df71f7647a3822 Gy
lemma Z0:F 38177341440 3951 5:=a5 (a7 kg 32 33 (a8 (B (N q24) U)))
lemma Rh:F 44711448576 3567 5:=G kv Z0
lemma q25:F 44711448617 3567 6:=a5 (a7 fi 32 32 (a8 (B Rh U)))
lemma q26:F 46903590912 3951 7:=a5 (a7 fi 32 33 (a8 (B Z0 U)))
lemma q27:F 46892494848 3567 7:=G 0x441ca3133563953d441745865c7e2 q26
lemma Ri:F nq 3567 9:=a5 (a7 ez iy 9312419 (a8 (B (N Ee) (B q25 (B q27 (B Rh U))))))
lemma q28:F 58902405120 3055 9:=G 0x120640860de10c15818d1df21225928d2d330f3613983db41245549b4e251e55c5995dc61e6636dd7a18248638a4 Ri
lemma Rj:F pf 4079 6:=G fz j1
set_option maxHeartbeats 0 in
lemma q29:J fw ea 11 [er]:=c6 ej li 0x9218e48e69e28a59a69a4 (B (N Fy) (B (N On) (B (N Ep) (B (N Eq) (B (N Ab) (B (N K2) (B Om (B (N Op) (B (N q22) (B (N q23) (B (N Rg) (B (N Go) (B q28 (B (N Rj) U))))))))))))))
lemma q2a:F 119304192 3823 7:=G mz r3
lemma q2b:F 23997276160 3839 7:=G 0xd05f0990cd1131471911e321d2532972d730f36139b3d941545d4994e251c55b59b5d96216606a06df7227637a27e4823 L7
lemma q2c:F 119275520 3839 4:=G 0x305b0950c910f16119b1da21425a28e2e03153593933db41545f4944dc51655a59b5e261c65d7637a17e3822863 f1
lemma Rk:F fk 3823 10:=a5 (a7 en ft 2579707873633 (a8 (B Pu (B (N Fx) (B (N G3) (B (N Gz) (B q2a (B (N q2b) (B (N q2c) U)))))))))
lemma q2d:J fw (I 3823) 11 [ek,er]:=c6 ej 32 32 (B Rk U)
lemma q2e:F 20406076608 3965 5:=G ks Z0
lemma q2f:F md 3965 8:=G 0x1061931d42152562982d74124994da51b55c59e5dd71e8a4 K7
lemma Z1:F 42540466176 3951 8:=a5 (a7 gf 32 34 (a8 (B Z0 U)))
lemma q2g:F 24702092736 3965 8:=G ks Z1
lemma q2h:F fb 3965 10:=a5 (a7 ez ft 2303789255013 (a8 (B (N Re) (B (N K6) (B (N Fd) (B Rb (B q2e (B q2f (B q2g U)))))))))
lemma Rl:F ma 3951 10:=G gi q2h
lemma q2i:J fw (I 3951) 11 [em,ek,er]:=c6 ej 32 32 (B Rl U)
lemma q2j:F 52613550080 4031 4:=G 0x110630850cb11715d1921e421d24c2982de35f3913d241345949f4e05235645a05da61f6616a06dd7237607e28a4 v5
lemma Rm:F 20401172480 4031 4:=G ix v5
lemma q2k:F oz 4031 4:=G 0x1e0460920cc1181641991de20d2592932df31a3643a43de41446049d4d851855d5e361b6606a46e07237617a0864 g7
lemma q2l:F pf 4031 6:=G fh j1
lemma q2m:F 25082032151 4091 9:=a5 (a7 ez er 37086701730 (a8 (B Q1 (B tN (B j5 (B Ok (B Ff (B Oh U))))))))
lemma q2n:F 55630049280 4031 9:=G jh q2m
lemma q2o:F ga 4031 9:=G 0x2009a0c810e1541a221c2902d632339d4574a451e621 wY
lemma q2p:F 7635496960 4091 8:=G kl A7
lemma q2q:F fk 4091 9:=a5 (a7 en fj 0x8258e39248a2 (a8 (B Oc (B Q1 (B Fi (B X1 (B (N X6) (B (N L8) (B (N Op) (B q2p U))))))))))
lemma q2r:F fk 4031 9:=G gq q2q
set_option maxHeartbeats 0 in
lemma Gp:F fw 4031 11:=a5 (a7 ej li 0x8618649a69a68e48a4862 (a8 (B Fu (B (N G0) (B Qz (B Qa (B Fb (B (N Z2) (B Fa (B q2j (B Rm (B q2k (B q2l (B q2n (B q2o (B q2r U))))))))))))))))
lemma q2s:J fw (I 4015) 11 [et,em,ek,er]:=e5 [et,em,ek,er] (N Gp)
lemma q2t:F 85217280 4079 4:=G 0x1a05b0990dc11d15e18e1cf20d2502912d23143553933d641745849b4d951a55c59d5de61b65b7a07e1 f1
lemma q2u:F 39268122624 4079 4:=G 0x180530950d411615719e1d921b25a29c2dd3173583953d34144564a44df5215605a25e361d65e6dd71e7a07e28638a4 g7
lemma q2v:F 834928640 4079 4:=G 0x1905d09a0db11e15c1991de21d25a29c2db3133573943d54184564994dc51e55d59b5da7e38238638a4 d8
lemma q2w:F 51130368 4079 4:=G 0x1b05a0990dc11d15e1951d42132562972d830f4994da51b55c59d5de7a1 f1
lemma q2x:F 41449840640 4095 6:=G 0x150540930d61181571931d42152562972d830f41249b4da51955c59e5dd62166069f6e27247637a18a4 P3
set_option maxHeartbeats 0 in
abbrev Mu:=[(ga,10),(pe,7),(pf,7),(ly,8),(42530402304,8),(40349204480,5),(5453905920,5),(oz,5),(630456320,5),(pb,5),(56707203072,6),(22906404864,6),(lf,6),(ov,6),(ma,10),(nf,9),(85217280,5),(39268122624,5),(834928640,5),(51130368,5),(41449840640,7)]
abbrev oL:=i3 fw ms Mu de
abbrev oO:=O9 fw ms nl ej gv
abbrev Dz:=m2 ej gv 0x249a69a68a19659659a69a69a38e4921 11 [ex,et,em,ek,er] fw oL
abbrev W1:=Dz.flatMap (fun s=>p4 fw ej gv 10 (true,s))
abbrev V5:=I7 fw ms nl ej gv 10
set_option maxHeartbeats 0 in
lemma Yr:(W1.take 14).all (V5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ys:((W1.drop 14).take 16).all (V5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yt:(W1.drop 30).all (V5)=true:=by decide +kernel
lemma aJ:W1.all (V5)=true:=L9 Yr (p5 Ys Yt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:Dz.all (oO 11)=true:=M3 fw ms nl ej gv 8 Dz (by decide +kernel) aJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2y:J fw de 11 [ex,et,em,ek,er]:=S7 (show n6 fw ms nl ej 43210459291547741392174553324668979232 48653964412094329905927692192475662625 11 Mu=true from by decide +kernel) (B xI (B Fy (B Rj (B (N Z2) (B (N q2X) (B Oo (B Fx (B On (B Pv (B tH (B (N xT) (B (N Ab) (B (N G3) (B (N Gz) (B (N G0) (B K2 (B q2t (B q2u (B q2v (B q2w (B (N q2x) U))))))))))))))))))))) oS
lemma q2z:J fw de 11 [et,em,ek,er]:=b7 ex q2s (b8 q2y)
lemma q2A:J fw de 11 [em,ek,er]:=b7 et q2i (b8 q2z)
lemma q2B:J fw de 11 [ek,er]:=b7 em q2d (b8 q2A)
lemma q2C:J fw de 11 [er]:=b7 ek q29 (b8 q2B)
lemma q2D:J fw de 11 []:=b7 er q21 (b8 q2C)
lemma Gq:F fw 4079 11:=h7 q2D
lemma q2E:J b5 de 14 de:=g2 Gq
lemma q2F:F 40349356032 2015 7:=G 0x1061991da21b25c29e2dd4124994da51b55c59d5de71e8a4 Q5
lemma q2G:F 39728601408 2015 7:=G ie Q5
lemma q2H:F 5370020165 4093 5:=a5 (a7 4095 32 32 (a8 (B Oe U)))
lemma q2I:F 35987265600 4063 5:=G 0x704808c0c910a14b19f1e02242612a22e331f3603a23e342446149f4e05215625a35e461f6606a46e1722763823864 q2H
lemma q2J:F 47244820480 2047 4:=G 0x60640920cc11815e18c1e22102962dc31236141545b49e4df51b55c59e5d96246606a16e271f7607a47e3 f1
lemma q2K:F 47982837760 2047 4:=G 0x606409e0cc11215818c1e221c2902d631e36139b3dc41b4554984df51959e6246606a06e272175f7a47e3 f1
lemma Rn:F nn 4063 6:=G jd j1
lemma q2L:F 39258832896 4063 4:=G 0x1204f08d0ce11015119e1db21925a29c2dd32436139f3e04224634a24e452355f5a15e061d65d69e6de7a07e3822864 v5
lemma Ro:F nm 2015 10:=a5 (a7 ez fu 0x258e59648a28e5 (a8 (B (N tR) (B (N Ei) (B q2F (B q2G (B (N q2I) (B (N q2J) (B (N q2K) (B (N Rn) (B (N q2L) U)))))))))))
lemma q2M:J fa (I 2015) 12 []:=e5 [] (show F fa 2015 12 from a5 (a7 ei 32 33 (a8 (B Ro U))))
lemma q2N:F 11814088704 3551 7:=G 0x440841ca20a3133563943d54174584d551661f6626a06e17237647e1822 r3
lemma q2O:F oc 3551 7:=G 0x30440841951d62142532972d83143533963d54174584964d55166216626a06df7237647a0822 r3
lemma Gr:F 9666036288 3583 4:=G 0x160620840d010a15c1941e022224e2a02da31335f3963d34144594954e15a25db62266369f6e17207607e4 d8
lemma q2P:F 31625172800 4091 8:=a5 (a7 en mv 137314 (a8 (B (N Gx) (B Nc (B Q1 U)))))
lemma q2Q:F 50176122880 4063 8:=G jl q2P
lemma Rp:F 48318569280 4095 6:=G 0x1f04d09f0d31071591a01ce20d25428e2da3243523993d841a45e4a24d85225985dc62166169f6e272475f7a37e1 P3
lemma aK:F nm 4091 8:=a5 (a7 ez er 36029471011 (a8 (B Fz (B (N Z8) (B (N Y0) (B Nc (B (N Z6) (B (N Rp) U))))))))
lemma Kt:F 46892497600 4063 8:=G lp aK
set_option maxHeartbeats 0 in
lemma aL:J fa dp 12 [er]:=c6 ei lr 0x238e79249659269a7962 (B (N Ps) (B (N Ei) (B (N Pq) (B (N P8) (B (N K1) (B (N Ga) (B (N Rn) (B (N Pr) (B q2N (B q2O (B (N Gr) (B (N q2Q) (B (N Kt) U)))))))))))))
lemma Ku:F lz 3807 9:=G 0x1409a0c812014e1951da21b25b2a12cf31736039d3e142346351955959f5df69c7227618a4 Q7
lemma aM:J fa ef 12 [ev,er]:=c6 ei 32 34 (B Ku U)
lemma aO:F 24702092736 3935 8:=G 0x8510618d1ce2112502922cf31935a39d3dc41e45b51759861f6606a36e27247618238a4 Z1
lemma aP:F 6442475904 4063 4:=G ig f1
lemma aQ:F 3222024192 4063 4:=G jr f1
lemma Kv:F fb 3935 10:=a5 (a7 ez fu 0x259619a68e3864 (a8 (B (N uJ) (B (N X4) (B (N Ob) (B (N Fc) (B (N Rt) (B (N Ru) (B aO (B (N aP) (B (N aQ) U)))))))))))
lemma aR:F ma 3935 10:=G gi Kv
lemma aS:J fa (I 3935) 12 [em,ev,er]:=c6 ei 32 33 (B aR U)
lemma Kw:F mg 3999 9:=G ju G2
lemma aT:J fa dj 12 [et,em,ev,er]:=c6 ei 32 34 (B Kw U)
lemma aU:F 39268122624 4063 4:=G 0x150530980d41161571a11df2242602a22e33183553973d341445649b4d951e55a59c5dd6246616a36df720762 g7
lemma aV:F mi 4063 4:=G 0x150530960d41171581a11df2222602a32e43163553943d34174584a24e152055f5a35e462165f6a26e07237647a27e1 g7
lemma aW:F 35995779072 4063 4:=G 0x1905a09e0db11c15d19f1e02242612a22e331935a39d3de41b45c51855859861f6606a36e47217628248648a4 g7
lemma aX:F 38664145152 4063 4:=G 0x150530980d41161571a11df2242602a22e33183553973d34144564a44e152355f5a05e262066269f6e3724761 g7
lemma aY:F 38664290304 4063 4:=G 0x150530980d41161571a11df2242602a22e33183553973d34144564974d85166246616a36df7207627a37e4822 g7
lemma aZ:F 41439879168 4063 6:=G 0x1204f08e0cd11015119e1db21a25929c2dd3243613a03df4224634a24e15205635a45df61d6de j1
lemma Kx:F 46182346752 4063 8:=G 0x20840c610618e1cd21025228f2d132035f3a23e442146349451655859862065f6a36e1724762 r4
lemma bA:F 39738300736 4063 8:=G 0x60860c61061981d42132552962d731e35a3993db41c45d4a44e051f5615a25e361d69e6dd71e7a28238648a4 P4
lemma Ky:F 49392315264 4063 8:=G 0x20430840c610618e1cf21025228d2d13203613a23e441f4634a24e452355f5a15e062466369f6e07227617a37e38238638a4 r4
lemma Kz:F 50344128 4091 4:=G kp v5
lemma bB:F 77843 4091 4:=G 0xe04d08f0d011115218849461a7a0 d8
lemma bC:F nh 4091 9:=a5 (a7 ez my 0x9249249248618a2 (a8 (B j5 (B Ok (B L7 (B P7 (B Nq (B Es (B Nr (B v5 (B Kz (B bB U))))))))))))
lemma La:F nm 4063 9:=G 0xc04908a0c810714b19e1db21c25a2992dd3243613a23e041f4634994da51b55c59d5de6236626a06e172475f bC
lemma bE:F 16361780160 4093 10:=a5 (a7 kr 32 32 (a8 (B P5 U)))
lemma bF:F 16361780160 4063 10:=G gj bE
set_option maxHeartbeats 0 in
lemma bG:J fa dd 12 [ex,et,em,ev,er]:=c6 ei gc 0x218a38e39679e79e79669a68e3 (B Kt (B X9 (B (N K1) (B (N uL) (B (N Z3) (B Ei (B aU (B aV (B aW (B aX (B aY (B aZ (B Kx (B bA (B Ky (B La (B bF U)))))))))))))))))
lemma bH:J fa dd 12 [et,em,ev,er]:=b7 ex aT (b8 bG)
lemma bI:J fa dd 12 [em,ev,er]:=b7 et aS (b8 bH)
lemma bJ:J fa dd 12 [ev,er]:=b7 em aM (b8 bI)
lemma bK:J fa dd 12 [er]:=b7 ev aL (b8 bJ)
lemma bL:J fa dd 12 []:=b7 er q2M (b8 bK)
lemma Dm:F fa 4063 12:=h7 bL
lemma bM:J fa dp 12 []:=e5 [] (N Dm)
lemma bN:F 187478016 3567 7:=G kv r3
lemma Dn:F nm 3567 9:=G 0xc0490880ca10b1473243613a03e242345f4984d561e65b Ri
lemma Lb:F 238609280 3583 6:=G 0x1304d0990c711315f1961d021c2962e231439a41446049751d5e361d7617a3 Eh
lemma bO:F 15267323918 3839 6:=G 0x4d0990df1071531991cf21b26129b2d539a3e041a4544994da51d56359b5db61f66069c6e2721763823864 Eh
lemma bP:F 15267324814 3823 8:=a5 (a7 os mv 137313 (a8 (B (N pB) (B (N oW) (B (N bO) U)))))
lemma bQ:F 15270994816 3567 8:=G ll bP
lemma bR:F mg 4079 7:=G ju Y1
lemma bS:F 49085156160 3567 9:=a5 (a7 ja er 36046256356 (a8 (B (N Q6) (B (N L5) (B (N Gw) (B (N Ga) (B (N Pt) (B (N bR) U))))))))
lemma bT:F 153391104 4079 4:=G 0x1a05c0990db11d15e18e1d020d24f2912d23143563933d541745849c4db51a55959d5de61a65c69c7a07e2822 f1
lemma bU:J fa dx 12 [el]:=c6 ei kb 0x278a39629269669e7 (B (N Pt) (B (N Q6) (B (N L5) (B (N Ec) (B (N R4) (B bN (B Dn (B (N Lb) (B bQ (B bS (B (N bT) U)))))))))))
lemma Lc:F lz 2039 9:=G 0x1a0a00c811414e19e1ce22424c2982d231c3a23d241649b4e05215645a15e261d6606a36e27217647a1864 G2
lemma bV:J fa (I 2039) 12 []:=e5 [] (show F fa 2039 12 from a5 (a7 ei 32 34 (a8 (B Lc U))))
lemma bW:F oe 3575 7:=G ew F9
lemma Ld:F 153391104 4087 4:=G 0x140530960d511715818e1cd21024f2912d231a35939c3db41d45e61a69c7a0822 f1
lemma bX:F 116480 3067 3:=G 0x1104508b0d711d16318d1d120d2532992df30f3593d541b4614954d759c5e265d7607a17e3 m4
lemma bY:F 30064885760 3071 4:=G 0x50630910cb11715d18b1e22102962dc31136141545b4974df5d96236606a16e271f7607e4 f1
lemma bZ:F 26843648000 3071 4:=G 0x50630910cb11715d18b1e22102962dc31735f3973d64134594a34e051f5625a05da6236616a06e271f7607e4823 f1
lemma Le:F 31138633536 3067 8:=a5 (a7 gf jq 596527329 (a8 (B (N X7) (B (N Q4) (B bX (B (N bY) (B (N bZ) U)))))))
lemma cA:F 44722196480 3575 8:=G 0x1a0a00ce11414819e22425229831c3a241649b4e05215625a15e461d6606a36e27217647a1 Le
lemma cB:F 44722196521 3575 9:=a5 (a7 ni 32 32 (a8 (B cA U)))
lemma cC:F 44722199104 3575 9:=G jo cB
lemma Lf:F 47994374912 4087 7:=G ip l4
lemma cD:F 13086278412 3838 6:=a5 (a7 16777215 32 33 (a8 (B (N pA) U)))
lemma cE:F 13089424128 3575 6:=G ll cD
lemma Do:F gp 3575 11:=a5 (a7 ep kb 0x248e19a39a29a6924 (a8 (B (N W9) (B (N Em) (B (N W8) (B (N Nt) (B (N K5) (B (N El) (B bW (B (N Ld) (B cC (B (N Lf) (B cE U)))))))))))))
lemma cG:J fa dw 12 [er]:=c6 ei 32 32 (B Do U)
lemma cH:F mb 3831 9:=G 0x60861061981d42132562952d73173543983d64134554a44e051f5625a15e361f6606a16e27237647a48248a4 Q7
lemma cI:J fa ee 12 [ev,er]:=c6 ei 32 34 (B cH U)
lemma Lg:F 50478379008 3959 10:=G jl Q8
lemma cJ:J fa (I 3959) 12 [em,ev,er]:=c6 ei 32 33 (B Lg U)
lemma Lh:F 50478379008 4023 10:=G jp Q8
lemma cK:J fa eb 12 [et,em,ev,er]:=c6 ei 32 33 (B Lh U)
lemma cL:F 11182080 4087 4:=G 0x160540930d51181571951d42162532972d831039041259861c69c71e7a28228a4 d8
lemma cM:F 170434560 4087 4:=G 0x130540960d51171581991da21c25b29d2de390822 f1
lemma cN:F lc 4087 9:=G jp P6
lemma cO:F 50176125824 4087 10:=G 0x130540950d6117158 Qg
lemma cP:F 6124992 3067 8:=G 0x218e1cd20f2502912d249461a7a0 Gm
lemma cQ:J fe dz 9 []:=e5 [] (show F fe 3067 9 from a5 (a7 en 32 32 (a8 (B cP U))))
lemma cR:J fe dv 9 [ek]:=c6 en 32 33 (B Nh U)
lemma cS:J fe di 9 [em,ek]:=e5 [em,ek] (N Rd)
lemma cT:F 323826880 3963 8:=G 0x904309b0d510f16118b1cf21d2572912e330f35b39a3d441b4604974d551c59c5e262366169e6e27207647a4823 Le
lemma cU:J fe (I 3963) 9 [ex,em,ek]:=c6 en 32 32 (B cT U)
lemma cV:F 51130368 4091 4:=G 0xf04d08e0d01111521951d32142562972d831b35939a3dc41d45e4994da51b55c59d5de61a65b7a17e1 f1
lemma cW:J fe db 9 [ex,et,em,ek]:=c6 en ft 2513152395554 (B Ry (B X1 (B Et (B (N L4) (B (N L8) (B Kz (B cV U)))))))
lemma cX:J fe db 9 [ex,em,ek]:=b7 et cU (b8 cW)
lemma cY:J fe db 9 [em,ek]:=b7 ex cS (b8 cX)
lemma cZ:J fe db 9 [ek]:=b7 em cR (b8 cY)
lemma dB:J fe db 9 []:=b7 ek cQ (b8 cZ)
lemma Li:F fe 4091 9:=h7 dB
lemma Lj:F fe 4087 9:=G mz Li
lemma Lk:F iw 4087 10:=a5 (a7 ej 32 32 (a8 (B Lj U)))
lemma dC:F np 4087 10:=G 0x704808a0c910c14b1991da21c25b29e2dd39041251659861f6606a26e1724763 Lk
set_option maxHeartbeats 0 in
lemma dD:J fa df 12 [ex,et,em,ev,er]:=c6 ei gc 0x218629e78e79259678a78a79e3 (B P4 (B El (B Pl (B (N G0) (B Pk (B Nl (B Ld (B W9 (B Em (B Lf (B W8 (B K5 (B cL (B cM (B cN (B cO (B dC U)))))))))))))))))
lemma dE:J fa df 12 [et,em,ev,er]:=b7 ex cK (b8 dD)
lemma dF:J fa df 12 [em,ev,er]:=b7 et cJ (b8 dE)
lemma dG:J fa df 12 [ev,er]:=b7 em cI (b8 dF)
lemma dH:J fa df 12 [er]:=b7 ev cG (b8 dG)
lemma dI:J fa df 12 []:=b7 er bV (b8 dH)
lemma Ll:F fa 4087 12:=h7 dI
lemma dJ:J fa dw 12 [eu,el]:=e5 [eu,el] (N Ll)
lemma dK:F 187478016 3579 7:=G 0x20440841881ca20a3143563933d541745849a4dc51955b59d5de61b65b69c7a07e2822 r3
lemma Lm:F 11814088704 3579 7:=G 0x20440841881ca20a3143563933d54174584a04e251f5615a35e462165f6a26e0723764 r3
lemma dL:F 46892494848 4091 7:=G fd L7
lemma dM:F 10740080640 4091 4:=G 0xd05008e0cf11115219f1e22202612a32e43133563943d541745861f6616a26e0723764 f1
lemma dN:F 91542 4094 5:=a5 (a7 kg 32 32 (a8 (B G1 U)))
lemma dP:F 715825152 4091 5:=G 0xd05008e0cf1121511991dc21a25b29e2dd3133563943d541845759865b69c7e28228a4 dN
lemma dQ:F 46903767040 3579 10:=a5 (a7 en er 39284517028 (a8 (B (N Y2) (B dK (B Lm (B (N dL) (B (N dM) (B (N dP) U))))))))
lemma Ln:F gg 3579 11:=a5 (a7 ej 32 32 (a8 (B dQ U)))
lemma dR:F np 3579 11:=G jo Ln
lemma dS:J fa dn 12 [ey,eu,el]:=c6 ei 32 32 (B dR U)
lemma dT:J fa dm 12 [ff,ey,eu,el]:=c6 ei 32 33 (B q1I U)
lemma Lo:F 11182080 3583 4:=G 0x180460920cc11e1641961cc21029c2e23133583933d641945f4944e451856259a5e062065f6a46e27247617e18a4 g7
lemma Lp:F 187432960 3583 4:=G 0x405c0960ca11016219c1da21425a28e2e031a3593933dc41a45f4964db55b59b5e161c65d7637a27e3863 f1
lemma Lq:F 11814043648 3583 4:=G 0x40620960ca11015c1a21e021426028e2da32035f3933e24204594964e15615a15db6226636a16df7207607e4863 f1
lemma Lr:F mi 3583 4:=G 0xa0620840d011615c1df20a24d2932d936139041545b49f4e05225615a05da61f6636a16e27207607e4822 d8
lemma Ls:F og 3583 4:=G 0x704709f0cd11315918a1cd2222502962dc3503a041445a4a24df5215605a15db6206626a36df721761824 g7
lemma Lt:F 2928640 3583 4:=G 0x40500960ca11c16218a1cd2132992df31039441a46049659b5e161c7637a2 f1
lemma dU:F 15270937472 3583 6:=G 0x5f0990c711314d1e221c2962d031936139b3dc41545b4e351d5dd61f6606a06e27237617e4 Ed
lemma dV:F 50176125824 3583 9:=G 0x130540950d6117158 pG
lemma dW:F gh 3583 9:=G 0x170510a30cb15d1961d02222dc3143a045a51f5d96a4 P5
lemma dX:F gp 4063 10:=a5 (a7 ep 32 32 (a8 (B Ps U)))
lemma dY:J gp dp 10 []:=e5 [] (N dX)
lemma dZ:J gp dx 10 [el]:=c6 ep 32 32 (B Dn U)
lemma eA:J gp dw 10 [eu,el]:=e5 [eu,el] (Hc (by decide) (Do))
lemma Lu:F od 3579 8:=G 0x1404e0a00ce11a1481971d122325a29d2dd3183523a43d141e45d4d851f5585995d965e6a26dd7e48648a4 Z1
lemma eB:J gp dn 10 [ey,eu,el]:=c6 ep 32 33 (B Lu U)
lemma eC:F lc 4093 9:=G ie P6
lemma eD:F gp 4093 10:=a5 (a7 ep 32 32 (a8 (B eC U)))
lemma eE:J gp dm 10 [ff,ey,eu,el]:=e5 [ff,ey,eu,el] (N eD)
lemma eF:J gp cy 10 [4032,ff,ey,eu,el]:=c6 ep fj 0x925965961861 (B xX (B (N q35) (B (N Rs) (B Ls (B Lr (B Gr (B Q6 (B (N Gw) U))))))))
lemma eG:J gp cy 10 [ff,ey,eu,el]:=b7 4032 eE (b8 eF)
lemma eH:J gp cy 10 [ey,eu,el]:=b7 ff eB (b8 eG)
lemma eI:J gp cy 10 [eu,el]:=b7 ey eA (b8 eH)
lemma eJ:J gp cy 10 [el]:=b7 eu dZ (b8 eI)
lemma eK:J gp cy 10 []:=b7 el dY (b8 eJ)
lemma eL:F gp 3583 10:=h7 eK
lemma eM:F iw 4079 10:=a5 (a7 ej 32 33 (a8 (B K2 U)))
lemma eN:F gg 4063 10:=G fc eM
lemma eO:J gg dp 10 []:=e5 [] (N eN)
lemma eP:F iw 4093 10:=a5 (a7 ej 32 32 (a8 (B Gn U)))
lemma eQ:F gg 4079 10:=G fc eP
lemma eR:J gg dx 10 [el]:=e5 [el] (N eQ)
lemma eS:F gg 4087 10:=G fc Lk
lemma eT:J gg dw 10 [eu,el]:=e5 [eu,el] (N eS)
lemma eU:J gg dn 10 [ey,eu,el]:=e5 [ey,eu,el] (Hc (by decide) (Ln))
lemma eV:J gg dl 10 [ff,ey,eu,el]:=e5 [ff,ey,eu,el] (N Qu)
lemma Lv:F 46903767040 4095 8:=G fc q3z
lemma eW:J gg cy 10 [63,ff,ey,eu,el]:=c6 ej fj 0x865924965965 (B Pz (B Lp (B Lo (B Lt (B (N Y2) (B (N Ee) (B Lq (B (N Lv) U))))))))
lemma eX:J gg cy 10 [ff,ey,eu,el]:=b7 63 eV (b8 eW)
lemma eY:J gg cy 10 [ey,eu,el]:=b7 ff eU (b8 eX)
lemma eZ:J gg cy 10 [eu,el]:=b7 ey eT (b8 eY)
lemma fB:J gg cy 10 [el]:=b7 eu eR (b8 eZ)
lemma fC:J gg cy 10 []:=b7 el eO (b8 fB)
lemma fD:F gg 3583 10:=h7 fC
lemma fE:F np 3583 10:=G jo fD
lemma fF:J ij dd 10 []:=e5 [] (show F ij 4063 10 from a5 (a7 ep 2080 2145 (a8 (B X9 (B Kx U)))))
lemma fG:F 46903767040 4079 9:=G fc Gn
lemma fH:J ij de 10 [el]:=c6 ep 2080 2080 (B (N G0) (B fG U))
lemma fI:J ij df 10 [eu,el]:=c6 ep 2080 2144 (B (N G0) (B K5 U))
lemma fJ:F 16110120960 4091 8:=G ir r4
lemma fK:J ij db 10 [ey,eu,el]:=c6 ep 2080 2144 (B (N G0) (B fJ U))
lemma Lw:F 46892494848 4095 6:=G 0xf0430a10db1091551921d522425e28c2d831035b3a23dc41e45649c4e251f5595995dc61b6616a06e171f7627a27e4823 D8
lemma fL:F 16361779200 4095 8:=G gj q3v
set_option maxHeartbeats 0 in
lemma fM:J ij e7 10 [ff,ey,eu,el]:=c6 ep fj 0x863924921823 (B Y0 (B G0 (B Lv (B Z3 (B Y2 (B P8 (B Lw (B fL U))))))))
lemma fN:J ij e7 10 [ey,eu,el]:=b7 ff fK (b8 fM)
lemma fP:J ij e7 10 [eu,el]:=b7 ey fI (b8 fN)
lemma fQ:J ij e7 10 [el]:=b7 eu fH (b8 fP)
lemma fR:J ij e7 10 []:=b7 el fF (b8 fQ)
lemma fS:F ij 4095 10:=K9 (h7 fR)
lemma Lx:F ic 4063 10:=a5 (a7 ep 2080 2144 (a8 (B La (B Ky U))))
lemma fT:J ic dp 10 []:=e5 [] (N Lx)
lemma fU:J ic dx 10 [el]:=c6 ep 32 32 (B Dn U)
lemma fV:F ic 4091 10:=G lp Lx
lemma fW:J ic dn 10 [eu,el]:=e5 [eu,el] (N fV)
lemma Ly:F nh 3838 9:=a5 (a7 ez fu 0x259658e3924861 (a8 (B Qe (B (N A8) (B (N Fr) (B (N f1) (B (N o7) (B (N D7) (B Qq (B Gh (B Y5 U)))))))))))
lemma fX:F 46892497600 3581 9:=G 0x704808a0c910c14b1991da21c25b29e2dd3904124994da51c55b59e5dd61f6606a26e17247638228a4 Ly
lemma fY:J ic dm 10 [ff,eu,el]:=c6 ep 32 32 (B fX U)
lemma fZ:F 15032386432 3583 4:=G 0x406208a0d011615c1a21e022024e2942da30e3613a03e041545b4a04df5225615a05d962166369f6e27207607a27e4823 f1
lemma gA:F 7722816 4095 5:=a5 (a7 fi 32 32 (a8 (B Z5 U)))
lemma gB:F 44711451200 4095 5:=G jv gA
lemma gC:J ic cy 10 [4032,ff,eu,el]:=c6 ep fu 0x249638e3924925 (B Nd (B (N L5) (B (N K1) (B (N R4) (B (N Y0) (B (N Rp) (B (N Lw) (B fZ (B (N gB) U)))))))))
lemma gD:J ic cy 10 [ff,eu,el]:=b7 4032 fY (b8 gC)
lemma gE:J ic cy 10 [eu,el]:=b7 ff fW (b8 gD)
lemma gF:J ic cy 10 [el]:=b7 eu fU (b8 gE)
lemma gG:J ic cy 10 []:=b7 el fT (b8 gF)
lemma gH:F ic 3583 10:=h7 gG
lemma gI:F nn 4095 5:=G jd i5
set_option maxHeartbeats 0 in
abbrev Kq:=[(47982840576,6),(oa,7),(lz,8),(kq,8),(lc,9),(221565760,7),(mh,5),(9666036288,5),(pa,5),(153354816,5),(174720,5),(238609280,7),(11811205824,6),(184595136,6),(15036112896,6),(44034330624,6),(2929344,6),(11182080,5),(187432960,5),(11814043648,5),(mi,5),(og,5),(2928640,5),(15270937472,7),(50176125824,10),(gh,10),(gp,11),(np,11),(ij,11),(ic,11),(nn,6)]
def Ko:List H:=[⟨3008,0x7ffffff00000000000fff,0x206030300c0c04060800000004000000801633,0x7ffffff000000000009cc,0x206030300c0c04060fffffff040000008019cc,0x206030300c0c04060800000004000000801000,lh,0,lh,0x1040041041040041000001000041041040040041040041⟩,⟨0x2f000,0x3fff8000000000000007ff000,0xc181c0c070301800000e06030820101138e044,0x3fff800000000000000471000,0xc181c0c070301bfff80e060308201011471044,0xc181c0c070301800000e060308201011000044,ml,0,ml,0x1041041041001000000041041041041000000041040040⟩,⟨0xbc0000,0xffffffc000000000000000fff800000,0x302060100000000181030180400402666010008,0xffffffc000000000000000999800000,0x30206010ffffffc181030180400402999810008,0x302060100000000181030180400402000010008,kx,0,kx,0x1041041041001041041041000040041041041041000⟩,⟨0x2f000000,0x1ffff00000000000000000001ff000000000,0xc1c00000380c060e061c06038100fc088020080,0x1ffff0000000000000000000103000000000,0xc1c1ffff380c060e061c0603810103088020080,0xc1c00000380c060e061c0603810000088020080,kz,0,kz,0x41041001040000001000000040040041000040001041⟩,⟨0xbc0000000,0xfffe000000000000000000000ffe00000000000,0x180e0c03038301860181c0e3900900440900,0xfffe0000000000000000000001c600000000000,0xffff80e0c03038301860181c01c700900440900,0x180e0c03038301860181c000100900440900,mq,0,mq,0x1041041041040041040000041001000000041001001041⟩,⟨0x41041040,0x1fe00ff000000000000001ff03e1f00000000f,0x1400240001010080810120a000060322208200c,0x1fe00ff000000000000001ff0381c000000003,0x15fe24ff01010080810120bff0381c222082003,0x1400240001010080810120a0000000222082000,la,0,la,0x41041040001040041001040041000041041041041000⟩,⟨0x82082080,0x1f80000000000000007f000,0x6262c13148544a5320260b04c20824444071211,0x1f80000000000000000e000,0x6262c13148544a533fa60b04c2082444400e211,0x6262c13148544a5320260b04c20824444000211,ky,0,ky,0x41040041041000041041001041041000000000040040⟩,⟨0x104104100,0xfe00000000003fc0000000000fc00000f800000,0x8c0a06128a80044288444111c048009904422,0xfe00000000003fc0000000000e0000006000000,0xfe8c0a06128abfc4428844411e0048006104422,0x8c0a06128a800442884441100048000104422,lk,0,lk,0x1041001041040041000000001000040000001041041041⟩,⟨0x820820800,0x1ff00ffc0003fe07fe0000001e0e00780e00,0x800020200010001010082100800400800,0x1ff00ffc0003fe07fe0000000e0600380600,0x1ff80ffe0203ff07ff0100820e0600380600,0x800020200010001010082000000000000,lu,0,lu,0x1041041001000000000040040000001001000001001001⟩]
set_option maxHeartbeats 0 in
lemma Yf:Ko=i3 fa mt Kq cy:=by decide +kernel
abbrev Zx:=O9 fa mt nr ei fs
abbrev Dj:=m2 ei fs 0x268618618a29679e79e79e69a69a69679e79e7963924966 12 [4032,ff,ey,eu,el] fa Ko
abbrev J1:=Dj.flatMap (fun s=>p4 fa ei fs 11 (true,s))
abbrev I8:=I7 fa mt nr ei fs 11
set_option maxHeartbeats 0 in
lemma Xk:(J1.take 5).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xl:((J1.drop 5).take 7).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xm:((J1.drop 12).take 7).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xn:((J1.drop 19).take 11).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xo:(J1.drop 30).all (I8)=true:=by decide +kernel
lemma Yv:J1.all (I8)=true:=L9 Xk (p5 Xl (p5 Xm (p5 Xn Xo)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:Dj.all (Zx 12)=true:=M3 fa mt nr ei fs 9 Dj (by decide +kernel) Yv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:J fa cy 12 [4032,ff,ey,eu,el]:=Ih Yf (show n6 fa mt nr ei 49818267741164133046315789073076717588113932098920908832 59037566313855931915917027113687715322948434400120031590 12 Kq=true from by decide +kernel) (B (N L5) (B Ec (B Ga (B Rx (B (N Rs) (B (N D8) (B xS (B Gr (B Pz (B Q6 (B Na (B Lb (B (N K1) (B (N R4) (B (N P8) (B (N Y2) (B (N R5) (B Lo (B Lp (B Lq (B Lr (B Ls (B Lt (B dU (B dV (B dW (B eL (B fE (B (N fS) (B gH (B (N gI) U))))))))))))))))))))))))))))))) aE
lemma gK:J fa cy 12 [ff,ey,eu,el]:=b7 4032 dT (b8 gJ)
lemma gL:J fa cy 12 [ey,eu,el]:=b7 ff dS (b8 gK)
lemma gM:J fa cy 12 [eu,el]:=b7 ey dJ (b8 gL)
lemma gN:J fa cy 12 [el]:=b7 eu bU (b8 gM)
lemma gO:J fa cy 12 []:=b7 el bM (b8 gN)
lemma Lz:F fa 3583 12:=h7 gO
lemma gP:J b5 cy 14 cy:=g2 Lz
lemma gQ:F nv 4091 7:=a5 (a7 fi 32 32 (a8 (B Q1 U)))
lemma gR:F 56720624896 4063 7:=G 0x180530970d41151561961d82152532972d432435f3a33e04214624a24e452155f5a35e061e65e69d6de7a47e4823864 gQ
lemma Ma:F 21480161280 3071 4:=G 0x110630850cb11715d18d1df21124d2932d930f3613973d141545b4a14e052355f5a05da6236626a16e071f7607a17e4863 d8
lemma gS:F 57797512512 4063 7:=G 0xc04908b0c810714a19e1db21d25a2992dc3243613a33e041f46249a4d951e55d59c5db62266369f6e1724760 P7
set_option maxHeartbeats 0 in
lemma Mb:F 57811623232 3039 11:=a5 (a7 kr lr 0x239a39a69a69a39218a2 (a8 (B Pa (B (N En) (B (N Oj) (B (N Nb) (B (N Go) (B (N Fl) (B (N Oz) (B (N Y8) (B (N Y9) (B (N Q4) (B (N gR) (B (N Ma) (B (N gS) U)))))))))))))))
lemma gT:J fv (I 3039) 12 []:=e5 [] (show F fv 3039 12 from a5 (a7 ei 32 32 (a8 (B Mb U))))
lemma gU:F fv 4079 12:=a5 (a7 ei 32 32 (a8 (B Gq U)))
lemma gV:J fv ea 12 [el]:=e5 [el] (N gU)
lemma Mc:F ki 3063 9:=G ew G2
lemma gW:J fv eg 12 [eu,el]:=c6 ei 32 34 (B Mc U)
lemma gX:F 664694784 2043 8:=G 0x210618e1cd20f2502922d131a35939b3dc41e45d49459861a71e7a08a4 Gm
lemma gY:F 37581107200 4095 3:=G 0xe0600a00c811415a1921e421a24c2982de35f39f3d241345949f4e152055a5a05db6626a46de7227e3864 r6
lemma gZ:F 40812306432 4091 6:=G 0x150540930d61181571931d42152562972d830f41249559862166069f6e2724763 j5
lemma Md:F ma 2043 10:=a5 (a7 ez fj 0x8e68659658e1 (a8 (B (N xJ) (B (N Ot) (B (N Px) (B (N Fz) (B (N Ov) (B gX (B (N gY) (B (N gZ) U))))))))))
lemma Me:F fb 3067 10:=G gi Md
lemma hC:F 25088062912 3067 11:=a5 (a7 ep 32 32 (a8 (B Me U)))
lemma hE:J fv dz 12 [ey,eu,el]:=c6 ei 32 32 (B hC U)
lemma hH:J fv dq 12 [ff,ey,eu,el]:=c6 ei 32 34 (B Q7 U)
lemma Mf:F 285283392 3071 4:=G 0x1105d0850d710b16318e1da21d25429a2e03593913d341945f4994db51a55a59d5e165c69d7627e2823863 d8
lemma Dp:F 5059776 3071 5:=G 0x110450970dd10b16318f1d721525b2952e13513933d941345f4994dd51655c59b5e265c69d7607e3822863 o7
lemma Dq:F 5592384 3071 5:=G 0x170450910dd10b1631941cb20e25a2e03133573933d941445f4964dd51955c59a5e265d69c7617a27e3822 o7
lemma Dr:F 5858688 3071 5:=G 0x1704508b0dd1111631931d721325928d2df3143513973da4604964dd51955c59a5e265d69c7617a27e3822 o7
lemma hI:F 23997187456 3071 6:=G 0x5f0990c711314d1931e321d24b2972d131936139b3dd41545b4e251c5575dd61f6606a06e37227617e4863 Ed
lemma Mg:F nf 3071 7:=G fh v7
lemma hJ:F nh 4093 8:=a5 (a7 ez iy 9058403 (a8 (B K6 (B (N Hb) (B (N uK) (B (N i5) U))))))
lemma hM:F 58902405120 3071 8:=G 0x1206409e0c611814c1911e321d2582972d730f36139b3de41545d49b4df51955d59b5d96216606a06e471f7637a37e2824 hJ
lemma hO:F 55630049280 4095 8:=G jh Rv
lemma hQ:F fe 4079 9:=a5 (a7 en 32 32 (a8 (B K2 U)))
lemma hV:J fe ea 9 []:=e5 [] (N hQ)
lemma hW:J fe eg 9 [eu]:=e5 [eu] (N Lj)
lemma hZ:J fe dz 9 [ey,eu]:=e5 [ey,eu] (N Li)
lemma iA:J fe dq 9 [ff,ey,eu]:=e5 [ff,ey,eu] (N Gn)
lemma iB:F 6124992 3071 7:=a5 (a7 gf mv 137313 (a8 (B Dr (B Dq (B Dp U)))))
lemma iC:J fe dc 9 [4032,ff,ey,eu]:=c6 en ft 2303772735780 (B Gl (B Mf (B Dr (B Dq (B Dp (B Mg (B iB U)))))))
lemma iD:J fe dc 9 [ff,ey,eu]:=b7 4032 iA (b8 iC)
lemma iE:J fe dc 9 [ey,eu]:=b7 ff hZ (b8 iD)
lemma iF:J fe dc 9 [eu]:=b7 ey hW (b8 iE)
lemma iG:J fe dc 9 []:=b7 eu hV (b8 iF)
lemma iH:F fe 3071 9:=h7 iG
lemma iI:F 937393600 3071 10:=a5 (a7 ep 32 32 (a8 (B iH U)))
set_option maxHeartbeats 0 in
abbrev Kr:=[(ib,10),(ki,9),(323747840,5),(lf,7),(me,7),(57811402752,8),(23622321536,5),(21480161280,5),(21480080640,5),(fk,10),(18258068544,5),(nz,5),(pe,6),(nx,6),(nt,6),(56706993408,6),(289670208,5),(285283392,5),(5059776,6),(5592384,6),(5858688,6),(23997187456,7),(nf,8),(58902405120,9),(55630049280,9),(937393600,11)]
def Kp:List H:=[⟨3520,0x1ffffff000000000007ff,0x41818301818101818200000004000001000b33,0x1ffffff000000000004cc,0x418183018181018183ffffff04000001000ccc,0x41818301818101818200000004000001000800,lw,0,lw,0x40000041041041041000041001001001000041⟩,⟨0x37000,0xfffffe00000000000000fff800,0x82060406060200000003030108201002663004,0xfffffe0000000000000099c800,0x820604060602fffffe0303010820100299c804,0x82060406060200000003030108201002000004,mw,0,mw,0x41041001041040001041040040040001040041⟩,⟨0xdc0000,0xffffff00000000000000000fff000000,0x30418080000000606040c0c020040266c004008,0xffffff00000000000000000993000000,0x3041808ffffff0606040c0c0200402993004008,0x30418080000000606040c0c0200402000004008,ol,0,ol,0x41041041041001000041001041040040001040⟩,⟨0x37000000,0x7fff000000000000000000001ff000000000,0xc38000038180c38181870301c100fc090088040,0x7fff00000000000000000000103000000000,0xc387fff38180c38181870301c10103090088040,0xc38000038180c38181870301c10000090088040,mx,0,mx,0x41041040000041040001000040000040041001⟩,⟨0xdc0000000,0xfff8000000000000000000000ffe00000000000,0x6070c06070c0606180c0e0e3900900910480,0xfff80000000000000000000001c600000000000,0xfffe070c06070c0606180c0e01c700900910480,0x6070c06070c0606180c0e000100900910480,lv,0,lv,0x1040040000000041040041041041041040041⟩,⟨0x41041040,0x3f807f0000000000000000ff03e1f00000000f,0x1800a000202020202040505000060322422100c,0x3f807f0000000000000000ff0381c000000003,0x1bf8a7f0202020202040505ff0381c224221003,0x1800a0002020202020405050000000224221000,mm,0,mm,0x41001000041041000041041040000041041041⟩,⟨0x82082080,0x7e0000000000000001f800,0x64cb09948a8954cac809858262082444801c911,0x7e00000000000000003000,0x64cb09948a8954cacfe98582620824448003111,0x64cb09948a8954cac8098582620824448000111,na,0,na,0x41041041001000001040000040001000001000⟩,⟨0x104104100,0xfc0000000007f000000000000fc00001f000000,0x13050615150011110a2222091c048013442222,0xfc0000000007f000000000000e000000c000000,0xfd3050615157f11110a222209e004800c442222,0x13050615150011110a22220900048000442222,lx,0,lx,0x40041041040000041001000041041041040041⟩,⟨0x820820800,0x7f80ff8000ff8001ff0000001e0e00e00700,0x4000404000404000808082100800800400,0x7f80ff8000ff8001ff0000000e0600600300,0x7fc0ffc040ffc041ff8080820e0600600300,0x4000404000404000808082000000000000,mo,0,mo,0x41040000000000040000000000000040000001⟩]
set_option maxHeartbeats 0 in
lemma Yg:Kp=i3 fv mr Kr dc:=by decide +kernel
abbrev Zy:=O9 fv mr nk ei gb
abbrev Dk:=m2 ei gb 0x8638e49669a69e79a69a69e78a79e79259678e2 12 [4032,ff,ey,eu,el] fv Kp
abbrev J2:=Dk.flatMap (fun s=>p4 fv ei gb 11 (true,s))
abbrev I9:=I7 fv mr nk ei gb 11
set_option maxHeartbeats 0 in
def rssProofXp:PLift ((J2.take 3).all (I9)=true):=⟨by decide +kernel⟩
lemma Xp:(J2.take 3).all (I9)=true:=rssProofXp.down
set_option maxHeartbeats 0 in
lemma Xq:((J2.drop 3).take 5).all (I9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xr:((J2.drop 8).take 10).all (I9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xs:((J2.drop 18).take 7).all (I9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xt:(J2.drop 25).all (I9)=true:=by decide +kernel
lemma Yw:J2.all (I9)=true:=L9 Xp (p5 Xq (p5 Xr (p5 Xs Xt)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:Dk.all (Zy 12)=true:=M3 fv mr nk ei gb 9 Dk (by decide +kernel) Yw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:J fv dc 12 [4032,ff,ey,eu,el]:=Ih Yg (show n6 fv mr nk ei 46396877375584219625513804213215333957331191840 47892094862843360357186962822552737966770780386 12 Kr=true from by decide +kernel) (B uI (B Nu (B Ep (B Rg (B X7 (B Go (B Ol (B Ma (B Y8 (B Fm (B Y9 (B Q4 (B (N L4) (B (N X6) (B (N Fd) (B (N uM) (B Gl (B Mf (B Dp (B Dq (B Dr (B hI (B Mg (B hM (B (N hO) (B iI U)))))))))))))))))))))))))) aG
lemma iK:J fv dc 12 [ff,ey,eu,el]:=b7 4032 hH (b8 iJ)
lemma iL:J fv dc 12 [ey,eu,el]:=b7 ff hE (b8 iK)
lemma iM:J fv dc 12 [eu,el]:=b7 ey gW (b8 iL)
lemma iN:J fv dc 12 [el]:=b7 eu gV (b8 iM)
lemma iO:J fv dc 12 []:=b7 el gT (b8 iN)
lemma iP:F fv 3071 12:=h7 iO
lemma iQ:J b5 dc 14 dc:=g2 iP
lemma iR:J b5 df 14 df:=g2 Ll
lemma iS:J b5 dd 14 dd:=g2 Dm
lemma iT:F 11814088715 3967 8:=G jg r4
lemma iU:F 11814089408 3967 8:=G 0x2104f0950c911515b19f1cd21325f2a12d93203943e041445a4a24e051655f5a25dc6236606a26e171f75f7a4863 r4
lemma iV:F ob 3967 8:=G fy r4
lemma iW:F 15036113792 3967 8:=G 0x1f04d0870d311f1591a11cf2552a12db3203d442045a4a25a25dc6236606a16e271f75f7a4 r4
lemma iX:F 11814043659 4095 4:=G 0x8419f1e02222612a32e431f3603a13e242346451661f6606a26e1723764 n1
lemma Ds:F 62277263418 4063 5:=a5 <| d4 gf
lemma iY:F 11814044363 3967 5:=G 0xd0530990df10d14718f1d521b2612992db31035639c3e241f46149f4d751d5635a25d962166169e6e47247a37e2 Ds
lemma iZ:F 15036056462 3967 5:=G 0xf04909b0e111b15518d1cd21925f28f2d331035f39c3e24214564a14dc51d56359b5db62366169e6e47e2 Ds
lemma jA:F 7518028231 3967 5:=G 0xd0530990c710d15f1901d621c2902e230f35539b3dc4194614994d751d55c59b5e362166369e6e271f7647e4823 Ds
lemma jB:F 16110060495 3967 8:=a5 (a7 en fj 0x8a28a38e18e3 (a8 (B (N Of) (B (N My) (B (N Ev) (B (N n1) (B (N iX) (B iY (B iZ (B jA U))))))))))
lemma Dt:F 16110121935 3967 11:=a5 (a7 ej fj 0x8a28a28a48a2 (a8 (B X4 (B Gk (B (N Ev) (B iT (B iU (B iV (B iW (B jB U))))))))))
lemma jC:J b5 dt 14 dt:=g2 Dt
lemma jD:F oe 3807 7:=G gj F9
lemma jE:F nn 3807 7:=G 0x60460840c61061981d32162542952d732435f3a23e042146349e4d951c55a59b5dd6236646a06df7227617a07e28238638a4 Fj
lemma jF:F 39738149184 3807 7:=G 0x860c610619f1e02242612a22e33923d241251855859869e6de71e823864 F9
lemma jG:F 48330362880 3807 8:=G it X8
lemma Mh:F lc 3807 10:=a5 (a7 en iy 8792226 (a8 (B jD (B jE (B jF (B jG U))))))
lemma jH:F fg 3807 10:=G ie Mh
lemma jI:J fm ef 11 []:=e5 [] (show F fm 3807 11 from a5 (a7 ej 32 32 (a8 (B jH U))))
lemma Mi:F ki 3831 9:=G 0x50851971d42132562952d831d35a3993dc41b45e4a34e051f5625a15e461b69d Q7
lemma jJ:J fm ee 11 [el]:=c6 ej 32 33 (B Mi U)
lemma jK:F oc 3579 7:=G 0x20441941d62152532972d83163533953d44174584a04e252155f5a35e46206626a16df7237647a27e2 r3
lemma Mj:F gh 3579 10:=a5 (a7 en iy 9050210 (a8 (B Lm (B Lu (B (N r4) (B jK U))))))
lemma Mk:F gh 3835 10:=G gj Mj
lemma jL:J fm dv 11 [ey,el]:=c6 ej 32 32 (B Mk U)
lemma jM:J fm dk 11 [ff,ey,el]:=c6 ej 32 32 (B Q8 U)
lemma jN:F 30064885760 3839 4:=G 0x304f0a10c911515b1891d02222962dc3153513a33d641745d4a14d551f5625a15d96236616a06e271f7617a0824 f1
lemma jO:F 23622410240 3839 4:=G im v5
lemma jP:F 5857280 3839 4:=G 0x170450910cb11d1631951d120f24f29b2e13133573933d541945f4944dd51755959a5e065b6dd7627a07e3823863 g7
lemma jQ:F mi 3839 4:=G 0x210490cf11515b19f1df22124d2932d932236241645c4a04df52156259f5da6236606a16e271f75f7a47e3 d8
lemma jR:F 23622321536 3839 4:=G 0x30490a10cf11515b18922024e2942da3153543a33d141745d4a14e051f55f5a15d96236606a26e171f7617a2824 f1
lemma jS:F og 3839 4:=G 0x1f05f0870cd1131591a11e124f2952db32035f3a13df41445a4a24e052155f59f5dc6236626a16e071f75f7a47e3 g7
lemma jT:F 15032386432 3839 4:=G 0x30490a10cf11515b18922024e2942da30f3a241645c4a14e051f5625a15d961f6606a36e27217617a3824 f1
lemma jU:F 15032442880 3839 4:=G 0x304f0a10c911515b1891d02222962dc30f3a041445a4a14e051f5625a15d961f6606a36e27217617a3824 f1
lemma jV:F 1835456 3839 4:=G 0x30490950cf11b16118921424e29a2e03153543933d541945f51659c5e261b69c7637a1822 f1
lemma jW:F 32212379520 3839 8:=G 0x1106308b0c511715d18e1e02202632942da30f3613a03d441545b4944e25235575dc62065f6a16e37227607a17e4 A7
lemma jX:F mf 4027 7:=G lq Q5
lemma jY:J jm di 9 []:=e5 [] (show F jm 4027 9 from a5 (a7 jk 32 33 (a8 (B jX U))))
lemma jZ:F 31138633536 3999 8:=G fx X8
lemma kA:J jm dj 9 [ff]:=c6 jk 32 32 (B jZ U)
lemma kB:F md 4029 8:=G lq Q0
lemma kC:J jm dh 9 [ff,el]:=c6 jk 32 32 (B kB U)
lemma kD:F 11811205120 4031 4:=G 0x4d09f0c71131591d02222962dc3a041445a49f4e05215625a15db61f6606a36e2721761824 f1
lemma kE:J jm cz 9 [4032,ff,el]:=c6 jk ft 2511021164836 (B Rm (B Nv (B Ey (B oX (B (N Z6) (B Nz (B kD U)))))))
lemma kF:J jm cz 9 [ff,el]:=b7 4032 kC (b8 kE)
lemma kG:J jm cz 9 [ff]:=b7 el kA (b8 kF)
lemma kH:J jm cz 9 []:=b7 ff jY (b8 kG)
lemma kI:F jm 4031 9:=h7 kH
lemma kJ:F 33294249984 3839 9:=G ew kI
lemma kK:F gh 3839 9:=G 0x1705108b0e315d1951cf2612db3143e045a55f5d96e4 P5
lemma kL:F fg 3999 10:=G jp Mh
lemma kM:J fg dj 9 []:=e5 [] (Hc (by decide) (kL))
lemma kN:J fg eb 9 [el]:=e5 [el] (N Np)
lemma kO:J fg dh 9 [ey,el]:=e5 [ey,el] (N P6)
lemma kP:F od 4027 8:=G 0x804e0940ce11a16018b1d121725a29d2e33233523983e041e4644974d855859b5e161d6636de75f7a3864 Z1
lemma kQ:J fg di 9 [4032,ey,el]:=c6 en 32 32 (B kP U)
lemma kR:F mh 4031 4:=G 0x210430950c910f15b19f1e121325f28d2d93203553943e141545a4a24e251655f5a15dc6236626a16e071f75f7a47e1863 g7
lemma kS:F 26850201600 4031 6:=G iv j1
lemma kT:J fg cz 9 [4032,ff,ey,el]:=c6 en ft 2375696660772 (B Ez (B Nw (B (N y4) (B (N R1) (B (N R3) (B kR (B kS U)))))))
lemma kU:J fg cz 9 [4032,ey,el]:=b7 ff kQ (b8 kT)
lemma kV:J fg cz 9 [ey,el]:=b7 4032 kO (b8 kU)
lemma kW:J fg cz 9 [el]:=b7 ey kN (b8 kV)
lemma kX:J fg cz 9 []:=b7 el kM (b8 kW)
lemma kY:F fg 4031 9:=h7 kX
lemma kZ:F fg 3839 9:=G ew kY
set_option maxHeartbeats 0 in
lemma lA:J fm dg 11 [4032,ff,ey,el]:=c6 ej fp 0x8618629a69a69a69a69a5965921 (B X3 (B pH (B (N L6) (B (N W5) (B (N y4) (B jN (B jO (B jP (B jQ (B jR (B jS (B jT (B jU (B jV (B jW (B kJ (B kK (B kZ U))))))))))))))))))
lemma lB:J fm dg 11 [ff,ey,el]:=b7 4032 jM (b8 lA)
lemma lC:J fm dg 11 [ey,el]:=b7 ff jL (b8 lB)
lemma lD:J fm dg 11 [el]:=b7 ey jJ (b8 lC)
lemma lE:J fm dg 11 []:=b7 el jI (b8 lD)
lemma lF:F fm 3839 11:=h7 lE
lemma lG:J b5 dg 14 dg:=g2 lF
lemma lH:F 721596459 2047 7:=G 0x1204c09e0d810616418f1c921b25529e2e131035539c3d64184624964dc5195a25df65b7217608a4 l4
lemma lI:F 47244823340 3838 8:=G ka D5
lemma lJ:F 44034333248 4029 8:=G 0x704808a0c910c14b39041251659861f6606a26e1724763 D5
lemma lK:F 26850203200 4029 8:=G jn D5
lemma lL:F 426088000 4029 8:=G kf D5
lemma lM:F 62159822400 4029 9:=G 0xc04808b0ca1091473243603a33e242145f49851761e69d Y4
lemma lN:F 53448281152 4031 7:=G 0x180640860d211e14c1941e022424e29a2e031335f3983d34194544954e152055859b5e461b66369e6de7637a47e2 Q2
lemma lO:F 62174764608 4029 11:=a5 (a7 kr fu 9999133268928934 (a8 (B (N Fo) (B (N Rc) (B (N Ez) (B (N Fn) (B lJ (B lK (B lL (B lM (B (N lN) U)))))))))))
lemma lP:F 62174761017 4030 11:=G jo lO
lemma lQ:J b5 dr 14 dr:=g2 lP
lemma lR:J b5 dh 14 dh:=g2 q1N
lemma lS:J b5 di 14 di:=g2 (N Gp)
lemma lT:J b5 eb 14 eb:=g2 Lh
lemma lU:J b5 (I 4015) 14 (I 4015):=g2 (N Gp)
lemma lV:J b5 dj 14 dj:=g2 Kw
lemma lW:J b5 du 14 du:=g2 (N Dt)
lemma lX:J b5 ec 14 ec:=g2 q1M
lemma lY:J b5 (I 3963) 14 (I 3963):=g2 (N Dt)
lemma lZ:J b5 (I 3959) 14 (I 3959):=g2 Lg
lemma mA:J b5 (I 3951) 14 (I 3951):=g2 Rl
lemma mB:J b5 (I 3935) 14 (I 3935):=g2 Kv
lemma mC:F 469878556 3838 6:=G 0x504518b1cb31d35939b3dc41a45e4974d761a65d7a37e3 Gi
lemma mD:F 30064887580 3838 8:=G 0x30430841951d32162542972d830f34f3904964d562165f6a26e07237647a27e1 D5
lemma mE:F 56706993460 3838 8:=G ii D5
lemma mF:F 65431392060 3838 11:=a5 (a7 ep jq 579487906 (a8 (B Qo (B lI (B mC (B mD (B mE U)))))))
lemma mG:J b5 ed 14 ed:=g2 mF
lemma mH:J b5 dk 14 dk:=g2 Q8
lemma mI:J b5 dv 14 dv:=g2 Mk
lemma mJ:J b5 ee 14 ee:=g2 Mi
lemma mK:J b5 (I 3823) 14 (I 3823):=g2 Rk
lemma mL:J b5 ef 14 ef:=g2 Ku
lemma mM:F 153391113 3582 5:=G 0x40841961d42132552972d831039049c4da51955b59d5de7a2822 Qr
lemma mN:F nq 3582 9:=G fd Ly
lemma mO:F 187478027 4094 7:=G 0x841991da21c25b29d2de390516822 v7
lemma mP:F 221512525 3838 7:=G 0x30840c518f1ce21025128d2d231b35a39c3dd41945e49d4da51955b59c5de6216606a26e371f7647a1822863 K8
lemma Ml:F 251720655 3838 8:=a5 (a7 en jq 613554339 (a8 (B (N f1) (B (N D7) (B Gi (B Gh (B Y5 U)))))))
lemma mQ:F 255652815 3838 10:=a5 (a7 ep fj 0x8629249658a2 (a8 (B (N Ej) (B (N v7) (B (N W6) (B (N Fq) (B Qs (B (N Rw) (B mP (B Ml U))))))))))
lemma mR:F 16361779215 3582 10:=G gj mQ
lemma mS:F 14180155405 3582 7:=G 0x40c518a24b31c35a39b3dd41945e4a24e052156359f5e461d6dd7a3863 K8
lemma mT:F 44722028585 3582 7:=G 0x40860c610618a20c24c28c3223603a43e141f46349c4da51e55b5995dd6216606a36e472275f7a38228638a4 K8
lemma mU:F 13962051597 3583 5:=G 0x150490a10e110f15b1961ca2222612902dc3143613a03e242145a4d651f55f59f5d961f6626a36e0721761824863 Eb
lemma mV:F 153354249 3583 4:=G 0x1605c08a0d01101621941da21a24e29c2e03133593943d341645f4954db51a55b5995e165d69c7637a17e3823863 d8
lemma mW:F 9666035721 3583 4:=G 0x1606208a0d011015c1941e022024e2a22da31335f3943d34164594954e152056159f5db61f6636a26e17207607a27e4823 d8
lemma mX:F 49085153325 3582 9:=a5 (a7 0x7fffffffffffff fj 0x9248e1865963 (a8 (B (N F8) (B Qm (B Qn (B mS (B mT (B (N mU) (B (N mV) (B (N mW) U))))))))))
lemma mY:F 51266715695 3582 10:=a5 (a7 ep 32 32 (a8 (B mX U)))
lemma mZ:F 369188886 4094 5:=a5 (a7 kg 32 32 (a8 (B G1 U)))
lemma nA:F 11814043659 3583 5:=G 0xa0620960d011015c1891e121524f2962db31535f3933d54134594964e35175dd6216606a36df7227607a37e4822 mZ
lemma nB:F 16357847055 3582 8:=G kt Ml
lemma nC:F 698613801 3583 5:=G 0x1804c09e0c61121641961ca21c2642902e231436439a3e24244604d65195585985df65c6de71e7617e28a4 Eb
set_option maxHeartbeats 0 in
abbrev Ks:=[(49073541165,10),(45801971754,8),(10737459210,5),(167813130,5),(172074,5),(47982837804,6),(47244820524,6),(44023582761,6),(44034330665,8),(153391113,6),(nq,10),(187478027,8),(16361779215,11),(51266715695,11),(11814043659,6),(16357847055,9),(698613801,6)]
abbrev Zv:=i3 kc mu Ks dl
abbrev Zz:=O9 kc mu ns ei gc
abbrev Dl:=m2 ei gc 0x268e68619229a49a69a79e7922 12 [] kc Zv
abbrev Di:=Dl.flatMap (fun s=>p4 kc ei gc 11 (true,s))
abbrev Ct:=I7 kc mu ns ei gc 11
set_option maxHeartbeats 0 in
lemma Xu:(Di.take 19).all (Ct)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xv:(Di.drop 19).all (Ct)=true:=by decide +kernel
lemma Yx:Di.all (Ct)=true:=L9 Xu Xv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:Dl.all (Zz 12)=true:=M3 kc mu ns ei gc 9 Dl (by decide +kernel) Yx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nE:F kc 3582 12:=Uf (show n6 kc mu ns ei 2575544076654180371294889052192 3054743235987689915895248746786 12 Ks=true from by decide +kernel) (B Gj (B Qf (B (N Ef) (B (N Gg) (B (N P2) (B (N F8) (B (N W7) (B (N Y6) (B (N Qb) (B mM (B mN (B (N mO) (B mR (B mY (B (N nA) (B nB (B (N nC) U))))))))))))))))) aH
lemma nF:J b5 dl 14 dl:=g2 nE
lemma nG:J b5 dm 14 dm:=g2 Ra
lemma nH:J b5 dn 14 dn:=g2 Mj
lemma nI:J b5 dw 14 dw:=g2 Do
lemma nJ:J b5 dx 14 dx:=g2 (N Lz)
lemma nL:J b5 dp 14 dp:=g2 (N Dm)
lemma nM:J b5 dq 14 dq:=g2 G2
lemma nN:J b5 dz 14 dz:=g2 Me
lemma nO:J b5 eg 14 eg:=g2 Mc
lemma nP:J b5 ea 14 ea:=g2 (N Gq)
lemma nQ:J b5 (I 3039) 14 (I 3039):=g2 Mb
lemma nR:F 40802344998 2046 6:=G 0x90470880cc10a14b1881c924b28c3153533943d84164574944d555759862165f6a06e47227637a07e18638a4 D4
lemma nS:F 42530402343 2047 9:=G 0xc04a0880cb1091471cb20a3243623a03e342145f4984d651655761e65c69c6dd7e3822 Fp
lemma nT:F 51254587439 2046 11:=a5 (a7 ej my 0x8649659a69a3861 (a8 (B Qv (B Y4 (B (N lH) (B (N Qi) (B (N P2) (B (N Eg) (B (N F8) (B (N Qh) (B nR (B (N nS) U))))))))))))
lemma nU:F 68702957631 2046 12:=a5 (a7 0xffffffffffffffffffffffffffffffffffff 32 32 (a8 (B nT U)))
lemma nV:J b5 eh 14 eh:=g2 nU
lemma nW:J b5 (I 2045) 14 (I 2045):=g2 q1F
lemma nX:J b5 (I 2043) 14 (I 2043):=g2 Md
lemma nY:J b5 (I 2039) 14 (I 2039):=g2 Lc
lemma nZ:J b5 (I 2031) 14 (I 2031):=g2 Rf
lemma oA:J b5 (I 2015) 14 (I 2015):=g2 Ro
abbrev Ws:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:n6 b5 e9 kh eo 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:(m2 eo 0 0 14 [] b5 (i3 b5 e9 [] e7)).all (fun s=>Ws.any (fun m=>s.ws.map H.tt==I m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:T6 b5 14:=Vm Ww It Vj (V oA (V nZ (V nY (V nX (V nW (V nV (V Yb (V nQ (V nP (V nO (V nN (V nM (V q1x (V iQ (V nL (V nJ (V nI (V nH (V nG (V nF (V gP (V mL (V mK (V mJ (V mI (V mH (V mG (V lG (V mB (V mA (V lZ (V lY (V lX (V lW (V jC (V lV (V lU (V lT (V lS (V lR (V lQ (V q1A (V iS (V q2E (V iR (V q1D (V Yc (V q1g (V Yd q3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev U0:List (Nat×Nat):=[]
abbrev B8:Nat:=ke
lemma Ja:B8≠0/\B8≠b5:=by decide +kernel
lemma Up:v6 (Kc.map (fun p=>(B8:ℕ).testBit (6*p.1.val+p.2.val)))=B8:=by decide +kernel
lemma Wd:j9 U0 b5=b5:=by decide +kernel
lemma Vh:j9 U0 B8=e9&&&b5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:(L0 b5).image (j9 U0)=L0 b5:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Cm g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5938294397:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g9 b5 (L0 b5) (f6 z8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Wx i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f6 z8 i=0
      . exact Or.inl hx0
      . by_cases hx1:f6 z8 i=b5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Vx Kf (Nat.le_of_not_lt h))
 have hfin:f6 (O7 C.gates z8) C.output=B8:=by
  rw [← Up,f6,Wf,List.map_map]
  congr 1;unfold z8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H7 (nu2:=1) (Wg B8 C.gates hF Ja.1 Ja.2 12 z8 (L0 b5) Kf Yh hinv C.output hfin) hs (by rw [Sk];exact hN)
 have moved:=Hu U0 b5 B8 14 1 (L0 b5) hb
 rw [Wd,Vh,Vg] at moved
 exact Vp moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aB (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5938294397:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124790__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Co:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,8]⟩,⟨.or,[1,6]⟩,⟨.or,[4,13]⟩,⟨.and,[4,11]⟩,⟨.or,[2,15]⟩,⟨.or,[12,13]⟩,⟨.or,[7,16]⟩,⟨.or,[0,17]⟩,⟨.and,[12,14]⟩,⟨.or,[9,19]⟩,⟨.and,[18,21]⟩,⟨.or,[20,22]⟩,⟨.or,[16,19]⟩,⟨.not,[23]⟩,⟨.and,[24,25]⟩],26⟩
theorem Zw:PEqualNP.MetaComplexity.FanInTwo Co:=by
 intro g hg
 simp only [Co,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124790__k15_aux
open PEqualNP.Outside.V_meta_124790__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124790__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5938294397 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5938294397 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Co, Zw, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => aB C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
