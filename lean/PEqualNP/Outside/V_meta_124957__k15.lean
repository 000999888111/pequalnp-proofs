import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Root extension and cut bank adapted from grayboywilliams and bose317. Duplicate-line transport follows bose317 (PR 172871) and Golubian (PR 167767).
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.V_meta_124957__k15_aux
open Bool renaming rec → AA, true → AB, false → AC, false_and → BD, and_eq_true → BJ, or_eq_false_iff → BM, toNat_true → BN, or_false → CC, and_true → CD, and_self → CE
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BC, and_zero → BS, le_succ_of_le → BY, zero_or → BZ, xor_assoc → CB, mul → CF, beq_refl → CG, pow → CH
open List renaming append_nil → AE, rec → AF, range → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, getD_cons_zero → AZ, getD_cons_succ → BA, append_of_mem → BB, any_eq_false → BE, contains_iff_mem → BF, getElem?_eq_none → BG, mem_append_right → BH, reverse_nil → BK, perm_middle → BL, toFinset_cons → BU, mem_singleton → BV, mem_toFinset → BW, getElem?_map → CA
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BO, notMem_empty → BP, empty_subset → BQ, image_insert → BR, insert_comm → BT, mem_filter → BX
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
lemma ac:(AC=AB)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=AB)=(a=AB\/b=AB):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=AB)↔(a=AB/\b=AB):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=AB)=(a=AB/\b=AB):=BJ a b
lemma ag:(!AB)=AC:=rfl
lemma ah:(!AC)=AB:=rfl
lemma ai(b:Bool):(AB&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(AB||b)=AB:=Bool.true_or b
lemma ak(b:Bool):(AC||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aq(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ar{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma au{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=BW
lemma aw{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aF{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma aN{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma ba{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=BX
lemma bb{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bc(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bd(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma be(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bf(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bg{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bh(b:Bool):(b&&AC)=AC:=Bool.and_false b
lemma bj{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bk{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AB)↔∀x∈l,p x=AB:=List.all_eq_true
lemma bl{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AB↔a∈l:=BF
lemma bm{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bn{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bo{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bp{α:Type*}{l:List α}{p:α->Bool}:l.any p=AB↔∃x∈l,p x=AB:=List.any_eq_true
lemma bq{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma br{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bs{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AB:=List.mem_filter
lemma bt{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bu{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bv{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bw{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma bx{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma bz{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma bL{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma bR{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma ca(b:Bool):((!b)=AB)=(b=AC):=Bool.not_eq_true' b
lemma cb{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cc(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cd(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma ce(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cf(i:ℕ):(0:ℕ).testBit i=AC:=Nat.zero_testBit i
lemma cg{α:Type*}(l:List α):[]++l=l:=rfl
lemma ch{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma ci{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma cj(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ck{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cl{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cm{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cn{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma co{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cp{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cq{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma cr{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma cs{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma ct{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cu{b:Bool}:b=AC↔b≠AB:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ab α) (uop:α->ab α) (goal:α)
def m2:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>m2 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,m2 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,m2 k (nu - 1) (insert z av))
def o5:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>o5 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,o5 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,o5 u (un - 1) (insert z d) av)
def Al (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q6 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,Al bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q6 bop uop AC s z s'/\i9 nu zs s') \/
   (0 < nu/\q6 bop uop AB s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma J3 {k e d:ℕ} {o:ab α} (h:m2 bop uop goal k e o) (g:e<=d):m2 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma N6 {k n c nu2:ℕ} {f:ab α} (h:m2 bop uop goal k c f) (e:k<=n) (d:c<=nu2):m2 bop uop goal n nu2 f:=by
 have i:m2 bop uop goal k nu2 f:=J3 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma J4 {k nu:ℕ} {f e:ab α} (h:m2 bop uop goal k nu f) (c:f ⊆ e):m2 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bw z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bw z c)⟩)
lemma Da {u un:ℕ} {d j i:ab α} (h:o5 bop uop u un d j) (f:i ⊆ j):o5 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Kt {u un m f:ℕ} {d r:ab α} (p:o5 bop uop u un d r) (s:m2 bop uop goal m f r):m2 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using J3 (J4 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Kc {u un:ℕ} {c d:ab α} (h:o5 bop uop u un c d):o5 bop uop (u+1) un c d:=inl h
lemma Kg {u un:ℕ} {d g:ab α} (h:o5 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):o5 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bw z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Kh {u un:ℕ} {d m:ab α} (h:o5 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):o5 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bw z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Jw {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:o5 bop uop u un h s) (p:q6 bop uop e s z m):o5 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ ch;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using Da (Kg o l q j i) (bw z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using Da (Kh o l i) (bw z d)
lemma Jx {d c:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal d g s) (i:d<=c):i9 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Kp {k nu:ℕ} {l:ab α} (h:m2 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,i9 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BY d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BY d,t,sub,g⟩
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
      simpa[c,BO f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BY d,t,sub,Jx g (by omega)⟩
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
      simpa[c,BO f] using g
lemma Jp {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):m2 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cs goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ ch);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,J4 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ ch);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,J4 m e⟩)
lemma u8 {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a,b}:ab α) c;have o:=ck a {b};simp only[bv] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a}:ab α) c;simp only[bv,aF] at m ⊢;omega
lemma gS (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma gT (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:i9 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Dg (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=u8 f;rw[bm e] at l;have o:=bx ({a,b}:ab α) c;have h1:=ck a {b};simp only[bv] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases aN.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=u8 f;rw[bm e] at l;have o:=bx ({a}:ab α) c;simp only[bv,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def T2 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,Al bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n7:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (T2 bop uop AC ls s z s'/\n7 nu z zs s') \/
   (0 < nu/\T2 bop uop AB ls s z s'/\n7 (nu - 1) z zs s')
variable {bop uop goal}
lemma q2 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:n7 bop uop goal nu p j s):i9 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma gZ {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:n7 bop uop goal nu m i s) (l:s.card=i.length+1):n7 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=u8 (q2 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bx ({a,b}:ab ℕ) c;have h1:=ck a {b};simp only[bv] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=u8 (q2 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bx ({a}:ab ℕ) c;rw[j] at l;simp only[bv,aF] at t l;omega
lemma iS {o m:aa} {s0 s1 i7:ab ℕ} {c j:ℕ} (h1:q6 bop uop o s0 c s1) (h2:q6 bop uop m s1 j i7) (b2:¬ T2 bop uop m c s1 j i7):(∃ d2 ⊆ s0,q6 bop uop o d2 c i7)\/(j < c/\∃ sm,q6 bop uop m s0 j sm/\q6 bop uop o sm c i7):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bz _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cn (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bz _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BO z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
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
   . rw[l,d];exact AN ch
   . intro t;exact i (l ▸ (AN (d ▸ ch)) t)
   . ext x;simp only[AX,aN];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BT]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases aN.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ ch)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BT]
def O5:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\O5 xs ys)
 | _,_=>False
lemma gY (c:W ℕ) {e d:W ℕ} (h:O5 e d):O5 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma jH:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ O5 m h:=by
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
def w6 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q6 bop uop AC s0 z sm/\w6 bop uop un zs sm s) \/
   (0 < un/\q6 bop uop AB s0 z sm/\w6 bop uop (un - 1) zs sm s)
lemma hW {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:w6 bop uop d p f l) (s:w6 bop uop e q l j):w6 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma iT {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:w6 bop uop un p f e) (g:q6 bop uop c e z d):w6 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply hW h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma gK {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:w6 bop uop d p f j) (r:i9 bop uop goal e q j):i9 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma gV {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:w6 bop uop un p r s):o5 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   o5 bop uop u d f o->w6 bop uop c p o l ->
   o5 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Jw q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Jw q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma gO:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),w6 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\w6 bop uop c L e d/\q6 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cg] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AC,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AB,0,e,by simp only[BN];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma hQ {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ i9 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,i9 bop uop goal o ys l3)->¬ O5 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->w6 bop uop h m s0 s->i9 bop uop goal f l s->n7 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    q6 bop uop p s z2 c ->
    i9 bop uop goal i l c ->
    T2 bop uop p (m.getLastD 0) s z2 c /\
    n7 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:T2 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,i7,hz,hs,s1⟩;exact ⟨A,m0,i7,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      gO d.reverse h z1 s0 s (hp ▸ b0)
     rcases iS o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:o5 bop uop d.reverse.length e1 d3 l3 :=
        Da (gV p0 a0) e4
       have a2:i9 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BN];omega,q,by simpa using e⟩⟩
       have l1:m2 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Jp a2
       have h0:m2 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        J3 (Kt k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Kp h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:i9 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:i9 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BN];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BN];omega,d1,by simpa using h1⟩⟩
       have e3:i9 bop uop goal o ys s0 :=
        Jx (gK a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:O5 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact gY d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':w6 bop uop (h+p.toNat) (m++[z2]) s0 c:=iT b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AC f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AB (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma Kq {k nu:ℕ} {g:ab ℕ} (h:m2 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n7 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Kp h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  jH t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=hQ y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma lI {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AB) (d:(L.drop c).all f=AB):L.all f=AB:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma lV {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB):(L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma M6 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AB) (d:(L.drop c).all f=AB):L.all f=AB :=
 lI L f c e d
lemma o9 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AB) (d:(L.drop (s+c)).all f=AB):(L.drop s).all f=AB :=
 lV L f s c e d
lemma a9 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma lK {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma Y7 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=br g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma lT {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma j8 (a b:ℕ):land a b=a&&&b:=rfl
lemma j1 (a b:ℕ):lor a b=a|||b:=rfl
lemma A5 (a b:ℕ):xor a b=a^^^b:=rfl
lemma o6 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by cases c<;>rfl
def f7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Z8 (x l:ℕ):f7 x l=(x/64^l) % 64:=by
 unfold f7;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma q9 (x:ℕ):f7 x 0=x % 64:=by rw[Z8];simp
lemma q8 (x l:ℕ):f7 x (l+1)=f7 (x/64) l:=by rw[Z8,Z8,Nat.div_div_eq_div_mul,cd,ce]
lemma C4 (x y l:ℕ):f7 (x&&&y) l=f7 x l&&&f7 y l:=by unfold f7;apply ao;intro r;simp only[al,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma B0 (x y l:ℕ):f7 (x|||y) l=f7 x l|||f7 y l:=by unfold f7;apply ao;intro r;simp only[al,an,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Dd:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f7 x l+f7 y l < 64)->x+y < 64^L/\∀ l < L,f7 (x+y) l=f7 x l+f7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cb (by simpa[cd,ce] using o);have hy':y/64 < 64^L:=cb (by simpa[cd,ce] using j);have h0:x % 64+y % 64 < 64:=by simpa[q9] using c 0 (AH L)
  have d:∀ l < L,f7 (x/64) l+f7 (y/64) l < 64:=fun l h=>by
   simpa[q8] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cd,ce]
    omega
  . cases l with
    | zero=>rw[q9,q9,q9,f]
    | succ l=>rw[q8,q8,q8,g];exact e l (cr h)
lemma q5:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f7 y l<=f7 x l)->x - y < 64^L/\∀ l < L,f7 (x - y) l=f7 x l - f7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cb (by simpa[cd,ce] using m);have hy':y/64 < 64^L:=cb (by simpa[cd,ce] using q);have h0:y % 64<=x % 64:=by simpa[q9] using g 0 (AH L)
  have c:∀ l < L,f7 (y/64) l<=f7 (x/64) l:=fun l e=>by
   simpa[q8] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,f7 b l<=f7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cb (by simpa[cd,ce] using v);have hb':b/64 < 64^k:=cb (by simpa[cd,ce] using t);have hhd:b % 64<=a % 64:=by simpa[q9] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q8] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q9,q9,q9,f]
  | succ l=>rw[q8,q8,q8,j];exact d l (cr e)
def j9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j9 L
def m5 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m5 K rest
lemma D9:∀ (L x:ℕ),x < 64^L->(x&&&j9 L=j9 L<->∀ l < L,32<=f7 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[j9]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cb (by simpa[cd,ce] using j)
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
  rw[d];unfold j9;have t:(32+64*j9 L) % 64=32:=by omega
  have y:(32+64*j9 L)/64=j9 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q9];exact z
    | succ l=>rw[q8];exact m l (cr p)
  . intro h;exact ⟨by simpa[q9] using h 0 (AH L),
     fun l p=>by simpa[q8] using h (l+1) (AY p)⟩
lemma Df (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m5 K c < 64^c.length/\∀ l < c.length,f7 (m5 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m5],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (bL _ m));have i:32+K - p.2 < 64:=by omega
  unfold m5;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,cd,ce];omega
  . cases l with
    | zero=>rw[q9];simp only[AZ];omega
    | succ l =>
     rw[q8];have f:((32+K - p.2)+64*m5 K d)/64=m5 K d:=by omega
     rw[f];simpa[BA] using e l (cr h)
lemma z5 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Er {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Ab {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma jP {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma iG {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma iU {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma jQ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma jT {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma x5 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def u9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*u9 n
lemma Jo (L l:ℕ) (e:l < L):f7 (u9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold u9;cases l with
  | zero=>rw[q9];omega
  | succ l =>
   rw[q8];have c:(1+64*u9 L)/64=u9 L:=by omega
   rw[c];exact d l (cr e)
lemma gN (L:ℕ):j9 L=32*u9 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold j9 u9;rw[c];omega
lemma iM (L:ℕ):shiftRight (j9 L) 5=u9 L:=by
 change (j9 L)>>>5=u9 L;rw[Nat.shiftRight_eq_div_pow,gN];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Lt (x y l:ℕ):f7 (x^^^y) l=f7 x l^^^f7 y l:=by unfold f7;apply ao;intro r;simp only[al,aq,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma iH:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f7 x l=f7 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cb (by simpa[cd,ce] using e);have hy':y/64 < 64^L:=cb (by simpa[cd,ce] using d);have h0:x % 64=y % 64:=by simpa[q9] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q8] using c (l+1) (AY h))
  omega
lemma jU {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cq.mp o with rfl | rfl <;>
 rcases cq.mp m with rfl | rfl <;>
 rcases cq.mp l with rfl | rfl <;>
 rcases cq.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma kF {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cq.mp o with rfl | rfl <;>
 rcases cq.mp m with rfl | rfl <;>
 rcases cq.mp l with rfl | rfl <;>
 rcases cq.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Z2 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cb (by simpa[cd,ce] using e);have hy':y/2 < 2^k:=cb (by simpa[cd,ce] using d);have hih:=g (x/2) (y/2) hx' hy'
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
lemma M8 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z2 (a&&&b) a
lemma Dh (a b:ℕ):a&&&b<=b:=by rw[bf];exact M8 b a
lemma Ei {a b:ℕ} (h:∀ r,a.testBit r=AB->b.testBit r=AB):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Z2 a b
end BitPacked
section MaskOps
def g4 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def h5 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def k4 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma lM (M a b:ℕ):g4 M a b=g4 M b a:=by simp[g4,bf,bd,Finset.pair_comm]
lemma E2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N4 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma T3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ki {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:k4 c o (a&&&c)) (p:k4 c o (b&&&c)) (q:z ∈ g4 M a b):k4 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ g4 c t s):=by
 simp only[g4,ba,aN,bb] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[E2] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bf,E2];simpa[cc] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,be,cc];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cc];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
     . rw[H0] at l f ⊢;rcases r with j | i | e
       . left;rw[j,BZ];exact p
       . rw[i,bd,T3 (by rw[be,cc])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,cj];exact inr (inr e)
         . rw[g,T3 (by rw[be,cc])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
lemma Kj {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:k4 c h (a&&&c)) (i:z ∈ h5 M a):k4 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ h5 c o):=by
 simp only[h5,ba,bb] at i;rcases i with ⟨rfl,_⟩;rw[N4 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,ba.mpr ⟨cs _,l,j⟩⟩
def i4 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma E1 (c w:ℕ):i4 c w=AB<->(w&&&c=0\/w&&&c=c):=by unfold i4;simp
lemma Dy {d x y:ℕ} {c:ab ℕ} (h:k4 d c y):k4 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma Y9 {c a b z:ℕ} {h:ab ℕ} (d:i4 c a=AB) (e:k4 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):k4 c h (z&&&c):=by
 rcases (E1 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[E2,g];exact inl (by simp)
 . rw[H0,g,BZ];exact e
 . rw[E2,f,bf,be,cc];exact e
 . rw[H0,f,bd,T3 (by rw[be,cc])];exact inr (inl rfl)
lemma Cy {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),i9 (g4 M) (h5 M) f nu zs s->(∀ w ∈ s,k4 d t (w&&&d))->∃ m,m+(s.filter (fun w=>i4 d w=AB)).card<=zs.length/\m2 (g4 d) (h5 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:i4 d f=AC:=by cases h:i4 d f;rfl;exact ((E1 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>i4 d w=AB)=∅:=by ext x;simp only[ba,bb,BP,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cs _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,k4 d t (w&&&d))->∀ w ∈ insert z c,k4 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (aN.mp hw).elim (fun he=>he ▸ inr (inr (bz _ _))) (fun k1=>Dy (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,k4 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>i4 d w=AB)).card <= (c.filter (fun w=>i4 d w=AB)).card+(if i4 d a=AB then 1 else 0)+(if i4 d b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bx (({a,b}:ab ℕ).filter (fun w=>i4 d w=AB)) (c.filter (fun w=>i4 d w=AB))
     have k2:(({a,b}:ab ℕ).filter (fun w=>i4 d w=AB)).card <= (if i4 d a=AB then 1 else 0)+(if i4 d b=AB then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (ck _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>i4 d w=AB)).card=(c.filter (fun w=>i4 d w=AB)).card+(if i4 d z=AB then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[g4] using (ba.mp hz).1
    have v:i4 d a=AB->i4 d b=AB->i4 d z=AB:=fun j l=>by
     rw[E1] at j l ⊢;rcases d3 with rfl | rfl
     . rw[E2];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[H0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:i4 d a=AB\/i4 d b=AB\/i4 d z=AB
    . have i:k4 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact Y9 j a1 d3
       . exact Y9 l o (d3.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd])))
       . exact ((E1 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:i4 d a<;>cases l:i4 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cu.mpr j,cu.mpr l,cu.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ki t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,k4 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bb.mp (ba.mp hz).1
    have q:i4 d z=i4 d a:=by
     rw[e3,Bool.eq_iff_iff,E1,E1,N4 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CB] using congrArg (d^^^·) h0;left;simpa[<- CB] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>i4 d w=AB)).card <= (c.filter (fun w=>i4 d w=AB)).card+(if i4 d a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bx (if i4 d a=AB then {a} else ∅) (c.filter (fun w=>i4 d w=AB));split_ifs at hu ⊢<;>simp only[bv,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>i4 d w=AB)).card=(c.filter (fun w=>i4 d w=AB)).card+(if i4 d a=AB then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    by_cases j:i4 d a=AB
    . have i:k4 d t (z&&&d):=((E1 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,J3 r (by omega)⟩
    . rcases Kj c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,J3 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def B8:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*B8 l
lemma Ed (l:W aa) (i:ℕ):(B8 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[B8]
 | cons b l c =>
  cases i with
  | zero=>simp only[B8,Nat.testBit_zero,AZ];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BA,<- c i];congr 1;simp only[B8];cases b
   . simp
   . simp;omega
lemma Aw (w p:ℕ):beq (land w (CH 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def v9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CF 2 ih)) (CF 2 ih) (beq (land w (CH 2 pq.1)) 0)) d
def v8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CF 2 ih)) (CF 2 ih) (beq (land w (CH 2 pq.2)) 0)) d
lemma tI (c:W (ℕ×ℕ)) (w:ℕ):v9 c w=B8 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CF 2 (v9 e w))) (CF 2 (v9 e w)) (beq (land w (CH 2 d.1)) 0)=_;rw[Aw,f,bq,B8];cases w.testBit d.1<;>simp
lemma tH (c:W (ℕ×ℕ)) (w:ℕ):v8 c w=B8 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CF 2 (v8 e w))) (CF 2 (v8 e w)) (beq (land w (CH 2 d.2)) 0)=_;rw[Aw,f,bq,B8];cases w.testBit d.2<;>simp
lemma Lg {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by simp only[cl,CA];by_cases h:r < l.length<;>simp[h]
lemma x7 (c:W (ℕ×ℕ)) (w r:ℕ):(v9 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AC:=by rw[tI,Ed,Lg]
lemma x6 (c:W (ℕ×ℕ)) (w r:ℕ):(v8 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AC:=by rw[tH,Ed,Lg]
lemma mC (c:W (ℕ×ℕ)) (a b:ℕ):v9 c (a&&&b)=v9 c a&&&v9 c b:=by apply ao;intro r;rw[al,x7,x7,x7];split_ifs<;>simp
lemma mU (c:W (ℕ×ℕ)) (a b:ℕ):v9 c (a|||b)=v9 c a|||v9 c b:=by apply ao;intro r;rw[an,x7,x7,x7];split_ifs<;>simp
lemma mA (c:W (ℕ×ℕ)) (a b:ℕ):v8 c (a&&&b)=v8 c a&&&v8 c b:=by apply ao;intro r;rw[al,x6,x6,x6];split_ifs<;>simp
lemma mL (c:W (ℕ×ℕ)) (a b:ℕ):v8 c (a|||b)=v8 c a|||v8 c b:=by apply ao;intro r;rw[an,x6,x6,x6];split_ifs<;>simp
lemma mD {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AB) (a:ℕ):v9 c (M^^^a)=(2^c.length - 1)^^^v9 c a:=by
 apply ao;intro r;rw[aq,ap,x7,x7];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
lemma mB {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AB) (a:ℕ):v8 c (M^^^a)=(2^c.length - 1)^^^v8 c a:=by
 apply ao;intro r;rw[aq,ap,x6,x6];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
def Z9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ek (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def y5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ek (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ek (p,q)).map fun q=>(p,q))
lemma Ks (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ y5 M c d<->g ∈ Z9 M c d:=by
 simp only[y5,Z9,bg,List.mem_flatMap,ar,bs];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Ek (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Lj (M c:ℕ) (e:W ℕ):∀ f ∈ y5 M c e,M.testBit f.1=AB/\c.testBit f.1=AB/\M.testBit f.2=AB/\c.testBit f.2=AC:=by intro f d;rw[Ks] at d;simp only[Z9,List.mem_flatMap,ar,bs,af,ca] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
end Encoding
structure N where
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
structure j7 where
 ls:ℕ
 pz:ℕ
 ws:W N
 deriving DecidableEq
inductive c5 where
 | nil:c5
 | cons:N->ℕ->ℕ->ℕ->ℕ->c5->c5
section FastEval
lemma i8 {α}(a b:α):(if True then a else b)=a:=rfl
lemma k8 {α}(a b:α):(if AC=AB then a else b)=b:=rfl
def X9 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Fm {α:Type}(n:ℕ)(f:ℕ->α):X9 n f=f n:=rfl
lemma i3 (x y:aa):AA y AB x=(x||y):=by cases x<;>rfl
lemma mK (x y:aa):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma Du {c t:aa}(h:AA AC t c=AB):c=AB/\t=AB:=by cases c<;>simp_all
lemma jV {c t:aa}(e:c=AB)(d:t=AB):AA AC t c=AB:=by rw[e];exact d
def m8 (a b c d:ℕ):aa:=AA (AA (AA (AA AB AC (ble d a)) AB (beq c a)) AB (beq b a)) AB (beq a 0)
def F1 (a b c:ℕ):aa:=AA (AA (AA AB AC (ble c a)) AB (beq b a)) AB (beq a 0)
lemma mE (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):m8 c a b s=AB:=by unfold m8;simp only[o6];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=AC:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma lS (c a s:ℕ)(h:c=0\/c=a\/c < s):F1 c a s=AB:=by unfold F1;simp only[o6];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=AC:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Ad (c a b s:ℕ):m8 c a b s=AB<->c=0\/a=c\/b=c\/c < s:=by unfold m8;simp only[o6];by_cases i:beq c 0=AB;{simp[beq_eq.mp i]};{simp only[i,k8];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=AB;{simp[beq_eq.mp h]};{simp only[h,k8];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=AB;{simp[beq_eq.mp g]};{simp only[g,k8];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=AB:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def g3 (b:aa)(a:N):ℕ:=AA a.s0 a.s1 b
def d8 (c:aa)(b:W N):ℕ:=AF 0 (fun d _ a=>lor (g3 c d) a) b
lemma K2 (d:aa):d8 d []=0:=rfl
lemma w7 (d:aa)(w:N)(c:W N):d8 d (w::c)=(g3 d w)|||d8 d c:=rfl
lemma C5 (d:aa)(c e:W N):d8 d (c++e)=d8 d c|||d8 d e:=by induction c with | nil=>simp[K2] | cons x xs f=>simp[w7,f,bc]
lemma T1 (d:aa)(l:W N):d8 d l.reverse=d8 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,C5,c,w7,w7,K2,cj,bd]
lemma n8 (d:aa)(c:W N)(r:ℕ):(d8 d c).testBit r=c.any (fun w=>(g3 d w).testBit r):=by induction c with | nil=>simp[K2] | cons w c e=>simp[w7,e]
def d4 (b:W N):ℕ:=AF 0 (fun c _ a=>lor c.s0 a) b
def f5 (b:W N):ℕ:=AF 0 (fun c _ a=>lor c.s1 a) b
def O7 (a:aa):W N->W ℕ | []=>[] | _::tl=>let d:=O7 a tl;match tl,d with | [],_=>[0] | w2::_,i7::_=>lor (g3 a w2) i7::d | _,[]=>[0]
lemma kK (d:aa):∀ c:W N,O7 d c=match c with | []=>[] | _::e=>d8 d e::O7 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold O7};simp only[f];rfl}}
lemma n1 (c:W N):d4 c=d8 AC c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (d4 c)=lor w.s0 (d8 AC c);rw[d]
lemma O1 (c:W N):f5 c=d8 AB c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (f5 c)=lor w.s1 (d8 AB c);rw[d]
def j2:W N->ℕ | []=>0 | w::tl=>lor w.tt (j2 tl)
lemma S2 {w:N}{c:W N}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=AB):(j2 c).testBit r=AB:=by induction c with | nil=>cases e | cons x tl f =>{simp only[j2,j1,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Kx {w:N}{e:W N}(d:w ∈ e):w.tt<=j2 e :=
 Ei (fun _ c=>S2 d c)
lemma iW {x:ℕ}{w:N}{f:W N}(e:w ∈ f):lor x w.tt<=lor x (j2 f) :=
 Ei fun r h=>by
  simp only[j1,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (S2 e d)
lemma iX {a b:N}{g:W N}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=j2 g :=
 Ei fun r h=>by
  simp only[j1,an,ad] at h
  rcases h with f | e
  . exact S2 d f
  . exact S2 c e
def g5:W N->ℕ | []=>0 | w::tl=>w.s1|||g5 tl
def f4:W N->ℕ | []=>0 | w::tl=>(w.s1&&&g5 tl)|||f4 tl
lemma Z6 (c d:W N):g5 (c++d)=g5 c|||g5 d:=by induction c with | nil=>simp[g5] | cons w tl e=>simp[g5,e,bc]
lemma Ec (d c:W N):f4 (d++c)=(g5 d&&&g5 c)|||f4 d|||f4 c:=by induction d with | nil=>simp[g5,f4] | cons w e f=>simp only[bR,f4,g5,Z6,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>cases (f4 e).testBit r<;>cases (f4 c).testBit r<;>rfl
lemma Dx (l:W N):g5 l.reverse=g5 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Z6,c];simp[g5,bd]
lemma C3 (c:W N):g5 c=f5 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||g5 d=lor w.s1 (f5 d);rw[e];rfl
lemma Ln (l:W N):f4 l.reverse=f4 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Ec,Dx,c];simp only[g5,f4,cj,BS];rw[bf,bd]
lemma Ea (c:W N)(r:ℕ):(g5 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[g5] | cons w tl d=>simp[g5,d]
lemma M7 (i:W N)(r:ℕ):(f4 i).testBit r=AC->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AB->t.s1.testBit r=AB->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[f4,an,al,BM,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(g5 q).testBit r=AB:=by{rw[Ea,bp];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(g5 q).testBit r=AB:=by{rw[Ea,bp];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def A3 (d:W N)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AF (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma E3 (c:W N):∀ s d k,A3 c s d k=k (s|||g5 c) (d|||(s&&&g5 c)|||f4 c):=by induction c with | nil=>intro s d k;simp[A3,g5,f4] | cons w e f =>{intro s d k;change A3 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[g5,j1,bc]};{simp only[g5,f4,j1,j8];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g5 e).testBit r<;>cases (f4 e).testBit r<;>rfl}}
def k7 (a:ℕ)(b:N):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def C8 (a:ℕ)(b:N):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def n3 (d:ℕ):W N->ℕ | []=>0 | w::tl=>C8 d w|||n3 d tl
lemma Kw (c:ℕ)(d e:W N):n3 c (d++e)=n3 c d|||n3 c e:=by induction d with | nil=>simp[n3] | cons w tl f=>simp[n3,f,bc]
lemma iV (c:ℕ)(l:W N):n3 c l.reverse=n3 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Kw,d];simp[n3,bd]
lemma jB (c:ℕ)(d:W N)(r:ℕ):(n3 c d).testBit r=d.any (fun w=>(C8 c w).testBit r):=by induction d with | nil=>simp[n3] | cons w tl e=>simp[n3,e]
def n2 (b:ℕ)(e:W N)(a:ℕ)(f:ℕ->aa):aa:=AF f (fun d _ c a=>AA (AA AC (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Eb (c:ℕ)(e:W N):∀ d k,n2 c e d k=(e.all (k7 c)&&k (d|||n3 c e)):=by induction e with | nil=>intro d k;simp[n2,n3] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AC (n2 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n2 c f (lor d w.a0) k) (n2 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[o6,g,all_cons,k7,C8,n3,j1,bc];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def l4 (a:ℕ)(c:W N):aa:=A3 c 0 0 fun _ e=>let b:=xor a e;n2 b c 0 fun d=>beq d a
lemma N8 (c:ℕ)(d:W N):l4 c d=(d.all (k7 (c^^^f4 d))&&beq (n3 (c^^^f4 d) d) c):=by unfold l4;rw[E3,Eb];simp
def A4 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) AB (beq (lor f d) b)) AB (beq (lor e c) b)) AB (beq (lor e d) b)
def f1 (c b a:W N):W N:=c.reverse++(b.reverse++a)
def K9 (d:ℕ)(b:W N):aa:=AF AC (fun c _ a=>AA a AB (beq d c.tt)) b
lemma Aj (z:ℕ)(c:W N):K9 z c=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (K9 z d) AB (beq z x.tt)=_;rw[o6,e,bq,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def y3 (a b:ℕ)(c:W N):aa:=AA (AA (AA AB AC (K9 b c)) AC (beq b a)) AC (beq b 0)
def J6 (b:ℕ)(a:W N):aa:=AA (AA AB AC (K9 b a)) AC (beq b 0)
def K0 (a c:ℕ)(b:W N):aa:=AA (AA AB AC (K9 c b)) AC (beq c a)
lemma Lh {c z:ℕ}{d:W N}(g:z≠0)(f:z≠c)(e:z ∉ d.map N.tt):y3 c z d=AB:=by unfold y3;simp only[o6,Aj];have l:beq z 0=AC:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=AC:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map N.tt).contains z=AC:=by{cases h:(d.map N.tt).contains z;{rfl};{exact absurd (bl.mp h) e}};simp only[l,j,i,k8]
lemma gW {c z:ℕ}{d:W N}(h:y3 c z d=AB):J6 z d=AB:=by unfold y3 at h;unfold J6;simp only[o6] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:K9 z d<;>simp_all
lemma hI {c z:ℕ}{d:W N}(h:y3 c z d=AB):K0 c z d=AB:=by unfold y3 at h;unfold K0;simp only[o6] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:K9 z d<;>simp_all
def Gl (c a:W N)(d:W N->aa):aa:=AF (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma mV (d:W N):∀ c k,Gl d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Gl d (x::c) k=_;rw[e];simp
def n9 (a:ℕ)(b:W N):aa:=AF AC (fun c d _=>AF (beq c.tt a) (fun _ _ _=>AC) d) b
lemma J8 (c:ℕ)(d:W N):n9 c d=(d.map N.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[n9];rfl | cons _ _=>simp[n9]}
def B2 (d:aa)(a b:ℕ)(f:W N):aa:=AF AC (fun c h _=>AF (AA (AA AC (beq c.tt b) d) AB (beq c.tt a)) (fun g e _=>AF (AA (beq (lor c.tt g.tt) a) AB (beq (land c.tt g.tt) a)) (fun _ _ _=>AC) e) h) f
def y6 (k:aa)(g a b:ℕ)(n:W N):aa:=AF AC (fun d o _=>AF (AA (AA AC (beq d.tt b) k) AB (beq d.tt a)) (fun e l _=>AF (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AC (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AB (beq (land d.tt i) a)) AB (beq (lor j e.tt) a)) AB (beq (land j e.tt) a)) AB (beq c b)) AB (beq f b)) k) AB (beq c a)) AB (beq f a)) AB (beq e.tt a)) AB (beq d.tt a)) (fun h m _=>AF (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AB (beq (lor (land e.tt h.tt) d.tt) a)) AB (beq (land (lor d.tt h.tt) e.tt) a)) AB (beq (lor (land d.tt h.tt) e.tt) a)) AB (beq (land c h.tt) a)) AB (beq (lor f h.tt) a)) AB (beq (lor c h.tt) a)) AB (beq (land f h.tt) a)) AB (beq h.tt a)) AB (beq e.tt a)) AB (beq d.tt a)) (fun _ _ _=>AC) m) l) o) n
def Ax (b:W N):ℕ:=AF 0 (fun _ _ a=>succ a) b
lemma D1 (c:W N):Ax c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Ax _+1=_+1;rw[d]
def v6 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AC (fun g _=>AD AC (fun d _=>AD AC (fun c _=>AD AC (fun e _=>AD AC (fun f _=>AD AC (fun b _=>AD AC (fun l _=>AD AC (fun m _=>AD AC (fun h _=>AD AC (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def v7 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AC (fun g _=>AD AC (fun d _=>AD AC (fun c _=>AD AC (fun e _=>AD AC (fun f _=>AD AC (fun b _=>AD AC (fun l _=>AD AC (fun m _=>AD AC (fun h _=>AD AC (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def b5:W N->c5 | []=>.nil | w::tl=>.cons w (f5 tl) (d4 tl) (f4 tl) (lor w.tt (j2 tl)) (b5 tl)
def Eo (b:c5):W N:=c5.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Ku (c:W N):Eo (b5 c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Eo (b5 d)=w::d;rw[e]
def Ag (h:W N)(b c a f:ℕ)(d:c5)(i:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=AF i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Ff (b:W N)(c:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=Gl b [] fun a=>Ag a 0 0 0 0 .nil c
def E4 (j:ℕ)(h:W N)(b c a f:ℕ)(e:c5)(i:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=AF i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) AC (beq j d.tt)) h b c a f e
def U9 (a:ℕ)(c:c5):aa:=c5.rec AC (fun e _ _ _ d _ b=>AA AC (AA b AB (beq a e.tt)) (beq (land a d) a)) c
def S6 (k:ℕ)(f e:W N)(c:c5)(m:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=c5.rec (E4 k e 0 0 0 0 .nil fun h g a j b=>E4 k f h g a j b m) (fun l d i a j _ _=>E4 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>E4 k f h g a' j' b m) c
def z6 (b:ℕ)(e f:N)(d c:W N)(a:c5)(g:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=AA (AA (AA (AA (S6 b d c a g) AC (U9 b a)) AC (beq b f.tt)) AC (beq b e.tt)) AC (beq b 0)
def z7 (b c:ℕ)(f g:N)(e d:W N)(a:c5)(h:ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=AA (AA (AA (AA (S6 c e d a h) AC (U9 c a)) AC (beq c g.tt)) AC (beq c f.tt)) AC (beq c b)
lemma kO (d:W N):∀ c k,Ag d (f5 c) (d4 c) (f4 c) (j2 c) (b5 c) k=k (f5 (d.reverse++c)) (d4 (d.reverse++c)) (f4 (d.reverse++c)) (j2 (d.reverse++c)) (b5 (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (f4 c) (land w.s1 (f5 c))=f4 (w::c):=by{rw[<- C3];change f4 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||f4 c;exact bd _ _};change Ag e (f5 (w::c)) (d4 (w::c)) (lor (f4 c) (land w.s1 (f5 c))) (j2 (w::c)) (b5 (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma J9 (c:W N)(k:ℕ->ℕ->ℕ->ℕ->c5->aa):Ff c k=k (f5 c) (d4 c) (f4 c) (j2 c) (b5 c):=by unfold Ff;rw[mV];simp only[AE];change Ag c.reverse (f5 []) (d4 []) (f4 []) (j2 []) (b5 []) k=_;rw[kO];simp only[List.reverse_reverse,AE]
lemma Kz (z:ℕ)(d:W N):∀ c k,E4 z d (f5 c) (d4 c) (f4 c) (j2 c) (b5 c) k=(!(d.map N.tt).contains z&&k (f5 (d.reverse++c)) (d4 (d.reverse++c)) (f4 (d.reverse++c)) (j2 (d.reverse++c)) (b5 (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[E4] | cons w e f =>{intro c k;have g:lor (f4 c) (land w.s1 (f5 c))=f4 (w::c):=by{rw[<- C3];change f4 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||f4 c;exact bd _ _};change AA (motive:=fun _=>aa) (E4 z e (f5 (w::c)) (d4 (w::c)) (lor (f4 c) (land w.s1 (f5 c))) (j2 (w::c)) (b5 (w::c)) k) AC (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,bq,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma El (z:ℕ)(c:W N):U9 z (b5 c)=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) AC (AA (U9 z (b5 d)) AB (beq z x.tt)) (beq (land z (lor x.tt (j2 d))) z)=_;rw[j,bq,AK];cases h:beq (land z (lor x.tt (j2 d))) z;{dsimp only;cases f:(List.map N.tt (x::d)).contains z;{simp only[bq,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bl.mp f);have m:land w.tt (lor x.tt (j2 d))=w.tt:=ao fun r=>by{rw[j8,al];cases e:w.tt.testBit r;{simp};{have i:=S2 (c:=x::d) l e;simp only[j2,j1] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Db (z:ℕ)(e f c:W N)(k:ℕ->ℕ->ℕ->ℕ->c5->aa):S6 z e f (b5 c) k=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (f5 (f1 e f c)) (d4 (f1 e f c)) (f4 (f1 e f c)) (j2 (f1 e f c)) (b5 (f1 e f c))):=by have p:∀ m o d q l,m=f5 c->o=d4 c->d=f4 c->q=j2 c->l=b5 c->(E4 z f m o d q l fun i j t r h=>E4 z e i j t r h k)=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (f5 (f1 e f c)) (d4 (f1 e f c)) (f4 (f1 e f c)) (j2 (f1 e f c)) (b5 (f1 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Kz];simp only[Kz,f1];cases (e.map N.tt).contains z<;>cases (f.map N.tt).contains z<;>simp};unfold S6;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[b5];have s:lor (f4 g) (land w.s1 (f5 g))=f4 (w::g):=by{rw[<- C3];change f4 g|||(w.s1&&&g5 g)=(w.s1&&&g5 g)|||f4 g;exact bd _ _};exact p (lor w.s1 (f5 g)) (lor w.s0 (d4 g)) (lor (f4 g) (land w.s1 (f5 g))) (lor w.tt (j2 g)) (b5 (w::g)) rfl rfl s rfl rfl}
lemma Ju (z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map N.tt).contains z=(beq z a.tt||beq z b.tt||(d.map N.tt).contains z||(e.map N.tt).contains z||(c.map N.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>rfl
lemma S4 (z:ℕ){f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->c5->aa):z6 z a b d e (b5 c) k=(J6 z f&&k (f5 (f1 d e c)) (d4 (f1 d e c)) (f4 (f1 d e c)) (j2 (f1 d e c)) (b5 (f1 d e c))):=by unfold z6 J6;rw[El,Db,Aj,Ju z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
lemma S5 (f z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->c5->aa):z7 f z a b d e (b5 c) k=(K0 f z g&&k (f5 (f1 d e c)) (d4 (f1 d e c)) (f4 (f1 d e c)) (j2 (f1 d e c)) (b5 (f1 d e c))):=by unfold z7 K0;rw[El,Db,Aj,Ju z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
def v3 (b:ℕ)(e:c5)(a:ℕ)(f:ℕ->aa):aa:=c5.rec f (fun d _ _ _ _ _ c a=>AA (AA AC (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Le (c:ℕ)(e:c5):∀ d k,v3 c e d k=n2 c (Eo e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AC (v3 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (v3 c f (lor d w.a0) k) (v3 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def T6 (a:ℕ)(c:c5):aa:=c5.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (v3 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Jv (c:ℕ)(d:W N)(h:f4 d=c):l4 c d=beq (f5 d) c:=by rw[N8,h,Nat.xor_self];have g:d.all (k7 0)=AB:=bk.mpr fun w _=>by{simp[k7]};have f:∀ l:W N,n3 0 l=f5 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[n3,C8,j8,Nat.zero_and,CG,↓reduceIte,e];rfl};rw[g,f d];simp
lemma jG (c:ℕ)(e:W N):T6 c (b5 e)=l4 c e:=by cases e with | nil=>unfold T6 b5;rw[N8];simp[n3] | cons w d =>{unfold T6;dsimp only[b5];have h:lor (f4 d) (land w.s1 (f5 d))=f4 (w::d):=by{rw[<- C3];change f4 d|||(w.s1&&&g5 d)=(w.s1&&&g5 d)|||f4 d;exact bd _ _};rw[h];cases g:beq (f4 (w::d)) c;{change v3 (xor c (f4 (w::d))) (b5 (w::d)) 0 (fun f=>beq f c)=_;rw[Le,Ku,Eb,N8];simp};{exact (Jv c (w::d) (beq_eq.mp g)).symm}}
def S3 (d j e h:ℕ)(g f:W N)(i:c5):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=n2 a g p fun t=>n2 a f t fun u=>v3 a i u fun v=>beq v d;AA (AA AC (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);c5.rec (A3 g e 0 fun n k=>A3 f n k fun o l=>b o l) (fun s c _ q _ _ _=>A3 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>A3 f n k fun o l=>b o l) i
lemma Ma (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,j8];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma z9 (w:N)(c:W N):lor (f4 c) (land w.s1 (f5 c))=f4 (w::c):=by rw[<- C3];change f4 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||f4 c;exact bd _ _
lemma Lm (h f:ℕ)(d e c:W N)(g:ℕ):(n2 h d g fun l=>n2 h e l fun j=>v3 h (b5 c) j fun i=>beq i f)=((f1 d e c).all (k7 h)&&beq (g|||n3 h (f1 d e c)) f):=by simp only[f1,Le,Ku,Eb,all_append,all_reverse,Kw,iV,bc,Bool.and_assoc]
lemma Y8 (c f e:ℕ)(d:W N)(g:ℕ->aa)(i:f=f5 d)(m:e=f4 d)(l:∀ h,h=c^^^f4 d->g h=(d.all (k7 h)&&beq (n3 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=l4 c d:=by subst i m;cases j:beq (f4 d) c;{rw[N8,A5,l _ rfl]};{exact (Jv c d (beq_eq.mp j)).symm}
lemma Jk (g:ℕ)(f:N)(d e c:W N):S3 g f.s0 f.s1 f.a0 d e (b5 c)=l4 g (f::f1 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=n2 h d c0 fun c1=>n2 h e c1 fun z=>v3 h (b5 c) z fun y=>beq y g
  AA (AA AC (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^f4 (f::f1 d e c)->i h=((f::f1 d e c).all (k7 h)&&beq (n3 h (f::f1 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Lm,Ma,k7,C8,all_cons,n3];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=g5 c->t=f4 c ->
   (((f.s1|||l)|||g5 d)|||g5 e)=f5 (f::f1 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&g5 d)|||f4 d)|||(((f.s1|||l)|||g5 d)&&&g5 e)|||f4 e)=f4 (f::f1 d e c):=by
  rintro _ _ rfl rfl;rw[<- C3];simp only[f1,f4,g5,Ec,Z6,Ln,Dx];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (f4 d).testBit r<;>cases (g5 e).testBit r<;>cases (f4 e).testBit r<;>cases (g5 c).testBit r<;>cases (f4 c).testBit r<;>rfl
 unfold S3;cases c with
 | nil=>dsimp only[b5];rw[E3,E3];have ⟨a,b⟩:=m 0 0 rfl rfl;exact Y8 g _ _ (f::f1 d e []) i (by simpa[cj] using a) (by simpa[cj,BS,BZ] using b) o
 | cons w j=>dsimp only[b5];rw[E3,E3];have v:lor w.s1 (f5 j)=g5 (w::j):=(C3 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (z9 w j);exact Y8 g _ _ (f::f1 d e (w::j)) i a b o
def Y5 (c o d n:ℕ)(b:N)(g f:W N)(e:c5):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA AC (n2 a g (lor i b.s0) fun k=>n2 a f k fun l=>v3 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (n2 a g (lor i b.a0) fun k=>n2 a f k fun l=>v3 a e l fun m=>beq m c) (n2 a g (lor i b.s1) fun k=>n2 a f k fun l=>v3 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA AC (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);c5.rec (A3 g (lor d b.s1) (land d b.s1) fun s p=>A3 f s p fun t q=>h t q) (fun w j _ u _ _ _=>A3 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>A3 f s p fun t q=>h t q) e
lemma Jl (i:ℕ)(f c:N)(e g d:W N):Y5 i f.s0 f.s1 f.a0 c e g (b5 d)=l4 i (f::c::f1 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA AC (n2 h e (lor c0 c.s0) fun t=>n2 h g t fun s=>v3 h (b5 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (n2 h e (lor c0 c.a0) fun t=>n2 h g t fun s=>v3 h (b5 d) s fun q=>beq q i)
    (n2 h e (lor c0 c.s1) fun t=>n2 h g t fun s=>v3 h (b5 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA AC (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^f4 (f::c::f1 e g d)->j h=((f::c::f1 e g d).all (k7 h)&&beq (n3 h (f::c::f1 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Lm,Ma,k7,C8,all_cons,n3];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bc]
 have o:∀ m pd,m=g5 d->pd=f4 d ->
   ((((f.s1|||c.s1)|||m)|||g5 e)|||g5 g)=f5 (f::c::f1 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&g5 e)|||f4 e)|||((((f.s1|||c.s1)|||m)|||g5 e)&&&g5 g)|||f4 g)=f4 (f::c::f1 e g d):=by
  rintro _ _ rfl rfl;rw[<- C3];simp only[f1,f4,g5,Ec,Z6,Ln,Dx];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 g).testBit r<;>cases (g5 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (f4 e).testBit r<;>cases (g5 g).testBit r<;>cases (f4 g).testBit r<;>cases (g5 d).testBit r<;>cases (f4 d).testBit r<;>rfl
 unfold Y5;cases d with
 | nil=>dsimp only[b5];rw[E3,E3];have ⟨a,b⟩:=o 0 0 rfl rfl;exact Y8 i _ _ (f::c::f1 e g []) j (by simpa[j1,cj] using a) (by simpa[j1,j8,cj,BS,BZ] using b) p
 | cons w l=>dsimp only[b5];rw[E3,E3];have hp:lor w.s1 (f5 l)=g5 (w::l):=(C3 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (z9 w l);exact Y8 i _ _ (f::c::f1 e g (w::l)) j a b p
def Y1 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:c5):aa:=c5.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def Y0 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:c5):aa:=c5.rec (e c) (fun d _ _ _ _ i b=>AA (AA (Y1 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Cv (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:c5):aa:=c5.rec d (fun c _ _ _ _ i b=>AA (AA (Y0 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma mG (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W N):Y1 c g d f e (b5 h)=match h.filter (fun w=>!k7 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (Y1 c g d f e (b5 i)) (beq (land c w.a0) 0)) (Y1 c g d f e (b5 i)) (beq (land c w.s0) 0)=_;have l:(!k7 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma mF (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W N):Y0 c i g f e (b5 j)=match j.filter (fun w=>!k7 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (Y1 c g f e w.tt (b5 h)) (Y0 c i g f e (b5 h)) (beq (land c w.a0) 0)) (Y0 c i g f e (b5 h)) (beq (land c w.s0) 0)=_;have m:(!k7 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,mG,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k7 c w)<;>rfl}
lemma Mf (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W N):Cv c i g f e (b5 l)=match l.filter (fun w=>!k7 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (Y0 c g f e w.tt (b5 h)) (Cv c i g f e (b5 h)) (beq (land c w.a0) 0)) (Cv c i g f e (b5 h)) (beq (land c w.s0) 0)=_;have p:(!k7 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,mF,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k7 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def J7 (a:ℕ)(b:c5):aa:=c5.rec AC (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma N2 (c:ℕ){d:W N}(h:d.length=1):J7 c (b5 d)=n9 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def H2 (k:aa)(g a b:ℕ)(l:c5):aa:=c5.rec AC (fun d _ _ _ _ o _=>c5.rec (AA (AA AC (beq d.tt b) k) AB (beq d.tt a)) (fun e _ _ _ _ m _=>c5.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AC (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AB (beq (land d.tt i) a)) AB (beq (lor j e.tt) a)) AB (beq (land j e.tt) a)) AB (beq c b)) AB (beq f b)) k) AB (beq c a)) AB (beq f a)) AB (beq e.tt a)) AB (beq d.tt a)) (fun h _ _ _ _ n _=>c5.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AB (beq (lor (land e.tt h.tt) d.tt) a)) AB (beq (land (lor d.tt h.tt) e.tt) a)) AB (beq (lor (land d.tt h.tt) e.tt) a)) AB (beq (land c h.tt) a)) AB (beq (lor f h.tt) a)) AB (beq (lor c h.tt) a)) AB (beq (land f h.tt) a)) AB (beq h.tt a)) AB (beq e.tt a)) AB (beq d.tt a)) (fun _ _ _ _ _ _ _=>AC) n) m) o) l
lemma T5 (h:aa)(f d e:ℕ)(g:W N):H2 h f d e (b5 g)=y6 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma kC (f d e:ℕ){g:W N}(h:g.length=3):y6 AC f d e g=y6 AB f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def Z7 (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->c5->aa)(h:ℕ->ℕ->ℕ->c5->aa)(b:N)(t:W N)(q r:ℕ)(n:c5):aa:=let a:=xor m b.tt;AA AC (let d:=sub y b.c;AA AC (AA AC (AA AC (AA AC (AA AC (S6 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD AC (fun a _=>AD AC (fun v _=>AD AC (fun u _=>let s:N:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA AC (let j:=sub d b.c;AA AC (AA AC (AD AC (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) AB (AA AC (AD AC (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA AB AC (U9 a n))) (AA AB AC (beq a b.tt))) (AA AB AC (beq a m))) (AA AB AC (beq a 0))) (beq (land d c) c)) (F1 x b.tt a)
def N9 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->c5->aa)(q:c5)(a:W N)(o:ℕ):aa:=c5.rec (fun _ _=>AC) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) AB (Z7 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def y4 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->c5->aa)(j:c5):aa:=N9 f g e d h i a b c j [] 0
abbrev i2:=N->N->ℕ->ℕ->W N->W N->c5->ℕ->aa
abbrev q7:=N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->c5->ℕ->aa
abbrev H8:=N->N->W N->W N->c5->ℕ->aa
def F6 (i:ℕ)(m n:i2)(q:N)(h g f:ℕ)(j:W N)(l:c5)(o:W N)(p:ℕ):aa:=c5.rec (fun _ _=>AC) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) AB (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) AB (AA AC (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def P3 (k h:ℕ)(n:i2)(q:N)(d j i:ℕ)(l:W N)(m:c5)(o:W N)(p:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) AB (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) AC (ble (lor d r) h)) m o p
def Ai (j:ℕ)(m:i2)(p:N)(i h g:ℕ)(k:W N)(l:c5)(n:W N)(o:ℕ):aa:=c5.rec (fun _ _=>AC) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) AB (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def P2 (i l:ℕ)(p k:i2)(m:N)(f h g:ℕ)(j:W N)(o:c5)(q:W N)(r:ℕ):aa:=c5.rec (fun _ _=>AC) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) AB (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) AB (AA (AA (AA AC (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) AC (ble (land f e.tt) l)) AC (ble e.tt l))) (AA (Ai i k m f h g j d (e::c) (lor a e.s1)) (AA (Ai i k m f h g j d (e::c) (lor a e.s1)) AB (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q8d (i l:ℕ)(o k:i2)(n:N)(e h g:ℕ)(j:W N)(m:c5)(q:W N)(r:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) AB (AA (AA (AA AC (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AC (ble (lor e c.tt) l)) (AA (AA AC (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AB (AA AC (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q8c (i k:ℕ)(l o:i2)(n:N)(e h g:ℕ)(j:W N)(m:c5)(q:W N)(r:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) AB (AA AC (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) AB (AA (AA (AA (AA AC (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) AC (ble (land e c.tt) k)) AC (ble c.tt k)) (AA AC (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Gc (f:ℕ)(g h:i2)(k:c5)(c:W N)(j:ℕ):aa:=c5.rec (fun _ _=>AC) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) AB (F6 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Gd (e f:ℕ)(g h:i2)(l:c5)(i:W N)(k:ℕ):aa:=c5.rec (fun _ _=>AC) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) AB (AA (AA (q8c e f g h b b.tt b.lo b.hi d c [] a) (q8d e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (F6 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Ge (f e:ℕ)(i h:i2)(l:c5)(g:W N)(k:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) AB (AA (P2 f e i h a a.tt a.lo a.hi d c [] b) (P3 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AC (ble m e)) l g k
def An (a e:ℕ)(c d:i2)(g:c5):aa:=AA (c5.rec AC (fun f _ _ _ _ b _=>AA (Gd a e c d g [] 0) (AA (Ge a e c d b [f] f.s1) AB (F6 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Gc a c d g [] 0) (beq e 0)
def n6 (e g:i2)(i:N)(f:W N)(m:c5)(k:W N)(l:ℕ):aa:=c5.rec (fun _ _=>AC) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) AB (g i h b d f a c (lor i.tt h.tt))) AB (e i h b d f a c (land i.tt h.tt))) m k l
def Is (j:ℕ)(h f:i2)(i:N)(e:W N)(n:c5)(l:W N)(m:ℕ):aa:=c5.rec (fun _ _=>AC) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) AB (AA (AA (f i g d b e c a (lor i.tt g.tt)) AC (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) AB (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Ir (i:ℕ)(e j:i2)(h:N)(g:W N)(n:c5)(l:W N)(m:ℕ):aa:=c5.rec (fun _ _=>AC) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) AB (j h f d b g c a (lor h.tt f.tt))) AB (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) AC (ble (land h.tt f.tt) i)) AC (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def p9 (g:ℕ)(c:i2)(i:N)(h:W N)(m:c5)(k:W N)(l:ℕ):aa:=c5.rec (fun _ _=>AC) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) AB (AA (c i f b e h a d (lor i.tt f.tt)) AC (ble (lor i.tt f.tt) g))) AC (ble (lor i.tt n) g)) m k l
def H5 (c:i2)(k:N)(f:W N)(l:c5)(i:W N)(j:ℕ):aa:=c5.rec (fun _ _=>AC) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) AB (c k g b e f a d (lor k.tt g.tt))) l i j
def o7 (j:ℕ)(h d:i2)(i:N)(f:W N)(n:c5)(l:W N)(m:ℕ):aa:=c5.rec (fun _ _=>AC) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) AB (d i g c e f b a (lor i.tt g.tt))) AB (AA (AA (h i g c e f b a (land i.tt g.tt)) AC (ble (land i.tt g.tt) j)) AC (ble g.tt j))) (AA (H5 d i f a (g::b) (lor c g.s1)) AB (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def F2 (b d:i2)(j:c5)(e:W N)(i:ℕ):aa:=c5.rec (fun _ _=>AC) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) AB (n6 b d g c f [] a)) j e i
def V7 (f:ℕ)(b c:i2)(k:c5)(h:W N)(j:ℕ):aa:=c5.rec (fun _ _=>AC) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) AB (AA (AA (Ir f b c g e d [] a) (Is f b c g e d [] a) (ble g.tt f)) (n6 b c g e d [] a) (beq g.tt f))) k h j
def F3 (f:ℕ)(g e:i2)(k:c5)(h:W N)(j:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) AB (AA (o7 f g e c d b [] a) (p9 f e c d b [] a) (ble c.tt f))) AC (ble l f)) k h j
def x8 (d:ℕ)(a b:i2)(f:c5):aa:=AA (c5.rec AC (fun e _ _ _ _ c _=>AA (V7 d a b f [] 0) (AA (F3 d a b c [e] e.s1) AB (n6 a b e [] c [] 0)) (beq e.tt d)) f) (F2 a b f [] 0) (beq d 0)
def D6 (g j:q7)(k:N)(h:W N)(p:c5)(m:W N)(o n:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) AB (j k i c f b e h a d (lor k.tt i.tt))) AB (g k i c f b e h a d (land k.tt i.tt))) p m o n
def R5 (l:ℕ)(j i:q7)(k:N)(h:W N)(q:c5)(n:W N)(p o:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) AB (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) AC (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) AB (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def R4 (k:ℕ)(g l:q7)(j:N)(i:W N)(q:c5)(n:W N)(p o:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) AB (l j h f c e b i d a (lor j.tt h.tt))) AB (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) AC (ble (land j.tt h.tt) k)) AC (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def I1 (i:ℕ)(d:q7)(k:N)(j:W N)(p:c5)(m:W N)(o n:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) AB (AA (d k h c g b f j a e (lor k.tt h.tt)) AC (ble (lor k.tt h.tt) i))) AC (ble (lor k.tt q) i)) p m o n
def H6 (d:q7)(n:N)(i:W N)(o:c5)(k:W N)(m l:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) AB (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def I0 (l:ℕ)(j e:q7)(k:N)(i:W N)(q:c5)(n:W N)(p o:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) AB (e k h d g c f i b a (lor k.tt h.tt))) AB (AA (AA (j k h d g c f i b a (land k.tt h.tt)) AC (ble (land k.tt h.tt) l)) AC (ble h.tt l))) (AA (H6 e k i a (h::b) (lor d h.s1) (lor c h.s0)) AB (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def I2 (c e:q7)(i:c5)(a:W N)(k j:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) AB (D6 c e g d f [] b a)) i a k j
def P5 (g:ℕ)(c d:q7)(j:c5)(a:W N)(l k:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) AB (AA (AA (R4 g c d h f e [] b a) (R5 g c d h f e [] b a) (ble h.tt g)) (D6 c d h f e [] b a) (beq h.tt g))) j a l k
def I3 (g:ℕ)(h f:q7)(j:c5)(a:W N)(l k:ℕ):aa:=c5.rec (fun _ _ _=>AC) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) AB (AA (I0 g h f d e c [] b a) (I1 g f d e c [] b a) (ble d.tt g))) AC (ble m g)) j a l k
def x9 (d:ℕ)(a b:q7)(e:c5):aa:=AA (c5.rec AC (fun f _ _ _ _ c _=>AA (P5 d a b e [] 0 0) (AA (I3 d a b c [f] f.s1 f.s0) AB (D6 a b f [] c [] 0 0)) (beq f.tt d)) e) (I2 a b e [] 0 0) (beq d 0)
def A6 (j t:ℕ)(m n p q:i2)(l:N)(f i h:ℕ)(g:W N)(k:c5)(r:W N)(s:ℕ):aa:=c5.rec (fun _ _=>AC) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) AB (AA (AA (AA AC (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AB (AA AC (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) AB (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def K7 (k h r:ℕ)(m o:i2)(s:N)(b j i:ℕ)(g:W N)(l:c5)(p:W N)(q:ℕ):aa:=c5.rec (fun _ _=>AC) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) AB (AA (AA (AA AC (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) AC (ble (lor b f.tt) h))) AC (ble (lor b t) h)) l p q
def lN (j q:ℕ)(l n:i2)(r:N)(f i h:ℕ)(g:W N)(k:c5)(o:W N)(p:ℕ):aa:=c5.rec (fun _ _=>AC) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) AB (AA (AA AC (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def F0 (j k o:ℕ)(q m s n:i2)(l:N)(d i h:ℕ)(g:W N)(p:c5)(t:W N)(u:ℕ):aa:=c5.rec (fun _ _=>AC) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) AB (AA (AA (AA AC (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AB (AA (AA (AA AC (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) AC (ble (land d e.tt) k)) AC (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) AB (AA (AA (s l e b a g f c (land d e.tt)) AC (ble (land d e.tt) k)) AC (ble e.tt k))) (beq e.tt o))) (AA (lN j o m n l d i h g c (e::f) (lor b e.s1)) AB (AA (AA AC (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Fk (f e j k:ℕ)(i g m h:i2)(p:c5)(l:W N)(o:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) AB (AA (AA (AA (P2 f e i g a a.tt a.lo a.hi d b [] c) (P3 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (F0 f e j i g m h a a.tt a.lo a.hi d b [] c) (K7 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (F0 f e k i g m h a a.tt a.lo a.hi d b [] c) (K7 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) AC (ble q e)) p l o
def Fj (e k l:ℕ)(f g i j:i2)(o:c5)(h:W N)(n:ℕ):aa:=c5.rec (fun _ _=>AC) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) AB (AA (AA (F6 e f g b b.tt b.lo b.hi d c [] a) (A6 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (A6 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Eu (e q m n:ℕ)(k l o p:i2)(r:c5):aa:=AA (c5.rec AC (fun d _ _ _ _ j _=>AA (x8 q (fun d h b a g f c i=>AA (AA (AA AC (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA AC (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AC (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA AC (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA AC (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AC (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Fk e q m n k l o p j [d] d.s1) AB (AA (AA (F6 e k l d d.tt d.lo d.hi [] j [] 0) (A6 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (A6 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Fj e m n k l o p r [] 0) (beq q 0)
def Fi (g e h:ℕ)(l j k f:i2)(o:c5)(i:W N)(n:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) AB (AA (AA (F0 g e h l j k f a a.tt a.lo a.hi d b [] c) (K7 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (o7 e k f a d b [] c) (p9 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) AC (ble p e)) o i n
def Fh (i h:ℕ)(j k f g:i2)(n:c5)(e:W N)(m:ℕ):aa:=c5.rec (fun _ _=>AC) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) AB (AA (A6 i h j k f g d d.tt d.lo d.hi b c [] a) (n6 f g d b c [] a) (beq d.tt h))) n e m
def Et (h p g:ℕ)(n o l m:i2)(q:c5):aa:=AA (c5.rec AC (fun d _ _ _ _ j _=>AA (x8 p (fun d k c a f e b i=>AA (AA (AA AC (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA AC (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Fi h p g n o l m j [d] d.s1) AB (AA (A6 h g n o l m d d.tt d.lo d.hi [] j [] 0) (n6 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Fh h g n o l m q [] 0) (beq p 0)
def Av (g:ℕ)(l m:H8)(q:N)(j f i:ℕ)(h:W N)(k:c5)(o:W N)(p:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) AB (AA AC (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) AB (AA AC (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Fp (j h:ℕ)(m:H8)(q:N)(e i p:ℕ)(k:W N)(l:c5)(n:W N)(o:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) AB (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) AC (ble (lor e r) h)) l n o
def Es (h:ℕ)(k:H8)(p:N)(o g n:ℕ)(i:W N)(j:c5)(l:W N)(m:ℕ):aa:=c5.rec (fun _ _=>AC) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) AB (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Fo (g l:ℕ)(o k:H8)(n:N)(i e j:ℕ)(h:W N)(m:c5)(q:W N)(r:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) AB (AA AC (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) AB (AA (AA (AA AC (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) AC (ble (land i a.tt) l)) AC (ble a.tt l))) (AA (Es g k n i e j h b (a::c) (lor d a.s0)) AB (AA AC (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Fr (f e:ℕ)(h g:H8)(j:c5)(b:W N)(k:ℕ):aa:=c5.rec (fun _ _=>AC) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) AB (AA (Fo f e h g a a.tt a.lo a.hi d c [] b) (Fp f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AC (ble l e)) j b k
def Fq (e:ℕ)(f g:H8)(i:c5)(a:W N)(j:ℕ):aa:=c5.rec (fun _ _=>AC) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) AB (Av e f g d d.tt d.lo d.hi b c [] a)) i a j
def T7 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->c5->aa):H8:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA AC (z6 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;v6 b m e g h f (xor f h) k l fun i=>AD AC (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def T9 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->c5->aa):H8:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA AC (z7 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;v7 b n e g h f (xor f h) l m fun i=>AD AC (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Dm (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->c5->aa)(p:c5):aa:=let m:=T7 b g c s a;let n:=T9 r b g c s a;AA (c5.rec AC (fun d _ _ _ _ k _=>AA (x9 o (fun d l _ _ i f j h e q=>AA AC (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA AC (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Fr b o m n k [d] d.s0) AB (Av b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Fq b m n p [] 0) (beq o 0)
def U2 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->c5->aa):i2:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA AC (z6 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;v6 a p e i j f (xor f j) l m fun d=>AD AC (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def U5 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->c5->aa):i2:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA AC (z7 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;v7 a q e i j f (xor f j) m n fun d=>AD AC (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Ef (n f b:ℕ)(i:ℕ->ℕ->ℕ->c5->aa)(a0 b0 a:N)(j:ℕ)(p o:W N)(h:c5)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA AC (let d:=land q e;let g:=xor e d;AA AC (AA AC (z6 v a0 b0 p o h fun r u l c0 y=>v6 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD AC (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (Y5 n d e g a p o h)) (A4 n j d g a.s0 a.a0)) (beq (land c f) f)
def Ej (s n f b:ℕ)(i:ℕ->ℕ->ℕ->c5->aa)(b0 c0 a:N)(j:ℕ)(p o:W N)(h:c5)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA AC (let d:=land q e;let g:=xor e d;AA AC (AA AC (z7 s w b0 c0 p o h fun r v l d0 z=>v7 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD AC (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (Y5 n d e g a p o h)) (A4 n j d g a.s0 a.a0)) (beq (land c f) f)
def Lk (f d c:ℕ)(b:ℕ->ℕ->ℕ->c5->aa)(k l:N)(z y:W N)(u:c5)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA AC (let g:=land p h;AA AC (z6 x k l z y u fun r w o d0 b0=>v6 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD AC (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Lp (u f d c:ℕ)(b:ℕ->ℕ->ℕ->c5->aa)(k l:N)(a0 z:W N)(v:c5)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA AC (let g:=land p h;AA AC (z7 u y k l a0 z v fun r x o e0 c0=>v7 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD AC (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def N1 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->c5->aa)(k:ℕ->ℕ->ℕ->c5->aa)(t:ℕ->ℕ->ℕ->ℕ->c5->aa):i2:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA AC (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA AC (Lk f b a l p q n m h s c g j d) o) AB (AA AC (Ef f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) AB (AA AC (Ef f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) AB (AA AC (z6 s p q n m h fun y x u c0 a0=>let v:=land g d;v6 a s g j v d (xor d v) p q fun r=>AD AC (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def N3 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->c5->aa)(l:ℕ->ℕ->ℕ->c5->aa)(u:ℕ->ℕ->ℕ->ℕ->c5->aa):i2:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA AC (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA AC (Lp h f b a m q r o n i t c g k d) p) AB (AA AC (Ej h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) AB (AA AC (Ej h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) AB (AA AC (z7 h t q r o n i fun z y v d0 b0=>let w:=land g d;v7 a t g k w d (xor d w) q r fun s=>AD AC (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Fa (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->c5->aa)(m:ℕ->ℕ->ℕ->ℕ->c5->aa)(f:ℕ->ℕ->ℕ->c5->aa)(d:ℕ->ℕ->ℕ->ℕ->c5->aa)(j:c5):aa:=let n:=U2 c b i d;let o:=U5 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=N1 e c b i AC a f d;let q:=N3 h e c b i AC a f d;AD AC (fun s _=>Cv s (AA (y4 h e c g k i AB l a j) AB (x8 k p q j)) (fun r=>AA (y4 h e c g k i AB l a j) AB (Et e k r n o p q j)) (fun r v=>Eu e k r v n o p q j) (An e k n o j) j) (add (xor e t) 1)) (AA (y4 h e c g k i AB l a j) AB (x8 k (N1 e c b i AB a f d) (N3 h e c b i AB a f d) j)) (beq g e)
def Ev (g f b x:ℕ)(k:ℕ->ℕ->ℕ->c5->aa):i2:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA AC (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA AC (AA AC (z6 t q r n m j fun y s u z w=>v6 b t i o d e h q r fun l=>AD AC (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (S3 g d e h n m j)) (AA (beq (lor a h) g) AB (beq (lor a d) g))) (beq (land c f) f)
def Fd (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->c5->aa):i2:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA AC (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA AC (AA AC (z7 p u r s n m j fun z t v a0 x=>v7 b u i o d e h r s fun l=>AD AC (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (S3 g d e h n m j)) (AA (beq (lor a h) g) AB (beq (lor a d) g))) (beq (land c f) f)
def Z4 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->c5->aa)(f0:ℕ->ℕ->ℕ->c5->aa)(t0:c5):aa:=let b0 (k0:aa) (m n:N) (x r w q:ℕ) (p o:W N) (e:c5) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:N->ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=AA (z6 v m n p o e fun g l b g0 f=>v6 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (z7 j0 v m n p o e fun g l b g0 f=>v7 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA AC (let z:=sub c n.c;AA AC (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD AC (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) AB (AA AC (let y:=sub c m.c;AA AC (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD AC (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) AB (let s:=lor x r;AA AC (let u:=xor j i;AA AC (AA AC (d0 u fun d g l b g0 f=>AD AC (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (S3 h i j u p o e)) (AA (beq (lor s u) h) AB (beq (lor s i) h))) (beq (lor s j) h));x9 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA AC (b0 AC m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA AC (b0 AB m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Ez (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->c5->aa)(d:ℕ->ℕ->ℕ->c5->aa)(j:c5):aa:=AA (y4 g e c f i h AC a a j) AB (AA (An e i (Ev e c b h d) (Fd g e c b h d) j) (Z4 g e c b i h a d j) (beq f e))
def Am (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->c5->aa)(l:ℕ->ℕ->ℕ->ℕ->c5->aa)(h:ℕ->ℕ->ℕ->ℕ->c5->aa)(u0:aa)(t u:N)(x0 v0:ℕ)(q0 p0:W N)(j0:c5)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:N->ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (z6 m0 t u q0 p0 j0 fun c g b c0 d=>v6 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (z7 s0 m0 t u q0 p0 j0 fun c g b c0 d=>v7 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA AC (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=c5.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD AC (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA AC (k0 a.tt i (lor a.s0 q) f) (T6 y f)) s) (add i 1)) (beq (land i e) e)) AB (AA AC (let w:=sub p u.c;AA AC (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=c5.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD AC (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) AB (AA AC (let v:=sub p t.c;AA AC (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=c5.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD AC (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) AB (AA AC (z fun a c g b c0 d=>AD AC (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def U3 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->c5->aa)(f:ℕ->ℕ->ℕ->c5->aa)(g:ℕ->ℕ->ℕ->ℕ->c5->aa)(h:ℕ->ℕ->ℕ->ℕ->c5->aa)(o:c5):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (y4 j s a x n i AB (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) AB (x8 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA AC (Am j s a b p m w f g h AC q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA AC (Am j s a b p m w f g h AB q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def N0 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->c5->aa)(d:ℕ->ℕ->ℕ->ℕ->c5->aa)(b1:c5):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:N) (z q:ℕ) (t s:W N) (l:c5) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:N->ℕ->ℕ->ℕ->ℕ->c5->aa):aa:=let r0:=xor h0 g0;AA (z6 x i j t s l fun f k c k0 g=>v6 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (z7 u0 x i j t s l fun f k c k0 g=>v7 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA AC (let p:=sub (sub e i.c) j.c;AA AC (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=c5.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD AC (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) AB (AA AC (let b0:=sub e j.c;AA AC (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=c5.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD AC (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) AB (AA AC (let a0:=sub e i.c;AA AC (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=c5.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD AC (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) AB (AA AC (e0 fun b f k c k0 g=>AD AC (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));x9 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA AC (i0 AC i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA AC (i0 AB i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure tC where
 fTight:ℕ->ℕ->ℕ->c5->aa
 fMono :ℕ->ℕ->ℕ->ℕ->c5->aa
 fD0   :ℕ->ℕ->ℕ->c5->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->c5->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->c5->aa
def h6 (e b g i f:ℕ):ℕ->tC:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>H2 AC e b g d,fun _ _ _ _ d=>H2 AC e b g d,fun _ _ _ d=>H2 AB e b g d,fun _ _ _ _ d=>H2 AB e b g d,fun _ _ _ _ d=>H2 AB e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA AC (Dm e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA AC (N0 e i f c j m k l h.fTight h.fMono d) (beq a i)) AB (AA AC (J7 b d) (beq m 1)),fun k l a d=>Ez e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Fa e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (U3 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) AB (AA AC (J7 b d) (beq m 1))⟩)
def g1 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W N):aa:=AD (n9 j ws) (fun g _=>AD (B2 nb j l ws) (fun h _=>AD (y6 nb m j l ws) (fun i _=>let d:=h6 m j l o n (succ i);let c:=Ax ws;let b:=succ (succ (succ i));AA (AA AC (Ff ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) AB (n9 j ws)) h) g) k
def D0 (a:ℕ)(e d:aa)(b c:ℕ)(f:W N):W j7:=if e then (if beq (d8 AC f) a then [⟨b,c,f⟩] else []) else if d then (if l4 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def q3 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W N)(g h:N)(f0 g0 t:ℕ)(d0 y:W N)(e:aa):W j7:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !m8 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then K0 x k a0 else J6 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:N:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (d8 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then D0 c AC (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||A4 c f i o g.s0 g.a0) then D0 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||A4 c f i o h.s0 h.a0) then D0 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then D0 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def H1 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(sa:ℕ)(j:W N) :
  W N->W N->ℕ->W j7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=g3 d b
  let r:=f1 j k g
  q3 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  q3 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  H1 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def p6 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=g3 d a
  H1 g i f d e sz ls pz ws a sa h rest [] preCut ++
  p6 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def K1 (i e a:ℕ)(b m p q:ℕ)(r:W N)(d:N)(f:ℕ)(s k:W N):W j7:=let g:=xor i d.tt;if !F1 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !y3 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:N:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (d8 AC k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def v5 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j7
 | [],_,_=>[]
 | a::post,i,e =>
  K1 h j g f sz ls pz ws a e (i.reverse++post) post ++
  v5 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def v4 (d e b g:ℕ)(c:aa×j7):W (aa×j7):=let f:=Ax c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (d8 AC c.2.ws) e then (p6 d e b AC a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AC,s)) else [] else (p6 d e b AB a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AB,s))++(v5 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AC,s))
lemma Ls {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=AB then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma kH (d:ℕ)(e g:aa)(i h:ℕ)(c:W N)(f:j7->aa):(D0 d e g i h c).any f=if e then (beq (d8 AC c) d&&f ⟨i,h,c⟩) else if g then (l4 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold D0;cases e<;>cases g<;>cases beq (d8 AC c) d<;>cases l4 d c<;>simp
lemma De (f a b:N)(d e c:W N):d8 AC (f::a::b::f1 d e c)=lor (d4 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f1,n1,w7,C5,T1,g3,j1];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d8 AC d).testBit r<;>cases (d8 AC e).testBit r<;>cases (d8 AC c).testBit r<;>rfl
lemma Z0 (f a:N)(d e c:W N):d8 AC (f::a::f1 d e c)=lor (lor (lor (lor (d4 d) (d4 e)) (d4 c)) f.s0) a.s0:=by
 simp only[f1,n1,w7,C5,T1,g3,j1];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d8 AC d).testBit r<;>cases (d8 AC e).testBit r<;>cases (d8 AC c).testBit r<;>rfl
lemma G7 {x:N}{c m r:W N}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[bR,ci] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma w9 {c a b z:ℕ}(h:m8 c a b z=AB)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (Ad ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma O4 {c a b z:ℕ}(h:c < z):m8 c a b z=AB:=(Ad ..).mpr (inr (inr (inr h)))
lemma Mc {c a b z:ℕ}(h:b=c):m8 c a b z=AB:=(Ad ..).mpr (inr (inr (inl h)))
lemma gL (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(l:W N)(P:j7->aa):∀ j g,(H1 q v i d e sz ls pz ws a (g3 d a) l j g (lor (d8 d l) (d8 d g))).any P=AB<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(q3 q v i d e sz ls pz ws a b (g3 d a) (g3 d b) (lor (d8 d l) (d8 d (o++g))) (f1 l (o++g) c) c t).any P=AB:=by have z:∀ (p m:W N) (b:N),lor (lor (d8 d p) (d8 d m)) (g3 d b)=lor (d8 d p) (d8 d (b::m)):=fun p m b=>by{change (d8 d p|||d8 d m)|||g3 d b=d8 d p|||(g3 d b|||d8 d m);rw[bc,bd (d8 d m) (g3 d b)]};intro j;induction j with | nil=>intro _;simp only[H1,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[H1,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,AC,by simpa using h1⟩};{exact⟨[],b,c,rfl,AB,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases G7 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma G2 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W N)(P:j7->aa):∀ l f,(p6 p r j d i sz ls pz ws l f (d8 d f)).any P=AB<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(q3 p r j d i sz ls pz ws a b (g3 d a) (g3 d b) (lor (d8 d (m++f)) (d8 d g)) (f1 (m++f) g c) c o).any P=AB:=by have q:∀ (x:N) (v:W N),lor (d8 d v) (g3 d x)=d8 d (x::v):=fun x v=>bd _ _;have h0:∀ f:W N,d8 d f=lor (d8 d f) (d8 d []):=fun f=>by{change d8 d f=d8 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[p6,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[p6,any_append,ad,q,ih (a::f)];rw[h0 f,gL];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases G7 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ci] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma Aq (x:N)(c:W N):lor (f5 c) x.s1=f5 (x::c):=bd _ _
lemma O9 (x:N)(c:W N):lor (d4 c) x.s0=d4 (x::c):=bd _ _
lemma D3 (p m:W N)(x:N):lor (lor (f5 p) (f5 m)) x.s1=lor (f5 p) (f5 (x::m)):=by change (f5 p|||f5 m)|||x.s1=f5 p|||(x.s1|||f5 m);rw[bc,bd (f5 m) x.s1]
lemma D2 (p m:W N)(x:N):lor (lor (d4 p) (d4 m)) x.s0=lor (d4 p) (d4 (x::m)):=by change (d4 p|||d4 m)|||x.s0=d4 p|||(x.s0|||d4 m);rw[bc,bd (d4 m) x.s0]
lemma Ap (p:W N):f5 p=lor (f5 p) (f5 []):=by change f5 p=f5 p|||0;simp
lemma Ao (p:W N):d4 p=lor (d4 p) (d4 []):=by change d4 p=d4 p|||0;simp
lemma oE (a:N):a.s1=f5 [a]:=by change a.s1=a.s1|||0;simp
lemma oD (a:N):a.s0=d4 [a]:=by change a.s0=a.s0|||0;simp
lemma K3 {x y:ℕ}(h:ble x y=AC):y < x:=by by_contra d;rw[ble_eq.mpr (cn d)] at h;cases h
lemma E7 {x y:ℕ}(h:y < x):ble x y=AC:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma o3 {x y:ℕ}(h:x≠y):beq x y=AC:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma U1 {x y:ℕ}(h:x<=y):ble (sub x 1) y=AB:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev g2 (d:ℕ)(a:aa)(b c:N):N:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma G3 (e c d i f m l j:ℕ)(g:W N)(h:g.length=m+3):(h6 e c d i f m).fTight l j (d4 g) (b5 g)=g1 e c d i f (m+2) AC l j g/\(h6 e c d i f m).fTight l j (d4 g) (b5 g)=g1 e c d i f (m+2) AB l j g:=by cases m with | zero =>{change H2 AC e c d (b5 g)=y6 AC e c d g/\H2 AC e c d (b5 g)=y6 AB e c d g;rw[T5];exact⟨rfl,kC e c d h⟩} | succ m =>{have r:n9 c g=AC:=by{rw[J8];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=AB:=beq_eq.mpr (by omega);constructor<;>(unfold g1;dsimp only;rw[J9,D1,r,o,p])}
lemma G6 (g c e i f m r q:ℕ)(d:W N)(h:d.length<=m+2):(h6 g c e i f m).fMono r q d.length (d4 d) (b5 d)=g1 g c e i f (m+2) AC r q d:=by cases m with | zero=>exact T5 AC g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AC:=o3 (by omega);unfold g1;dsimp only;rw[J9,D1,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=AB:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ AB (AA (motive:=fun _=>aa) AC (J7 c (b5 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AB (AA (motive:=fun _=>aa) AC (J7 c (b5 d)) (beq d.length 1))) AB (n9 c d);rw[j];dsimp only;rw[N2 c l];cases n9 c d<;>rfl};{have j:beq d.length 1=AC:=o3 l;have t:n9 c d=AC:=by{rw[J8];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma T4 (f c d i e m q p:ℕ)(g:W N)(h:g.length=m+2):(h6 f c d i e m).fD0 q p (d4 g) (b5 g)=g1 f c d i e (m+2) AB q p g:=by cases m with | zero=>exact T5 AB f c d g | succ m =>{have s:n9 c g=AC:=by{rw[J8];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=AC:=o3 (by omega);have o:beq g.length (succ (succ (succ m)))=AB:=beq_eq.mpr (by omega);unfold g1;dsimp only;rw[J9,D1,s,l,j,o]}
lemma Dz (g c d i f m r q:ℕ)(e:W N)(h:e.length=m+1):(h6 g c d i f m).fD1 r q (d4 e) (f4 e) (b5 e)=g1 g c d i f (m+2) AB r q e:=by cases m with | zero=>exact T5 AB g c d e | succ m =>{have t:n9 c e=AC:=by{rw[J8];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=AC:=o3 (by omega);have j:beq e.length (succ (succ (succ m)))=AC:=o3 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=AB:=beq_eq.mpr (by omega);unfold g1;dsimp only;rw[J9,D1,t,o,l,j,p]}
lemma Lo (g c e i f m t s:ℕ)(d:W N)(h:d.length<=m):(h6 g c e i f m).fD2 t s d.length (d4 d) (b5 d)=g1 g c e i f (m+2) AB t s d:=by cases m with | zero=>exact T5 AB g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AC:=o3 (by omega);have l:beq d.length (succ (succ (succ m)))=AC:=o3 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=AC:=o3 (by omega);unfold g1;dsimp only;rw[J9,D1,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=AB:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ AB (AA (motive:=fun _=>aa) AC (J7 c (b5 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AB (AA (motive:=fun _=>aa) AC (J7 c (b5 d)) (beq d.length 1))) AB (n9 c d);rw[p];dsimp only;rw[N2 c q];cases n9 c d<;>rfl};{have p:beq d.length 1=AC:=o3 q;have y:n9 c d=AC:=by{rw[J8];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma C2 (o:ℕ)(k2:W N)(y v:q7):let S1 p m:=lor (f5 p) (f5 m);let S0 p m:=lor (d4 p) (d4 m);let Hit a b e c d:=(m8 o a.tt b.tt (land a.tt b.tt)=AB/\y a b (S1 e c) (f5 d) (S0 e c) (d4 d) e c (b5 d) (land a.tt b.tt)=AB)\/(m8 o a.tt b.tt (lor a.tt b.tt)=AB/\v a b (S1 e c) (f5 d) (S0 e c) (d4 d) e c (b5 d) (lor a.tt b.tt)=AB);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(x9 o y v (b5 k2)=AB->Ex)/\((k2.map N.tt).Nodup->Ex->x9 o y v (b5 k2)=AB):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases G7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases G7 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(D6 y v a e (b5 f) c (S1 e c) (S0 e c)=AB<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[D6,b5,d2] | cons b d ih =>{intro c o0;unfold D6 at ih ⊢;dsimp only[b5];rw[i3,i3,ad,ad,s];dsimp only[S1,S0];rw[D3,D2,ih (b::c) o0];have hp:∀ t,m8 o a.tt b.tt t=AB:=fun t=>(Ad ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(R5 o y v a e (b5 f) c (S1 e c) (S0 e c)=AB<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[R5,b5,d2] | cons b d ih =>{intro c g l e1;unfold R5 at ih ⊢;dsimp only[b5];rw[i3,ad,s];dsimp only[S1,S0];rw[D3,D2,ih (b::c) g l e1];apply or_congr_left;simp only[o6,mK,Hit,S1,S0];by_cases e4:beq b.tt o=AB;{simp only[e4,i8,ad,Mc (beq_eq.mp e4),true_and]};{simp only[e4,k8];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[k8,O4 (K3 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (w9 i g l e2) (Nat.not_lt.mpr (le_trans (M8 a.tt b.tt) e1));exact h2}};{simp only[i8,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (w9 i g l e2) (Nat.not_lt.mpr (le_trans (M8 a.tt b.tt) e1))};{exact absurd (w9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(R4 o y v a e (b5 f) c (S1 e c) (S0 e c)=AB<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[R4,b5,d2] | cons b d ih =>{intro c g l e3;unfold R4 at ih ⊢;dsimp only[b5];rw[i3,i3,ad,ad,s];dsimp only[S1,S0];rw[D3,D2,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:m8 o a.tt b.tt (lor a.tt b.tt)=AB:=O4 (lt_of_lt_of_le e3 (Z2 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[o6];by_cases e4:beq b.tt o=AB;{simp only[e4,i8,Mc (beq_eq.mp e4),true_and]};{simp only[e4,k8];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[k8];cases l1:ble (land a.tt b.tt) o;{simp only[k8,O4 (K3 l1),true_and]};{simp only[i8,ac,false_iff];rintro⟨i,_⟩;exact absurd (w9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[i8,ac,false_iff];rintro⟨i,_⟩;exact absurd (w9 i g l e2) (Nat.not_lt.mpr (le_trans (Dh a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(I1 o v a e (b5 f) c (S1 e c) (S0 e c)=AB->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->I1 o v a e (b5 f) c (S1 e c) (S0 e c)=AB):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold I1;simp only[b5];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (j2 d))) o;{simp only[c3,i3,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[o6] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,k8] at h1;exact inr ⟨O4 (K3 q),h1⟩};{simp only[q,i8,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[D3,D2] at h2;exact inr (ih1 h2)}};{simp only[c3,o6,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (w9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (M8 a.tt c2.tt) e1))};{exact w9 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (j2 d))) o=AC:=E7 (lt_of_lt_of_le m0 (iW b2));simp only[c3,i3,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[o6];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (w9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (M8 a.tt b.tt) e1))};{simp only[E7 (w9 i g l (b1 b (by simp))),k8];exact h2}};{right;dsimp only[S1,S0];rw[D3,D2];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(H6 v a e (b5 f) c (S1 e c) (S0 e c)=AB<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (f5 d) (S0 e (m1++c)) (d4 d) e (m1++c) (b5 d) (lor a.tt b.tt)=AB):=by{intro a e f;induction f with | nil=>intro c _;simp only[H6,b5,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold H6 at ih ⊢;dsimp only[b5];rw[i3,ad];dsimp only[S1,S0];rw[D3,D2,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases G7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(I0 o y v a e (b5 f) c (S1 e c) (S0 e c)=AB->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->I0 o y v a e (b5 f) c (S1 e c) (S0 e c)=AB):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:N,m8 o a.tt x.tt (lor a.tt x.tt)=AB:=fun x=>O4 (lt_of_lt_of_le e3 (Z2 a.tt x.tt));unfold I0;simp only[b5];constructor;{intro h;cases c3:ble (lor b.tt (j2 d)) o;{simp only[c3,i3,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[o6] at h1;cases p2:ble b.tt o;{simp only[p2,k8] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,k8] at h1;exact inl ⟨O4 (K3 l1),h1⟩};{simp only[l1,i8,ac] at h1}};{simp only[p2,i8,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[D3,D2] at h3;exact inr (ih1 h3)}};{simp only[c3,i3,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[D3,D2] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (j2 d)) o;{simp only[i3,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[o6];have s1:=w9 i g l (b1 b (by simp));simp only[E7 (lt_of_lt_of_le s1 (Dh a.tt b.tt)),E7 s1,k8];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[D3,D2];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Kx b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (f5 j) (S0 e (m1++c)) (d4 j) e (m1++c) (b5 j) (lor a.tt c2.tt)=AB:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (w9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Dh a.tt c2.tt) hble_b'))};{exact h2}};simp only[i3,ad];rcases G7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[D3,D2];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(I2 y v (b5 f) r (f5 r) (d4 r)=AB<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[I2,b5,d1] | cons a a1 ih=>intro r o0;unfold I2 at ih ⊢;dsimp only[b5];rw[i3,ad,b0,Aq,O9,ih (a::r) o0,Ap r,Ao r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(P5 o y v (b5 f) r (f5 r) (d4 r)=AB<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[P5,b5,d1] | cons a a1 ih =>{intro r g;unfold P5 at ih ⊢;dsimp only[b5];rw[i3,ad,b0,Aq,O9,ih (a::r) g,Ap r,Ao r,o6];apply or_congr_left;by_cases h4:beq a.tt o=AB;{simp only[h4,i8];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,k8];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (K3 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(I3 o y v (b5 f) r (f5 r) (d4 r)=AB->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->I3 o y v (b5 f) r (f5 r) (d4 r)=AB):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold I3;simp only[b5];constructor;{intro h;cases c3:ble (lor a2.tt (j2 a0)) o;{simp only[c3,i3,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[Ap r,Ao r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (K3 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Aq,O9] at h2;exact inr (ih1 h2)}};{simp only[c3,o6,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (j2 a0)) o=AC:=by{apply E7;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (w9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (M8 r1.tt c2.tt) (Kx k0))};{exact lt_of_lt_of_le (w9 i g (b1 r1 k0) (b1 c2 k3)) (iX k0 k3)}};simp only[c3,i3,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with i7 | s0;{left;rw[Ap r,Ao r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (K3 q)).2 (fun z hz=>b1 z (by simp[hz])) i7};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) i7}};{right;rw[Aq,O9];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold x9;rw[o6];by_cases h0:beq o 0=AB;{simp only[h0,i8];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,k8];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[b5];rw[o6];by_cases h4:beq a.tt o=AB;{simp only[h4,i8];rw[i3,ad,<- r0,b0,oE,oD];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,k8];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma w5 (j:ℕ)(p o:i2)(z:W N):x8 j p o (b5 z)=x9 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (b5 z):=by let v:q7:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:q7:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,n6 p o a c (b5 d) m e=D6 v r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[n6,D6,b5] at f ⊢;rw[f]};have hL:∀ a c d m e i,Is j p o a c (b5 d) m e=R5 j v r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Is,R5,b5] at f ⊢;rw[f]};have hG:∀ a c d m e i,Ir j p o a c (b5 d) m e=R4 j v r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Ir,R4,b5] at f ⊢;rw[f]};have a3:∀ a c d m e i,p9 j o a c (b5 d) m e=I1 j r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[p9,I1,b5] at f ⊢;rw[f]};have y:∀ a c d m e i,H5 o a c (b5 d) m e=H6 r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[H5,H6,b5] at f ⊢;rw[f]};have a4:∀ a c d m e i,o7 j p o a c (b5 d) m e=I0 j v r a c (b5 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[o7,I0,b5] at f ⊢;rw[f,y]};have a2:∀ d c e i,F2 p o (b5 d) c e=I2 v r (b5 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[F2,I2,b5] at f ⊢;rw[f,hF]};have a1:∀ d c e i,V7 j p o (b5 d) c e=P5 j v r (b5 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[V7,P5,b5] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,F3 j p o (b5 d) c e=I3 j v r (b5 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[F3,I3,b5] at f ⊢;rw[f,a4,a3]};unfold x8 x9;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[b5];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma G4 (e c d:aa):AA (motive:=fun _=>aa) e (AA e AB d) c=AA (motive:=fun _=>aa) e AB (AA AC d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Kl (d b c:aa):AA (motive:=fun _=>aa) (AA d AB c) d b=AA (motive:=fun _=>aa) d AB (AA c AC b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev k6 (d:ℕ)(c:aa)(e:i2):i2:=fun a b p1 s1 pre mid post tt=>AA AC (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev B3 (e d:ℕ)(c:aa)(g f:i2):i2:=fun a b p1 s1 pre mid post tt=>AA (AA (k6 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev y7 (d e f:ℕ)(c:aa)(g h:i2):i2:=fun a b p1 s1 pre mid post tt=>AA (AA (k6 d c g a b p1 s1 pre mid post tt) (AA (k6 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (k6 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma U7 (v:ℕ)(a:N)(r j o i:i2)(f d m:W N)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(n6 r j a f (b5 d) m h=n6 o i a f (b5 d) m h)/\(p9 v j a f (b5 d) m h=p9 v i a f (b5 d) m h)/\(o7 v r j a f (b5 d) m h=o7 v o i a f (b5 d) m h):=by have cF:∀ d m h,n6 r j a f (b5 d) m h=n6 o i a f (b5 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[n6,b5] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,p9 v j a f (b5 d) m h=p9 v i a f (b5 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[p9,b5] at l ⊢;rw[l,z]};have y:∀ d m h,H5 j a f (b5 d) m h=H5 i a f (b5 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[H5,b5] at l ⊢;rw[l,z]};have a1:∀ d m h,o7 v r j a f (b5 d) m h=o7 v o i a f (b5 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[o7,b5] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma N7 (c j:ℕ)(l h:i2)(a:N)(e d m:W N)(f:ℕ):(F6 c l h a a.tt a.lo a.hi e (b5 d) m f=n6 (k6 c AC l) (k6 c AB h) a e (b5 d) m f)/\(P3 c j h a a.tt a.lo a.hi e (b5 d) m f=p9 j (k6 c AB h) a e (b5 d) m f)/\(P2 c j l h a a.tt a.lo a.hi e (b5 d) m f=o7 j (k6 c AC l) (k6 c AB h) a e (b5 d) m f):=by have r:∀ d m f,F6 c l h a a.tt a.lo a.hi e (b5 d) m f=n6 (k6 c AC l) (k6 c AB h) a e (b5 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[F6,n6,b5,k6] at i ⊢;rw[i,G4]};have p:∀ d m f,P3 c j h a a.tt a.lo a.hi e (b5 d) m f=p9 j (k6 c AB h) a e (b5 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[P3,p9,b5,k6] at i ⊢;rw[i,G4,Kl]};have o:∀ d m f,Ai c h a a.tt a.lo a.hi e (b5 d) m f=H5 (k6 c AB h) a e (b5 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[Ai,H5,b5,k6] at i ⊢;rw[i,G4]};have q:∀ d m f,P2 c j l h a a.tt a.lo a.hi e (b5 d) m f=o7 j (k6 c AC l) (k6 c AB h) a e (b5 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[P2,o7,b5,k6] at i ⊢;rw[i,o,G4,G4]};exact⟨r d m f,p d m f,q d m f⟩
lemma Ac (c f:ℕ)(i h:i2)(m:W N):An c f i h (b5 m)=x8 f (k6 c AC i) (k6 c AB h) (b5 m):=by have r:∀ d e j,Gc c i h (b5 d) e j=F2 (k6 c AC i) (k6 c AB h) (b5 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Gc,F2,b5] at l ⊢;rw[l,(N7 c f i h a _ g [] _).1]};have p:∀ d e j,Gd c f i h (b5 d) e j=V7 f (k6 c AC i) (k6 c AB h) (b5 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Gd,V7,b5] at l ⊢;rw[l,(N7 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Ge c f i h (b5 d) e j=F3 f (k6 c AC i) (k6 c AB h) (b5 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Ge,F3,b5] at l ⊢;rw[l,(N7 c f i h a _ g [] _).2.1,(N7 c f i h a _ g [] _).2.2]};unfold An x8;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[b5];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(N7 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Dr (h j v:ℕ)(hA r z p:i2)(a:N)(f d m:W N)(i:ℕ):let o:i2:=fun x b y s e c q t=>AA (k6 h AC hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:i2:=fun x b y s e c q t=>AA (k6 h AB r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(A6 h v hA r z p a a.tt a.lo a.hi f (b5 d) m i=n6 o l a f (b5 d) m i)/\(K7 h j v r p a a.tt a.lo a.hi f (b5 d) m i=p9 j l a f (b5 d) m i)/\(F0 h j v hA r z p a a.tt a.lo a.hi f (b5 d) m i=o7 j o l a f (b5 d) m i):=by intro o l;have hF:∀ d m i,A6 h v hA r z p a a.tt a.lo a.hi f (b5 d) m i=n6 o l a f (b5 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[A6,n6,b5,o,l,k6] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[i3,Bool.or_assoc]};have a0:∀ d m i,F0 h j v hA r z p a a.tt a.lo a.hi f (b5 d) m i=o7 j o l a f (b5 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[F0,o7,b5,o,l,k6] at ih ⊢;rw[ih];cases ble (lor b.tt (j2 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[i3,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Lr (e h j o:ℕ)(r l y t:i2)(ws:W N):Eu e h j o r l y t (b5 ws)=x8 h (y7 e j o AC r y) (y7 e j o AB l t) (b5 ws):=by set s:=y7 e j o AC r y;set m:=y7 e j o AB l t;have v:∀ a c d f,(beq a.tt j=AC->beq a.tt o=AC->F6 e r l a a.tt a.lo a.hi c (b5 d) [] f=n6 s m a c (b5 d) [] f/\P3 e h l a a.tt a.lo a.hi c (b5 d) [] f=p9 h m a c (b5 d) [] f/\P2 e h r l a a.tt a.lo a.hi c (b5 d) [] f=o7 h s m a c (b5 d) [] f)/\(beq a.tt j=AC->beq a.tt o=AB->A6 e j r l y t a a.tt a.lo a.hi c (b5 d) [] f=n6 s m a c (b5 d) [] f/\K7 e h j l t a a.tt a.lo a.hi c (b5 d) [] f=p9 h m a c (b5 d) [] f/\F0 e h j r l y t a a.tt a.lo a.hi c (b5 d) [] f=o7 h s m a c (b5 d) [] f)/\(beq a.tt j=AB->A6 e o r l y t a a.tt a.lo a.hi c (b5 d) [] f=n6 s m a c (b5 d) [] f/\K7 e h o l t a a.tt a.lo a.hi c (b5 d) [] f=p9 h m a c (b5 d) [] f/\F0 e h o r l y t a a.tt a.lo a.hi c (b5 d) [] f=o7 h s m a c (b5 d) [] f):=fun a c d f=>⟨fun i p=>let z:=N7 e h r l a c d [] f;let hc:=U7 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y7];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,y7];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Dr e h j r l y t a c d [] f;let hc:=U7 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y7];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,y7];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Dr e h o r l y t a c d [] f;let hc:=U7 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y7];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,y7];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Fj e j o r l y t (b5 d) c f=F2 s m (b5 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fj,F2,b5] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Fk e h j o r l y t (b5 d) c f=F3 h s m (b5 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fk,F3,b5] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Eu x8;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[b5];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Lq (e h i:ℕ)(t r o l:i2)(y:W N):Et e h i t r o l (b5 y)=x8 h (B3 e i AC t o) (B3 e i AB r l) (b5 y):=by set p:=B3 e i AC t o;set m:=B3 e i AB r l;have s:∀ a c d f,(beq a.tt i=AC->A6 e i t r o l a a.tt a.lo a.hi c (b5 d) [] f=n6 p m a c (b5 d) [] f/\K7 e h i r l a a.tt a.lo a.hi c (b5 d) [] f=p9 h m a c (b5 d) [] f/\F0 e h i t r o l a a.tt a.lo a.hi c (b5 d) [] f=o7 h p m a c (b5 d) [] f)/\(beq a.tt i=AB->n6 o l a c (b5 d) [] f=n6 p m a c (b5 d) [] f/\p9 h l a c (b5 d) [] f=p9 h m a c (b5 d) [] f/\o7 h o l a c (b5 d) [] f=o7 h p m a c (b5 d) [] f):=fun a c d f=>⟨fun j=>let z:=Dr e h i t r o l a c d [] f;let hc:=U7 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,B3];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,B3];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>U7 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,B3];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,B3];rw[j])⟩;have a1:∀ d c f,Fh e i t r o l (b5 d) c f=F2 p m (b5 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Fh,F2,b5] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Fi e h i t r o l (b5 d) c f=F3 h p m (b5 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Fi,F3,b5] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Et x8;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[b5];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Kd (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->c5->aa)(ws:W N):Dm v h l f y pz e (b5 ws)=x9 y (fun a b _ _ r i c s j z=>AA AC (T7 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA AC (T9 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (b5 ws):=by let dA:=T7 h l f pz e;let dO:=T9 v h l f pz e;let fA:q7:=fun a b _ _ r i c s j z=>AA AC (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:q7:=fun a b _ _ r i c s j z=>AA AC (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,Av h dA dO a a.tt a.lo a.hi c (b5 d) m o=D6 fA fO a c (b5 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Av,D6,b5] at p ⊢;rw[p]};have a3:∀ a c d m t o,Fp h y dO a a.tt a.lo a.hi c (b5 d) m o=I1 y fO a c (b5 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Fp,I1,b5] at p ⊢;rw[p,G4,Kl]};have a0:∀ a c d m t o,Es h dO a a.tt a.lo a.hi c (b5 d) m o=H6 fO a c (b5 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Es,H6,b5] at p ⊢;rw[p,G4]};have a4:∀ a c d m t o,Fo h y dA dO a a.tt a.lo a.hi c (b5 d) m o=I0 y fA fO a c (b5 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Fo,I0,b5] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Fq h dA dO (b5 d) c o=I2 fA fO (b5 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Fq,I2,b5] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Fr h y dA dO (b5 d) c o=I3 y fA fO (b5 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Fr,I3,b5] at p ⊢;rw[p,a4,a3]};unfold Dm x9;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[b5];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Kv (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->c5->aa):∀ l i,N9 o p m j y v e g f (b5 l) i (d4 i)=AB<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=AB/\Z7 o p m y v e g f a (d++i) (d4 (d++i)) (d4 c) (b5 c)=AB:=by intro l;induction l with | nil=>intro i;simp only[N9,b5,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold N9 at z ⊢;dsimp only[b5];rw[G4,i3,ad,O9,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Du h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases G7 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ci] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (jV r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma La (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->c5->aa){ws e c:W N}{a:N}(h:ws=e.reverse++a::c):Z7 d m f ls t g j i a e (d4 e) (d4 c) (b5 c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (d4 e) (d4 c)) a.a0;let r:=e.reverse++c;let v:N:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;F1 ls a.tt q&&beq (land p f) f&&y3 d q ws&&((beq o m&&j q p (d4 (v::r)) (b5 (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (d4 (v::a::r)) (b5 (v::a::r))))):=by
 have hc:(ws.map N.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map N.tt).contains (xor d a.tt)||(c.map N.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>rfl
 unfold Z7 y3;dsimp only;rw[El,Db,Aj,hc];simp only[f1,BK,cg,List.map_nil,List.contains_nil,CC];cases F1 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>simp only[BD,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (f5 (e.reverse++c))=f5 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (d4 (e.reverse++c))=d4 (a::(e.reverse++c)):=rfl
   have s:lor (f4 (e.reverse++c)) (land a.s1 (f5 (e.reverse++c)))=f4 (a::(e.reverse++c)):=by
    rw[<- C3];change f4 _|||(a.s1&&&g5 _)=(a.s1&&&g5 _)|||f4 _;exact bd _ _
   have hq:lor a.tt (j2 (e.reverse++c))=j2 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA AC c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[i3,a3];have a4:∀ (w:N) (l:W N),lor w.s0 (d4 l)=d4 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (d4 e) (d4 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (d4 e) (d4 c)) a.a0) a.s0) m<;>simp only[ai,BD,ak,CC,CD,bh,Bool.or_comm]<;>rfl
lemma C6 {d e c:W N}:lor (lor (f5 d) (f5 e)) (f5 c)=f5 (f1 d e c):=by simp only[f1,O1,C5,T1,j1,bc]
lemma A8 {d e c:W N}:lor (lor (d4 d) (d4 e)) (d4 c)=d4 (f1 d e c):=by simp only[f1,n1,C5,T1,j1,bc]
def m3 (b:ℕ)(a:aa)(c d:N):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def l9 (c b:ℕ)(a:aa)(e f:N)(d:W N):aa:=if a then K0 c (g2 b a e f).tt d else J6 (g2 b a e f).tt d
lemma H3 (c t:aa):AA AC t c=(c&&t):=by cases c<;>rfl
lemma Xt (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma E0 (w:N)(r:W N):c5.cons w (f5 r) (d4 r) (f4 r) (lor w.tt (j2 r)) (b5 r)=b5 (w::r):=rfl
lemma Lf (w x:N)(r:W N):lor (lor (f4 r) (land x.s1 (f5 r))) (land w.s1 (lor x.s1 (f5 r)))=f4 (w::x::r):=by change lor (lor (f4 r) (land x.s1 (f5 r))) (land w.s1 (f5 (x::r)))=_;rw[z9,z9]
lemma jR (w a b:N)(r:W N):lor (lor (lor (f4 r) (land b.s1 (f5 r))) (land a.s1 (lor b.s1 (f5 r)))) (land w.s1 (lor a.s1 (lor b.s1 (f5 r))))=f4 (w::a::b::r):=by change lor (lor (lor (f4 r) (land b.s1 (f5 r))) (land a.s1 (f5 (b::r)))) (land w.s1 (f5 (a::b::r)))=_;rw[z9,z9,z9]
lemma K4 {f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c)):(f1 d e c).length+2=f.length:=by rw[h];unfold f1;simp only[length_append,List.length_reverse,aF];omega
lemma G8 (c x:N)(r:W N):c5.cons c (lor x.s1 (f5 r)) (lor x.s0 (d4 r)) (lor (f4 r) (land x.s1 (f5 r))) (lor c.tt (lor x.tt (j2 r))) (c5.cons x (f5 r) (d4 r) (f4 r) (lor x.tt (j2 r)) (b5 r))=b5 (c::x::r):=by simp only[b5,z9];rfl
lemma Dq (c a b:N)(r:W N):c5.cons c (lor a.s1 (lor b.s1 (f5 r))) (lor a.s0 (lor b.s0 (d4 r))) (lor (lor (f4 r) (land b.s1 (f5 r))) (land a.s1 (lor b.s1 (f5 r)))) (lor c.tt (lor a.tt (lor b.tt (j2 r)))) (c5.cons a (lor b.s1 (f5 r)) (lor b.s0 (d4 r)) (lor (f4 r) (land b.s1 (f5 r))) (lor a.tt (lor b.tt (j2 r))) (c5.cons b (f5 r) (d4 r) (f4 r) (lor b.tt (j2 r)) (b5 r)))=b5 (c::a::b::r):=by have e:lor (f4 r) (land b.s1 (f5 r))=f4 (b::r):=z9 b r;have d:lor (f4 (b::r)) (land a.s1 (lor b.s1 (f5 r)))=f4 (a::b::r):=z9 a (b::r);simp only[e,d];rfl
lemma Jy {c:ℕ}{w x:N}{r:W N}(h:beq (lor (lor (d4 r) w.s0) x.s0) c=AB):d4 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||d4 _)=(d4 _|||_)|||x.s0;rw[bd x.s0 (d4 _),<- bc,bd _ (d4 _)]
lemma Kr {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+3):AA ((h6 f c d g e m).fMono l j i (d4 r) (b5 r)) ((h6 f c d g e m).fTight l j (d4 r) (b5 r)) (beq i (succ (succ (succ m))))=g1 f c d g e (m+2) AC l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact G6 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (G3 f c d g e m l j r (by omega)).1}
lemma Eh {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+1):AA ((h6 f c d g e m).fD2 l j i (d4 r) (b5 r)) ((h6 f c d g e m).fD1 l j (d4 r) (f4 r) (b5 r)) (beq (succ (succ i)) (succ (succ (succ m))))=g1 f c d g e (m+2) AB l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Lo f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Dz f c d g e m l j r (by omega)}
lemma Fl (j e:ℕ)(d:aa){ws f g c:W N}{a b:N}(s:ws=f.reverse++a::(g.reverse++b::c))(k:N->ℕ->ℕ->ℕ->ℕ->c5->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (z6 t a b f g (b5 c) fun v y p q o=>v6 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (z7 j t a b f g (b5 c) fun v y p q o=>v7 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(l9 j e d a b ws&&k (g2 e d a b) (f5 (f1 f g c)) (d4 (f1 f g c)) (f4 (f1 f g c)) (j2 (f1 f g c)) (b5 (f1 f g c))):=by cases d;{simp only[l9,g2,v6,k8];rw[S4 _ s]};{simp only[l9,g2,v7,i8];rw[S5 _ _ s]}
lemma Kb (l:ℕ)(i:W N)(y v:q7)(P:aa->N->N->W N->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (f5 d) (f5 e)) (f5 c) (lor (d4 d) (d4 e)) (d4 c) d e (b5 c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (f1 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,m8 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=AB/\P f a b (f1 d e c)=AB;(x9 l y v (b5 i)=AB->Ex)/\((i.map N.tt).Nodup->Ex->x9 l y v (b5 i)=AB):=by intro Ex;have ⟨h1,h2⟩:=C2 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨AC,j,(h AC d a e b c g).symm.trans p⟩};{exact⟨AB,j,(h AB d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h AC d a e b c g).trans m⟩};{exact inr ⟨j,(h AB d a e b c g).trans m⟩}}
def U0 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=g2 a b i j;let g:=m3 k b i j;beq (lor (d4 m) h.s0) f&&beq (land g a) a&&l9 c a b i j l&&g1 c d e f a (n+2) AC h.tt g (h::m)
def O2 (f b d e a m p o:ℕ)(h:aa)(i j:N)(q n:W N):aa:=let g:=g2 a h i j;let c:=m3 o h i j;let l:=lor (d4 n) g.s0;let k:=l9 f a h i j q;beq (land c a) a&&((beq l e&&k&&g1 f b d e a (m+2) AC g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&g1 f b d e a (m+2) AC g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&g1 f b d e a (m+2) AC g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&g1 f b d e a (m+2) AC g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def J5 (e f g b a o m:ℕ)(c:aa)(j k:N)(n l:W N):aa:=let d:=g2 a c j k;let h:=m3 m c j k;let i:=f5 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&l4 b (d::l)&&l9 e a c j k n&&g1 e f g b a (o+2) AB d.tt h (d::l)
def C7 (f d g b a o p:ℕ)(h:aa)(i j:N)(q m:W N):aa:=let c:=g2 a h i j;let e:=m3 p h i j;let l:=f5 m;let n:=lor (d4 m) c.s0;let k:=l9 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&l4 b (c::m)&&k&&g1 f d g b a (o+2) AB c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&g1 f d g b a (o+2) AB c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&g1 f d g b a (o+2) AB c.tt (sub e j.c) (c::j::m)))
def r3 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=g2 a b i j;let g:=m3 k b i j;beq (lor (f5 m) h.s1) f&&beq (land g a) a&&l9 c a b i j l&&g1 c d e f a (n+2) AB h.tt g (h::m)
def p5 (g d f b a p q:ℕ)(k h:aa)(i j:N)(r m:W N):aa:=let c:=g2 a h i j;let e:=m3 q h i j;let o:=f5 m;let n:=lor o c.s1;let l:=l9 g a h i j r;beq (land e a) a&&((beq n b&&l&&g1 g d f b a (p+2) AB c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&A4 b o c.s0 c.a0 i.s0 i.a0&&l4 b (c::i::m)&&l&&g1 g d f b a (p+2) AB c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&A4 b o c.s0 c.a0 j.s0 j.a0&&l4 b (c::j::m)&&l&&g1 g d f b a (p+2) AB c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&g1 g d f b a (p+2) AB c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def Ak (f b e c a n p o:ℕ)(h:aa)(i j:N)(q l:W N):aa:=let g:=g2 a h i j;let d:=m3 o h i j;let m:=lor (f5 l) g.s1;let k:=l9 f a h i j q;beq (land d a) a&&((beq m c&&k&&g1 f b e c a (n+2) AB g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&g1 f b e c a (n+2) AB g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&g1 f b e c a (n+2) AB g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then l4 c (g::i::j::l)&&g1 f b e c a (n+2) AB g.tt (sub (sub d i.c) j.c) (g::i::j::l) else g1 f b e c a (n+2) AB g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Ds {l f i g c m r:ℕ}(d:aa){s h j e:W N}{a b:N}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA AC ((if d then T9 l g c (shiftRight c 5) r (h6 l f i g c m).fTight else T7 g c (shiftRight c 5) r (h6 l f i g c m).fTight) a b h j (b5 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (d4 h) (d4 j)) (d4 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=U0 l f i g c m r d a b s (f1 h j e):=by have hr:=K4 o;have p:=(G3 l f i g c m (g2 c d a b).tt (m3 r d a b) (g2 c d a b::f1 h j e) (by simp;omega)).1;cases d;{simp only[U0,l9,m3,g2,T7,k8] at p ⊢;rw[A8];cases t:beq (lor (d4 (f1 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[S4 _ o];dsimp only[v6,Nat.add];have q:d4 (g2 c AC a b::f1 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[g2,k8] at q;rw[q] at p;rw[E0,p];simp};{simp only[U0,l9,m3,g2,T9,i8] at p ⊢;rw[A8];cases t:beq (lor (d4 (f1 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[S5 _ _ o];dsimp only[v7,Nat.add];have q:d4 (g2 c AB a b::f1 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[g2,i8] at q;rw[q] at p;rw[E0,p];simp}
lemma S9 {j f i l c m p:ℕ}(d:aa){t g h e:W N}{a b:N}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA AC ((if d then U5 j c (shiftRight c 5) p (h6 j f i l c m).fD1 else U2 c (shiftRight c 5) p (h6 j f i l c m).fD1) a b (lor (f5 g) (f5 h)) (f5 e) g h (b5 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (f5 g) (f5 h)) (f5 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=r3 j f i l c m p d a b t (f1 g h e):=by have hr:=K4 o;have r:=z9 (g2 c d a b) (f1 g h e);have s:lor (g2 c d a b).s0 (d4 (f1 g h e))=d4 (g2 c d a b::f1 g h e):=rfl;have q:=Dz j f i l c m (g2 c d a b).tt (m3 p d a b) (g2 c d a b::f1 g h e) (by simp;omega);cases d;{simp only[r3,l9,m3,g2,U2,k8] at r s q ⊢;rw[C6];cases beq (lor (f5 (f1 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[S4 _ o];dsimp only[v6,Nat.add];rw[r,s,E0,q];simp};{simp only[r3,l9,m3,g2,U5,i8] at r s q ⊢;rw[C6];cases beq (lor (f5 (f1 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[S5 _ _ o];dsimp only[v7,Nat.add];rw[r,s,E0,q];simp}
lemma G5 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W N}{a b:N}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=AB->d4 ws=f):(if i then N3 g f c (shiftRight c 5) pz h (h6 g d e f c m).fTight (h6 g d e f c m).fD0 (h6 g d e f c m).fD1 else N1 f c (shiftRight c 5) pz h (h6 g d e f c m).fTight (h6 g d e f c m).fD0 (h6 g d e f c m).fD1) a b (lor (f5 o) (f5 p)) (f5 j) o p (b5 j) (if i then lor a.tt b.tt else land a.tt b.tt)=p5 g d e f c m pz h i a b ws (f1 o p j):=by have hrl:=K4 a3;set w:=g2 c i a b;set r:=f1 o p j;set l:=m3 pz i a b;have a1:=Jl f w a o p j;have a0:=Jl f w b o p j;have a4:=z9 w r;have b1:lor w.s0 (d4 r)=d4 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (d4 r))=d4 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (d4 r))=d4 (w::b::r):=rfl;have z:=Dz g d e f c m w.tt l (w::r) (by simp;omega);have y:=T4 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=T4 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=E0 w r;have s:=G8 w a r;have q:=G8 w b r;have t:=Dq w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(l9 g c i a b ws&&(h6 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (b5 (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&l9 g c i a b ws&&g1 g d e f c (m+2) AB w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:d4 (w::a::b::r)=f:=by{rw[n1,De,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(G3 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,p5,l9,m3,g2,N1,Ef,Lk,k8] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[C6];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,H3,S4 _ a3,v6,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Xt _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,p5,l9,m3,g2,N3,Ej,Lp,i8] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[C6];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,H3,S5 _ _ a3,v7,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Xt _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Dn {l f i j c m s:ℕ}(d:aa){v g h e:W N}{a b:N}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA AC ((if d then Fd l j c (shiftRight c 5) s (h6 l f i j c m).fD0 else Ev j c (shiftRight c 5) s (h6 l f i j c m).fD0) a b (lor (f5 g) (f5 h)) (f5 e) g h (b5 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (f5 g) (f5 h)) (f5 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=J5 l f i j c m s d a b v (f1 g h e):=by have hr:=K4 r;have q:=Jk j (g2 c d a b) g h e;have t:lor (g2 c d a b).s0 (d4 (f1 g h e))=d4 (g2 c d a b::f1 g h e):=rfl;have p:=E0 (g2 c d a b) (f1 g h e);have o:=T4 l f i j c m (g2 c d a b).tt (m3 s d a b) (g2 c d a b::f1 g h e) (by simp;omega);cases d;{simp only[J5,l9,m3,g2,Ev,k8] at q t p o ⊢;rw[C6,q,S4 _ r];simp only[v6,t,p,o,i3,H3];ac_rfl};{simp only[J5,l9,m3,g2,Fd,i8] at q t p o ⊢;rw[C6,q,S5 _ _ r];simp only[v7,t,p,o,i3,H3];ac_rfl}
lemma Kk {e d f g c m ls pz:ℕ}{t:W N}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,m8 ls a.tt b.tt (g2 c h a b).tt=AB/\C7 e d f g c m pz h a b t (f1 q s i)=AB;(Z4 e g c (shiftRight c 5) ls pz (h6 e d f g c m).fTight (h6 e d f g c m).fD0 (b5 t)=AB->Ex)/\((t.map N.tt).Nodup->Ex->Z4 e g c (shiftRight c 5) ls pz (h6 e d f g c m).fTight (h6 e d f g c m).fD0 (b5 t)=AB):=by unfold Z4;apply Kb ls t _ _ (fun h a b r=>C7 e d f g c m pz h a b t r);intro h q a s b i a2;have:=K4 a2;set w:=g2 c h a b;set r:=f1 q s i;set p:=m3 pz h a b;set fr:=l9 e c h a b t;have a3:∀ (x:N) (px:ℕ),AA AC (AA AC (fr&&(h6 e d f g c m).fTight w.tt px g (b5 (w::x::r))) (beq (land px c) c)) (beq (lor (lor (d4 r) w.s0) x.s0) g)=(beq (lor (lor (d4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&g1 e d f g c (m+2) AB w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (d4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(G3 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Jy hb] at hf;rw[hf];simp};have a1:=Jk g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=T4 e d f g c m w.tt p (w::r) (by simp;omega);have v:=E0 w r;have l:=G8 w a r;have j:=G8 w b r;have h0:lor w.s0 (d4 r)=d4 (w::r):=rfl;have y:=Fl e c h a2;cases h;{simp only[C7,w,r,p,fr,l9,m3,g2,k8] at a1 a0 z o v l j h0 y ⊢;rw[C6,A8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,y,v,l,j];rw[h0,a0,z,a1,o];simp only[H3];ac_rfl};{simp only[C7,w,r,p,fr,l9,m3,g2,i8] at a1 a0 z o v l j h0 y ⊢;rw[C6,A8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,y,v,l,j];rw[h0,a0,z,a1,o];simp only[H3];ac_rfl}
lemma Jt {f d e g c m ls pz:ℕ}{j:W N}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,m8 ls a.tt b.tt (g2 c h a b).tt=AB/\O2 f d e g c m j.length pz h a b j (f1 v y l)=AB;(N0 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (h6 f d e g c m).fTight (h6 f d e g c m).fMono (b5 j)=AB->Ex)/\((j.map N.tt).Nodup->Ex->N0 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (h6 f d e g c m).fTight (h6 f d e g c m).fMono (b5 j)=AB):=by unfold N0;apply Kb ls j _ _ (fun h a b r=>O2 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=K4 a3;set w:=g2 c h a b;set r:=f1 v y l;set i:=m3 pz h a b;set fr:=l9 f c h a b j;have hD:AA AC (fr&&(h6 f d e g c m).fMono w.tt i (sub j.length 1) g (b5 (w::r))) (beq (lor (d4 r) w.s0) g)=(beq (lor (d4 r) w.s0) g&&fr&&g1 f d e g c (m+2) AC w.tt i (w::r)):=by{cases hb:beq (lor (d4 r) w.s0) g;simp;have hm:d4 (w::r)=g:=(bd _ _).trans (beq_eq.mp hb);have hf:=G6 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:N) (px:ℕ),AA AC (AA AC (fr&&AA ((h6 f d e g c m).fMono w.tt px j.length g (b5 (w::x::r))) ((h6 f d e g c m).fTight w.tt px g (b5 (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (d4 r) w.s0) x.s0) g)=(beq (lor (lor (d4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&g1 f d e g c (m+2) AC w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (d4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Jy hb,Kr (by simp;omega) b0];simp};have s:AA AC (AA AC (fr&&AA ((h6 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (d4 (w::a::b::r)) (b5 (w::a::b::r))) ((h6 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (d4 (w::a::b::r)) (b5 (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&g1 f d e g c (m+2) AC w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Kr (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=E0 w r;have p:=G8 w a r;have o:=G8 w b r;have q:=Dq w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (d4 r)))=d4 (w::a::b::r):=rfl;have a0:=Fl f c h a3;cases h;{simp only[O2,w,r,i,fr,l9,m3,g2,k8] at hD a2 a1 s z p o q t a0 ⊢;rw[A8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[O2,w,r,i,fr,l9,m3,g2,i8] at hD a2 a1 s z p o q t a0 ⊢;rw[A8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i3,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Eg {f d e i c m o pz:ℕ}(g:aa){ws p q l:W N}{a b:N}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=m3 pz g a b;let r5:=h6 f d e i c m;AA AC (Am f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (f5 p) (f5 q)) (f5 l) p q (b5 l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=Ak f d e i c m o pz g a b ws (f1 p q l):=by have hrl:=K4 a2;set w:=g2 c g a b;set r:=f1 p q l;set j:=m3 pz g a b;set fr:=l9 f c g a b ws;have hD:=Lo f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Eh f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Eh f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((h6 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (d4 (w::a::b::r)) (b5 (w::a::b::r))) ((h6 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (d4 (w::a::b::r)) (f4 (w::a::b::r)) (b5 (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA AC ((h6 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (d4 (w::a::b::r)) (b5 (w::a::b::r))) (T6 i (b5 (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then l4 i (w::a::b::r)&&g1 f d e i c (m+2) AB w.tt (sub (sub j a.c) b.c) (w::a::b::r) else g1 f d e i c (m+2) AB w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[k8];exact Eh (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[jG,H3,T4 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[Ak,Am];rw[C6];cases beq (land j c) c;simp;simp only[ai,i3,Fl f c g a2];have a1:=E0 w r;have t:=G8 w a r;have s:=G8 w b r;have v:=Dq w a b r;have b2:lor w.s0 (d4 r)=d4 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (d4 r))=d4 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (d4 r))=d4 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (d4 r)))=d4 (w::a::b::r):=rfl;have a4:=Lf w a r;have a3:=Lf w b r;have y:=jR w a b r;dsimp only[w,r,j,fr,g2] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[H3];ac_rfl
lemma kL (d:aa){e f c:W N}:lor (lor (d8 d e) (d8 d f)) (d8 d c)=d8 d (f1 e f c):=by cases d;rw[<- n1,<- n1,<- n1,<- n1];exact A8;rw[<- O1,<- O1,<- O1,<- O1];exact C6
lemma J1 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W N)(a b:N)(q:aa)(P:j7->aa):(q3 t m j d f p ls pz ws a b (g3 d a) (g3 d b) (lor (d8 d v) (d8 d y)) (f1 v y s) s q).any P=AB<->let w:=g2 j q a b;let o:=m3 pz q a b;let r:=f1 v y s;let z:=d8 d r;let bD:=lor z (g3 d w);m8 ls a.tt b.tt w.tt=AB/\beq (land o j) j=AB/\l9 t j q a b ws=AB/\((ble (sub p 1) f=AB/\beq bD m=AB/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=AB/\(if d&&beq p f then l4 m (w::r)=AB/\P ⟨w.tt,o,w::r⟩=AB else P ⟨w.tt,o,w::r⟩=AB))\/(ble p f=AB/\beq (land (sub o a.c) j) j=AB/\((d&&beq p f)||beq (lor bD (g3 d a)) m)=AB/\(!(d&&beq (succ p) f)||A4 m z w.s0 w.a0 a.s0 a.a0)=AB/\(if d&&beq p f then beq (d8 AC (w::a::r)) m=AB/\P ⟨w.tt,sub o a.c,w::a::r⟩=AB else if d&&beq (succ p) f then l4 m (w::a::r)=AB/\P ⟨w.tt,sub o a.c,w::a::r⟩=AB else P ⟨w.tt,sub o a.c,w::a::r⟩=AB))\/(ble p f=AB/\beq (land (sub o b.c) j) j=AB/\((d&&beq p f)||beq (lor bD (g3 d b)) m)=AB/\(!(d&&beq (succ p) f)||A4 m z w.s0 w.a0 b.s0 b.a0)=AB/\(if d&&beq p f then beq (d8 AC (w::b::r)) m=AB/\P ⟨w.tt,sub o b.c,w::b::r⟩=AB else if d&&beq (succ p) f then l4 m (w::b::r)=AB/\P ⟨w.tt,sub o b.c,w::b::r⟩=AB else P ⟨w.tt,sub o b.c,w::b::r⟩=AB))\/(ble (succ p) f=AB/\beq (land (sub (sub o a.c) b.c) j) j=AB/\(if d&&beq (succ p) f then beq (d8 AC (w::a::b::r)) m=AB/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AB else if d&&beq (succ (succ p)) f then l4 m (w::a::b::r)=AB/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AB else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AB))):=by dsimp only;unfold q3;have h1:∀ (c:aa) (l:W j7),(if !c then [] else l).any P=AB<->c=AB/\l.any P=AB:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W N),(if c then D0 m e g i h l else []).any P=AB<->c=AB/\(if e then beq (d8 AC l) m=AB/\P ⟨i,h,l⟩=AB else if g then l4 m l=AB/\P ⟨i,h,l⟩=AB else P ⟨i,h,l⟩=AB):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[kH]};cases q<;>(simp only[g2,m3,l9,ac,↓reduceIte,h1,any_append,ad,h2,kL];cases d<;>simp only[g3,ac,↓reduceIte,BD,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Jr {h d f o c m q p:ℕ}{i j l e:W N}{a b:N}(g:aa)(r:i.length=m+4):(m8 q a.tt b.tt (g2 c g a b).tt=AB/\U0 h d f o c m p g a b i (f1 j l e)=AB)<->(q3 h o c AC (succ (succ (succ m))) i.length q p i a b (g3 AC a) (g3 AC b) (lor (d8 AC j) (d8 AC l)) (f1 j l e) e g).any (fun s=>g1 h d f o c (m+2) AC s.ls s.pz s.ws)=AB:=by rw[J1];dsimp only;simp only[U0,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),E7 (by omega:succ (succ (succ m)) < i.length),E7 (by omega:succ (succ (succ m)) < succ i.length),g3,n1,ac,↓reduceIte,BD,ah,aj,true_and,false_and,or_false,af];tauto
lemma Ka {h d f l c m r q:ℕ}{o i j e:W N}{a b:N}(g:aa)(p:o.length<=m+3):(m8 r a.tt b.tt (g2 c g a b).tt=AB/\O2 h d f l c m o.length q g a b o (f1 i j e)=AB)<->(q3 h l c AC (succ (succ (succ m))) o.length r q o a b (g3 AC a) (g3 AC b) (lor (d8 AC i) (d8 AC j)) (f1 i j e) e g).any (fun s=>g1 h d f l c (m+2) AC s.ls s.pz s.ws)=AB:=by rw[J1];dsimp only;simp only[O2,U1 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,g3,n1,ac,↓reduceIte,BD,ah,aj,ak,true_and,af,ad];tauto
lemma Km {i d g o c m q p:ℕ}{e j l f:W N}{a b:N}(h:aa)(r:succ e.length < m+3):(m8 q a.tt b.tt (g2 c h a b).tt=AB/\Ak i d g o c m e.length p h a b e (f1 j l f)=AB)<->(q3 i o c AB (succ (succ (succ m))) e.length q p e a b (g3 AB a) (g3 AB b) (lor (d8 AB j) (d8 AB l)) (f1 j l f) f h).any (fun s=>g1 i d g o c (m+2) AB s.ls s.pz s.ws)=AB:=by rw[J1];dsimp only;simp only[Ak,U1 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),o3 (by omega:e.length≠succ (succ (succ m))),o3 (by omega:succ e.length≠succ (succ (succ m))),g3,O1,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma J2 {g c d j e m p:ℕ}{i f:aa}{a b:N}{o r:W N}(h:r3 g c d j e m p f a b o r=AB):p5 g c d j e m p i f a b o r=AB:=by unfold r3 at h;unfold p5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma iL {g c d i e m o:ℕ}{f:aa}{a b:N}{l r:W N}(h:J5 g c d i e m o f a b l r=AB):C7 g c d i e m o f a b l r=AB:=by unfold J5 at h;unfold C7;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Dv {h d f i c m o z:ℕ}(e:aa){q j l g:W N}{a b:N}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=h6 h d f i c m;let t:=shiftRight c 5;B3 i z e (if e then U5 h c t o p.fD1 else U2 c t o p.fD1) (if e then N3 h i c t o AC p.fTight p.fD0 p.fD1 else N1 i c t o AC p.fTight p.fD0 p.fD1) a b (lor (f5 j) (f5 l)) (f5 g) j l (b5 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (r3 h d f i c m o e a b q (f1 j l g)) (p5 h d f i c m o AC e a b q (f1 j l g)) (beq b.tt z)) (p5 h d f i c m o AC e a b q (f1 j l g)) (beq a.tt z):=by have y:=@S9 h d f i c m o e q j l g a b r s;have v:=@G5 h d f i c m o AC e q j l g a b r s (by simp);cases e;{simp only[k8] at y v ⊢;dsimp only[B3,k6];rw[y,v]};{simp only[i8] at y v ⊢;dsimp only[B3,k6];rw[y,v]}
lemma Dw {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W N}{a b:N}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=h6 h d f i c m;let t:=shiftRight c 5;y7 i v1 z e (if e then U5 h c t o q.fD1 else U2 c t o q.fD1) (if e then N3 h i c t o AC q.fTight q.fD0 q.fD1 else N1 i c t o AC q.fTight q.fD0 q.fD1) a b (lor (f5 j) (f5 l)) (f5 g) j l (b5 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (r3 h d f i c m o e a b p (f1 j l g)) (AA (r3 h d f i c m o e a b p (f1 j l g)) (p5 h d f i c m o AC e a b p (f1 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (r3 h d f i c m o e a b p (f1 j l g)) (p5 h d f i c m o AC e a b p (f1 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@S9 h d f i c m o e p j l g a b r s;have v:=@G5 h d f i c m o AC e p j l g a b r s (by simp);cases e;{simp only[k8] at y v ⊢;dsimp only[y7,k6];rw[y,v]};{simp only[i8] at y v ⊢;dsimp only[y7,k6];rw[y,v]}
lemma Jn (j l i e r t s:ℕ)(q:W N)(P:j7->aa):∀ g f,(v5 j l i e r t s q g f (d4 f)).any P=AB<->∃ d a c,g=d.reverse++a::c/\(K1 j l i e r t s q a (d4 (d++f)) ((d++f).reverse++c) c).any P=AB:=by intro g;induction g with | nil=>intro f;simp only[v5,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[v5,any_append,ad,O9,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases G7 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[ci] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma lD (i g l t c m:ℕ)(p:aa×j7):g1 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=AB->(n9 g p.2.ws||(v4 i t c (succ (succ m)) p).any (fun q=>g1 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold g1 at h;dsimp only at h;rw[J9,D1] at h;rw[ad];cases d0:n9 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=h6 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->c5->aa),z.length<=m+3->(a1=AB->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (d4 r) (b5 r)=g1 i g l t c (m+2) AC c0 b4 r)->(a1=AB->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (d4 r) (b5 r)=g1 i g l t c (m+2) AC c0 b4 r)->y4 i t c (d4 z) ls pz a1 nD nK (b5 z)=AB->(v5 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>g1 i g l t c (m+2) AC s.ls s.pz s.ws)=AB:=by{intro a1 nD nK l2 i7 r1 r0 hu;unfold y4 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Kv _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[La i t c ls pz a1 nD nK hs] at hh;apply (Jn _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold K1;simp only[a0,b1,r2,n1,ag,ac,↓reduceIte,any_append,Ls,List.any_cons,any_nil,CC,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (i7 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:q7),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m8 ls a.tt b.tt (g2 c e a b).tt=AB->(if e then v else y) a b (lor (f5 j) (f5 o)) (f5 f) (lor (d4 j) (d4 o)) (d4 f) j o (b5 f) (g2 c e a b).tt=AB->(q3 i t c d (succ (succ (succ m))) z.length ls pz z a b (g3 d a) (g3 d b) (lor (d8 d j) (d8 d o)) (f1 j o f) f e).any (fun s=>g1 i g l t c (m+2) d s.ls s.pz s.ws)=AB)->x9 ls y v (b5 z)=AB->(p6 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>g1 i g l t c (m+2) d s.ls s.pz s.ws)=AB:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(C2 ..).1 l3;apply (G2 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨AC,i0 AC a b j o f hs a0 hy⟩;exact⟨AB,i0 AB a b j o f hs a0 hv⟩};have b0:z.length=m+4->(h6 i g l t c (succ m)).fTight ls pz (d4 z) (b5 z)=AB->(if beq (d8 AC z) t then (p6 i t c AC (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(AC,s)) else []).any (fun q=>g1 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=AB:=fun f0 ht=>by{dsimp only[h6] at ht;cases a4:beq (d4 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Kd] at ht;rw[<- n1,a4];simp only[i8,AT,bj];exact a3 AC _ _ (fun e a b j o f hs a0 h1=>(Jr e f0).mp ⟨a0,by cases e<;>exact (Ds _ f0 hs).symm.trans h1⟩) ht};unfold v4;rw[D1];cases nb;{simp only[ah,aj,i8] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[h6] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (d4 z) t=AB/\N0 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (b5 z)=AB:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,N2 g h1,d0] at h;exact Du h;simp only[o3 h1] at h;exact Du h};rw[<- n1,m1.1];simp only[i8,AT,bj];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Jt b2).1 m1.2;apply (G2 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Ka e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bj,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[h6] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:U3 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (d4 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (b5 z)=AB:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,N2 g h1,d0] at h;exact h;simp only[o3 h1] at h;exact h};unfold U3 at k2;rw[i3,ad] at k2;rcases k2 with hb | hu;{left;rw[w5] at hb;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>(Km e e4).mp ⟨a0,by cases e<;>exact (Eg _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 AB _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact G6 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact G6 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[h6] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=AB->d4 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m8 ls a.tt b.tt (g2 c e a b).tt=AB->p5 i g l t c m pz d3 e a b z (f1 j o f)=AB->(q3 i t c AB (succ (succ (succ m))) z.length ls pz z a b (g3 AB a) (g3 AB b) (lor (d8 AB j) (d8 AB o)) (f1 j o f) f e).any (fun s=>g1 i g l t c (m+2) AB s.ls s.pz s.ws)=AB:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[J1];dsimp only;simp only[p5,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[U1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),o3 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),g3,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [De,<- hs,l1 p2],he⟩))⟩}};have c2:y4 i t c (d4 z) ls pz AB (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (b5 z)=AB->(v5 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>g1 i g l t c (m+2) AC s.ls s.pz s.ws)=AB:=fun hu=>c1 AB _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=G6 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(G3 i g l t c m _ _ r (by omega)).1) hu;unfold Fa at h;cases a4:beq (d4 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Mf] at h;cases hf:z.filter (fun w=>!k7 (xor t (f4 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[i3,ad] at h;rcases h with hb | hu;{left;rw[w5] at hb;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>a2 AC (by simp) e a b j o f hs a0 (by cases e<;>exact (G5 AC _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[i3,ad] at h;rcases h with hb | hu;{left;rw[Lq,w5] at hb;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>a2 AC (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Dv _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact J2 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Lr,w5] at h;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>a2 AC (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Dw _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases z4:beq b.tt u1.tt<;>simp only[t3,t2,t0,z4] at d1<;>first | exact J2 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[Ac,w5] at h;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>a2 AC (by simp) e a b j o f hs a0 (J2 (by cases e<;>exact (S9 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[i3,ad] at h;rcases h with hb | hu;{left;rw[w5] at hb;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>a2 AB (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (G5 AB _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[h6] at h;have g0:=beq_eq.mp h3;unfold Ez at h;rw[i3,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m8 ls a.tt b.tt (g2 c e a b).tt=AB->C7 i g l t c m pz e a b z (f1 j o f)=AB->(q3 i t c AB (succ (succ (succ m))) z.length ls pz z a b (g3 AB a) (g3 AB b) (lor (d8 AB j) (d8 AB o)) (f1 j o f) f e).any (fun s=>g1 i g l t c (m+2) AB s.ls s.pz s.ws)=AB:=fun e a b j o f _ a0 hP=>by{rw[J1];dsimp only;simp only[C7,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[U1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),o3 (by omega:succ z.length≠succ (succ (succ m))),g3,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[Z0,A8];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[Z0,A8];exact k3,he⟩))⟩}};cases a4:beq (d4 z) t;{rw[a4] at hb;rw[Ac,w5] at hb;exact a3 AB _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (iL (by cases e<;>exact (Dn _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Kk g0).1 hb;apply (G2 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 AC _ _ b2 (by simp) (fun _ _ r hr=>(G3 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[i8];exact b0 (beq_eq.mp h4) h}}
lemma Y4 (e c f g d m:ℕ)(o:W (aa×j7))(j:o.all (fun p=>!n9 c p.2.ws)=AB)(i:(o.flatMap (v4 e g d (succ (succ m)))).all (fun q=>!g1 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AB):o.all (fun p=>!g1 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by rw[bk] at j i ⊢;intro p s;have y:n9 c p.2.ws=AC:=by{simpa using j p s};rw[ca];cases h:g1 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=lD e c f g d m p h;rw[y,ak,bp] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (v4 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Y6 (f c e g d l:ℕ)(j:W j7)(i:j.all (fun s=>!n9 c s.ws)=AB)(h:(j.flatMap (fun s=>v4 f g d (succ (succ l)) (AB,s))).all (fun q=>!g1 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AB):j.all (fun s=>!g1 f c e g d (succ (succ (succ l))) AB s.ls s.pz s.ws)=AB:=by have m:=Y4 f c e g d l (j.map (fun s=>(AB,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def j5 (a:W N):ℕ:=AF 0 (fun x _ ih=>add x.c ih) a
def H7 (c a b e:ℕ)(d:W N):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (j5 d)) a) a&&beq (d8 (!beq d.length (e+1)) d) c&&(if beq d.length e then l4 c d else AB)
end FastEval
section Soundness
def U4 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,f7 x l<=1/\(f7 x l=1->P l)
structure f9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:N):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=v9 pairs w.tt
 hhi:w.hi=v8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:U4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:U4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=u9 lanes.length^^^w.c
lemma z8 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:N}(e:f9 M d c w):U4 w.c c.length (fun l=>i4 (c.getD l (0,0)).1 w.tt=AB):=by refine⟨e.hc ▸ x5 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,B0];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Er p n;refine⟨m,fun g=>(E1 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma p3 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f9 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AC:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,x7,x6];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma p4 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f9 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AC:=by rw[e.hs1,e.hlo,e.hhi,aq,x7,x6];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma A7 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f9 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AC:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,x7,x6];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma jS {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f9 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma mI {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f9 M d c a)(f:f9 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;f9 M d c ⟨y,o,v,t,m,z,s,r,q,u9 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[E2,e.sub,f.sub]};{rw[e.hlo,f.hlo,mC]};{rw[e.hhi,f.hhi,mA]};{refine⟨x5 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[B0];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Er u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[E2];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BS]}};{refine⟨z5 e.hb.1,fun l g=>?_⟩;rw[C4];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Ab u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[E2,uP (j i).1,vP (j i).2,cc]}
lemma nA {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f9 M d c a)(f:f9 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;f9 M d c ⟨y,o,v,t,m,z,s,r,q,u9 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[H0,e.sub,f.sub]};{rw[e.hlo,f.hlo,mU]};{rw[e.hhi,f.hhi,mL]};{refine⟨z5 e.ha.1,fun l g=>?_⟩;rw[C4];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Ab u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[H0,uP (j i).1,vP (j i).2];rfl};{refine⟨x5 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[B0];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Er u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[H0];rcases j i with h | h;{rw[uP h,bd,T3 (by rw[be,cc])]};{rw[vP h,T3 (by rw[be,cc])]}}
lemma mJ {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:N}(j:∀ o ∈ c,M.testBit o.1=AB/\M.testBit o.2=AB)(f:∀ p ∈ d,p.1&&&M=p.1)(e:f9 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;f9 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,mD (fun o h=>(j o h).1)]};{rw[e.hhi,mB (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,x7,x6];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cl,cm m];exact bu m};dsimp only;rw[N4 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cl,cm m];exact bu m};dsimp only;rw[N4 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,bd]};{exact e.hnc}
lemma kI {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:f9 M j c a)(q:f9 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=f7 r l)(a0:∀ l < c.length,f7 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:N),f9 M j c w->∀ l < c.length,¬(f7 w.a l=1/\f7 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cl,cm e];exact bu e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Dd c.length r (a.c&&&b.c) o (z5 (z8 i).1) (fun l e=>by
  rw[C4];have h0:=a0 l e;have h1:=((z8 i).2 l e).1;have h2:=((z8 q).2 l e).1;have h3:=(Ab h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,f7 d l<=1/\f7 d l+f7 (a.c&&&b.c) l=f7 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=q5 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=q5 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact iH c.length _ _ t.1 s.1 (fun l e=>by
   change f7 (r - d) l=f7 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   f7 a.nc l=1^^^(f7 a.a l|||f7 a.b l)/\f7 b.nc l=1^^^(f7 b.a l|||f7 b.b l) /\
   f7 a.c l=f7 a.a l|||f7 a.b l/\f7 b.c l=f7 b.a l|||f7 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Lt,Jo _ _ e,B0],
   by rw[q.hnc,q.hc,Lt,Jo _ _ e,B0],
   by rw[i.hc,B0],by rw[q.hc,B0]⟩
 cases m<;>simp only[↓reduceIte,ac,j8,j1]
 . exact b0 _ _ (x5 (z5 i.ha.1) (z5 q.ha.1))
    (x5 (x5 i.ha.1 q.ha.1) (z5 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[B0,C4,e1,e2,e3,e4] using jU (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (x5 (z5 i.hb.1) (z5 q.hb.1))
    (x5 (z5 i.ha.1) (x5 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[B0,C4,e1,e2,e3,e4] using kF (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma hE {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(h:f9 M d c a)(g:f9 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;f7 (a.c&&&b.c) l<=f7 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,C4,B0];{exact iG o m j i};{exact iU o m j i}
lemma lX (M p q a b z:ℕ)(c:z ∈ g4 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[g4,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma mH (M p q:ℕ)(e:M.testBit p=AB)(d:M.testBit q=AB)(a z:ℕ)(c:z ∈ h5 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[h5,ba,bb] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma O3 (M p q a b z:ℕ)(c:z ∈ g4 M a b)(d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by simp only[g4,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma lL (M p q a b z:ℕ)(c:z ∈ g4 M a b)(d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by simp only[g4,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Dl {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=AB/\e.testBit o.1=AB/\M.testBit o.2=AB/\e.testBit o.2=AC){nu:ℕ}{s:W ℕ}{m:W N}(j:∀ w ∈ m,f9 M c g w)(h:i9 (g4 M) (h5 M) e nu s (m.map N.tt).toFinset):d8 AB m=2^c.length - 1:=by apply ao;intro r;rw[n8,ap];by_cases l:r < c.length;{simp only[l,decide_true,bp];have f:=y _ (bu l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=gS (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (lX M c[r].1 c[r].2) (mH M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=AB;rw[p4 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(g3 AB w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=AB at i;rw[p4 (j w p)] at i;simp[l] at i}}
lemma Di {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=AB/\e.testBit o.1=AB/\M.testBit o.2=AB/\e.testBit o.2=AC){v:W ℕ}{m:W N}(i:∀ w ∈ m,f9 M c f w)(h:i9 (g4 M) (h5 M) e 0 v (m.map N.tt).toFinset):d8 AC m=2^c.length - 1:=by apply ao;intro r;rw[n8,ap];by_cases j:r < c.length;{simp only[j,decide_true,bp];have l:=z _ (bu j);have q:e.testBit c[r].1=AB/\e.testBit c[r].2=AC:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=gT (fun w=>w.testBit c[r].1=AB/\w.testBit c[r].2=AC) q (O3 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=AB;rw[p3 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(g3 AC w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=AB at g;rw[p3 (i w p)] at g;simp[j] at g}}
lemma S8 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=AB/\d.testBit q.1=AB/\M.testBit q.2=AB/\d.testBit q.2=AC){k nu:ℕ}{v:W ℕ}{i:W N}(p:(i.map N.tt).Nodup)(l:∀ w ∈ i,f9 M c f w)(h:i9 (g4 M) (h5 M) d nu v (i.map N.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):d8 AC i=2^c.length - 1:=by have e:=u8 h;rw[br p,bt,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[n8,ap];by_cases m:r < c.length;{simp only[m,decide_true,bp];have o:=hp _ (bu m);have y:d.testBit c[r].1=AB/\d.testBit c[r].2=AC:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Dg (fun w=>w.testBit c[r].1=AB/\w.testBit c[r].2=AC) y (O3 M c[r].1 c[r].2) h (by rw[br p,bt,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=AB;rw[p3 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(g3 AC w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=AB at g;rw[p3 (l w s)] at g;simp[m] at g}}
lemma Ji {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AB/\f.testBit pq.1=AB/\M.testBit pq.2=AB/\f.testBit pq.2=AC):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),i9 (g4 M) (h5 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AB/\w.testBit c[r].2=AC)\/(∃ w ∈ S,w.testBit c[r].1=AC/\w.testBit c[r].2=AB):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=u8 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BT,AJ l1] at hc;have:=ck b d;omega};{rw[AJ k3] at hc;have:=ck a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bm y];omega};refine⟨s,∅,ct _,BQ _,AU _,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Dg (fun w=>w.testBit c[r].1=AB/\w.testBit c[r].2=AC) ⟨q.2.1,q.2.2.2⟩ (O3 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{exact (O3 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bm (by simp[l0,j]),bm b1]};have g:(insert z d).card=zs.length:=by{rw[bm y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(aN.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(aN.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>co.mpr (by intro u p d2;rcases aN.mp p with rfl | h4;exact j (hY d2);rcases aN.mp h4 with rfl | h3;exact b1 (hY d2);exact co.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (co.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bw a (bw b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (O3 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bw a (bw b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (lL M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=u8 a0;rw[bm y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bm j]};have g:(insert z d).card=zs.length+1:=by{rw[bm y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bb.mp (ba.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Dg (fun w=>w.testBit c[r].1=AB/\w.testBit c[r].2=AC) ⟨q.2.1,q.2.2.2⟩ (O3 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{right;refine⟨a,cs _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Kf {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W N)(f:∀ w ∈ ws,f9 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map N.tt).toFinset)(hS:S ⊆ (ws.map N.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)\/(∃ u ∈ S,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)):l4 (2^c.length - 1) ws=AB:=by rw[N8,af];set c2:=2^c.length - 1;set d:=c2^^^f4 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[j8,cf,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(f4 ws).testBit r=AC:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(f4 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[p3 (f w j)] at p;split_ifs at p with h;rw[af,ca] at p;have m:w.s1.testBit r=AB:=by{rw[p4 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (M7 ws r (s h) w j a2 o m (by rw[p4 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=M7 ws r (s h) w j a2 o m (by rw[p4 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[A7 (f w j)] at q;split_ifs at q with h;rw[af,ca] at q;have m:w.s1.testBit r=AB:=by{rw[p4 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=M7 ws r (s h) w j a2 o m (by rw[p4 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (M7 ws r (s h) w j a2 o m (by rw[p4 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bk];intro w j;unfold k7;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact co.mp z (l AC w j h1) (l AB w j h2))};{rw[beq_eq];apply ao;intro r;rw[jB,ap];by_cases h:r < c.length;{simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AB:=beq_eq.mpr (by by_contra b0;exact co.mp z y (l AB w j b0));unfold C8;simp only[a0,i8];by_cases a1:beq (land d w.s0) 0=AB;{simp only[a1,i8];rw[p4 (f w j)];simp[h,e,i]};{simp only[a1,k8];rw[p3 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AB:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AC w j b0));unfold C8;simp only[a1,i8];by_cases a0:beq (land d w.a0) 0=AB;{simp only[a0,i8];rw[p4 (f w j)];simp[h,e,i]};{simp only[a0,k8];rw[A7 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(C8 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bp.mp ha;unfold C8 at t;split_ifs at t;{rw[p4 (f w j)] at t;simp[h] at t};{rw[A7 (f w j)] at t;simp[h] at t};{rw[p3 (f w j)] at t;simp[h] at t}}}}
lemma Ke {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=AB/\c.testBit v.1=AB/\M.testBit v.2=AB/\c.testBit v.2=AC){k nu:ℕ}{q:W ℕ}{i:W N}(m:(i.map N.tt).Nodup)(j:∀ w ∈ i,f9 M e l w)(h:i9 (g4 M) (h5 M) c nu q (i.map N.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):l4 (2^e.length - 1) i=AB:=by have f:=u8 h;rw[br m,bt,hc] at f;by_cases y:q.length+1=k;{have p:=S8 hp m j h (Nat.le_refl _) (by omega);refine Kf i j (i.map N.tt).toFinset ∅ (ct _) (BQ _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n8,ap] at g;simp only[hr,decide_true,bp] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=AB at d;rw[p3 (j w z)] at d;simp only[hr,↓reduceDIte,af,ca] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Ji hp q nu (i.map N.tt).toFinset h (by rw[br m,bt,hc,s]);exact Kf i j R S hR hS o t}
lemma Jj {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=AB/\d.testBit r.1=AB/\M.testBit r.2=AB/\d.testBit r.2=AC){k nu:ℕ}{q:W ℕ}{j:W N}(m:(j.map N.tt).Nodup)(p:∀ w ∈ j,f9 M c l w)(h:i9 (g4 M) (h5 M) d nu q (j.map N.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map N.tt).toFinset/\S ⊆ (j.map N.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AB/\u.testBit c[i].2=AC)\/(∃ u ∈ S,u.testBit c[i].1=AC/\u.testBit c[i].2=AB):=by have f:=u8 h;rw[br m,bt,z] at f;by_cases s:q.length+1=k;{have o:=S8 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map N.tt).toFinset,∅,ct _,BQ _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n8,ap] at g;simp only[t,decide_true,bp] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=AB at e;rw[p3 (p w v)] at e;simp only[t,↓reduceDIte,af,ca] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Ji y q nu _ h (by rw[br m,bt,z];omega)}
lemma jC {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AB/\e.testBit pq.1=AB/\M.testBit pq.2=AB/\e.testBit pq.2=AC){k nu:ℕ}{zs:W ℕ}{j:N}{r:W N}(b0:((j::r).map N.tt).Nodup)(s:∀ w ∈ j::r,f9 M c l w)(h:i9 (g4 M) (h5 M) e nu zs ((j::r).map N.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (d8 AB r) j.s0) (2^c.length - 1)||beq (lor (d8 AB r) j.a0) (2^c.length - 1))=AB:=by obtain⟨R,S,hR,hS,v,a1⟩:=Jj hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,f9 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=AB->j.tt ∉ S)->(y=AC->j.tt ∉ R)->lor (d8 AB r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[j1,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[i8];rw[p3 d];simp[q,p,o]};{left;rw[n8,bp];exact⟨w,m,by change w.s1.testBit i=AB;rw[p4 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[A7 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[n8,bp];exact⟨w,m,by change w.s1.testBit i=AB;rw[p4 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(d8 AB r).testBit i=AC:=by{rw[n8,BE];intro w t;change ¬ w.s1.testBit i=AB;rw[p4 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[A7 d];simp[q]};{rw[p3 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g AB (fun _=>co.mp v a0) (by simp))};{exact inr (g AC (by simp) (fun _=>a0))}
lemma jD {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=AB/\g.testBit pq.1=AB/\M.testBit pq.2=AB/\g.testBit pq.2=AC){k nu:ℕ}{zs:W ℕ}{q s:N}{r:W N}(c1:((q::s::r).map N.tt).Nodup)(y:∀ w ∈ q::s::r,f9 M e t w)(h:i9 (g4 M) (h5 M) g nu zs ((q::s::r).map N.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):A4 (2^e.length - 1) (d8 AB r) q.s0 q.a0 s.s0 s.a0=AB:=by obtain⟨R,S,hR,hS,j,a2⟩:=Jj hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,f9 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=AB->q.tt ∉ S)->(b1=AC->q.tt ∉ R)->(b2=AB->s.tt ∉ S)->(b2=AC->s.tt ∉ R)->lor (lor (d8 AB r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[j1,j1,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[i8];rw[p3 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[i8];rw[p3 d];simp[p,o,m]};{left;left;rw[n8,bp];exact⟨w,v,by change w.s1.testBit i=AB;rw[p4 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[A7 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[A7 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[n8,bp];exact⟨w,v,by change w.s1.testBit i=AB;rw[p4 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(d8 AB r).testBit i=AC:=by{rw[n8,BE];intro w hw;change ¬ w.s1.testBit i=AB;rw[p4 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[A7 c,A7 d];simp[p]};{rw[A7 c,p3 d];simp[p]};{rw[p3 c,A7 d];simp[p]};{rw[p3 c,p3 d];simp[p]}}};unfold A4;simp only[i3,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f AB AB (fun _=>co.mp j z) (by simp) (fun _=>co.mp j a0) (by simp)};{right;left;exact f AB AC (fun _=>co.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f AC AB (by simp) (fun _=>z) (fun _=>co.mp j a0) (by simp)};{right;right;right;exact f AC AC (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma Dj {M c:ℕ}{nb:aa}{t:W ℕ}{m:W N}(i:(m.map N.tt).Nodup)(h:i9 (g4 M) (h5 M) c nb.toNat t (m.map N.tt).toFinset)(b1:t.length<=1):B2 nb c (M^^^c) m=AB:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=Y7 i h;simp[B2,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bt N.tt,<- br i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[aN,bb] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[g4,ba,aN,bb] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[B2,i3,l,j,<- s]};{rcases r.1 with s | s;{simp only[B2,i3,ad,beq_eq,j8];left;rw[l,j,bf,<- s]};{simp only[B2,i3,ad,beq_eq,j1];right;rw[l,j,bd,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=Y7 i hs';simp only[h5,ba,bb] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- CB] using this.symm};simp[B2,i3,hx,b2]}}}
lemma Kn {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W N}(u3:(ws.map N.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:i9 (g4 M) (h5 M) e nb.toNat zs (ws.map N.tt).toFinset)(hle:zs.length<=2):y6 nb M e (M^^^e) ws=AB:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,cf] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ g4 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[g4] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Dj u3 h h1;cases ws with | nil=>simp[B2] at l1 | cons a t =>{cases t with | nil=>simpa[y6,B2] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[B2,y6,i3,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[B2] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=u8 h;rw[br u3,bt,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 i7,a1.toNat+o.toNat<=nb.toNat/\q6 (g4 M) (h5 M) a1 (ws.map N.tt).toFinset z1 s1/\q6 (g4 M) (h5 M) o s1 z2 i7/\i7={e}:=by{rcases h with ⟨s1,⟨d1,⟨i7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨i7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨AC,AC,s1,i7,by simp,d1,d2,b1⟩};{exact⟨AC,AB,s1,i7,by simp;omega,d1,d2,b1⟩};{exact⟨AB,AC,s1,i7,by simp;omega,d1,d2,b1⟩};{exact⟨AB,AB,s1,i7,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,i7,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BP a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BP a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ g4 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[y6,i3,ad,beq_eq,j8,j1];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- CB] using (congrArg (M^^^·) h1).symm};simp only[y6,i3,ad,beq_eq,j8,j1,A5];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[y6,i3,ad,beq_eq,j8,j1,A5];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:ab ℕ) d;rw[bv] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:ab ℕ) d;have h2:=ck a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=ck a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=ck a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[y6,i3,ad,beq_eq,j8,j1];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def j3 (ws:W N)(l:ℕ):ℕ:=(ws.map fun w=>f7 w.c l).sum
lemma hV {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W N}(o:(h.map N.tt).Nodup)(j:∀ w ∈ h,f9 M d c w){l:ℕ}(y:l < c.length):j3 h l<=((h.map N.tt).toFinset.filter (fun t=>i4 (c.getD l (0,0)).1 t=AB)).card:=by induction h with | nil=>simp[j3] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,f9 M d c x:=fun x s=>j x (bL _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(z8 f).2 l y;simp only[j3,bq,cp,BU,AV];have m:w.tt ∉ (e.map N.tt).toFinset.filter (fun t=>i4 (c.getD l (0,0)).1 t=AB):=fun v=>hnd'.1 (au.mp (ba.mp v).1);by_cases p:i4 (c.getD l (0,0)).1 w.tt=AB;{simp only[p,i8,bm m];unfold j3 at i;omega};{have q:f7 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def r4 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W N):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  f7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   o5 (g4 f) (h5 f) u un (g f) av /\
   (∀ w ∈ ws,k4 f av (w.tt&&&f)) /\
   f7 pz l+lb_l+j3 ws l=32+u+k
lemma iK {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W N}(h:r4 c d k e o m)(hle:f<=e):r4 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma T0 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ m2 (g4 p.1) (h5 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W N}(b2:(v.map N.tt).Nodup)(a1:∀ w ∈ v,f9 M j c w)(i:r4 avM_fn c k nu pz v)(b0:i9 (g4 M) (h5 M) d nu zs (v.map N.tt).toFinset)(hle:zs.length<=k):pz&&&j9 c.length=j9 c.length:=by rw[D9 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cl,cm hl];exact bu hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map N.tt).toFinset,k4 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=Cy e q o zs nu (v.map N.tt).toFinset av b0 h;have f:=Kt r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (N6 f (by omega) a2)};have hfc:=hV b2 a1 hl;omega
lemma hJ {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W N}{a b:N}:∀ (p j:W N) (e:ℕ) (f:W N) (c:j7),(c ∈ q3 l o i d g s v t r a b (g3 d a) (g3 d b) (lor e (d8 d p)) (f1 m (p.reverse++j) f) f AC\/c ∈ q3 l o i d g s v t r a b (g3 d a) (g3 d b) (lor e (d8 d p)) (f1 m (p.reverse++j) f) f AB)->c ∈ H1 l o i d g s v t r a (g3 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[cg,H1,bg,BK,K2,j1,cj] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[bR,H1,bg];right;apply z (y::j) (lor e (g3 d y)) f c;simpa[ay,ax,w7,j1,bc] using q
lemma hM {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W N}{a b:N}:∀ (o i:W N) (e:ℕ) (l f:W N) (c:j7),(c ∈ q3 j m h d g r t s q a b (g3 d a) (g3 d b) (lor (lor e (d8 d o)) (d8 d l)) (f1 (o.reverse++i) l.reverse f) f AC\/c ∈ q3 j m h d g r t s q a b (g3 d a) (g3 d b) (lor (lor e (d8 d o)) (d8 d l)) (f1 (o.reverse++i) l.reverse f) f AB)->c ∈ p6 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[cg,p6,bg,BK,K2,j1,cj] at p ⊢;left;exact hJ l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[bR,p6,bg];right;apply v (y::i) (lor e (g3 d y)) l f c;simpa[ay,ax,w7,j1,bc] using p
lemma jI {i j g:ℕ}{f p r q:ℕ}{o:W N}{a:N}:∀ (l h:W N) (d:ℕ) (e:W N) (c:j7),c ∈ K1 i j g f p r q o a (lor d (d8 AC l)) ((l.reverse++h).reverse++e) e->c ∈ v5 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[cg,v5,bg,BK,K2,j1,cj] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[bR,v5,bg];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,w7,g3,j1,bc] using m
lemma Li {d c:W N}(e:d.Perm c)(l:ℕ):j3 d l=j3 c l :=
 (e.map _).sum_eq
lemma gR {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W N}{a b nw:N}(t:aa)(i:f9 M k1 c a)(m:f9 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ g4 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:r4 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=f7 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,AC=>b1 | true,AC=>b1 - a.c | false,AB=>b1 - b.c | true,AB=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r;r4 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,f7 b1 l<=62/\f7 b1 l+f7 nw.c l=f7 pz l+f7 (a.c&&&b.c) l):=by have f:=z8 i;have g:=z8 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact x5 (x5 i.ha.1 m.ha.1) (z5 i.hb.1)};{exact x5 (z5 i.ha.1) (x5 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,f7 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,C4,B0];{exact jQ (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact jT (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,f7 (a.c&&&b.c) l<=1:=fun l e=>by{rw[C4];exact (Ab (f.2 l e).1 (g.2 l e).1).1};have l2:=Dd c.length pz (a.c&&&b.c) e2.1 (z5 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=q5 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=hE i m t;have d:∀ l < c.length,f7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=f7 ((pz+(a.c&&&b.c)) - nw.c) l/\f7 ((pz+(a.c&&&b.c)) - nw.c) l+f7 nw.c l=f7 pz l+f7 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:f7 (a.c&&&b.c) l<=f7 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\o5 (g4 za) (h5 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),k4 za q (w.tt&&&za))/\f7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+j3 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:j3 ws l=f7 a.c l+f7 b.c l+j3 r l:=by{rw[Li y l];simp only[j3,bq,cp];omega};have s0:j3 (nw::r) l=f7 nw.c l+j3 r l:=by{simp only[j3,bq,cp]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},k4 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,k4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),k4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:f7 a.c l=0/\f7 b.c l=0;{have z1:f7 (a.c&&&b.c) l=0:=by{rw[C4,h0.1,h0.2];rfl};rcases Ki av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Kc c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Kg c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Dy (j w hw)),by omega⟩}};{have o1:f7 a.c l=1\/f7 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:k4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>Y9 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>Y9 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(jP u2 t3).2 o1;rw[C4] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:N),x.c < 64^c.length->(∀ l < c.length,f7 x.c l<=1)->(x=a\/x=b)->r4 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have i7:=q5 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨i7.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[i7.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:j3 (nw::x::r) l=f7 x.c l+j3 (nw::r) l:=by{simp only[j3,bq,cp];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=q5 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=q5 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:j3 (nw::a::b::r) l=f7 a.c l+f7 b.c l+j3 (nw::r) l:=by{simp only[j3,bq,cp];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma gX {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W N}{a nw:N}(d3:f9 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ h5 M a.tt)(y:ws.Perm (a::r))(q:r4 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=f7 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;r4 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,f7 a1 l<=62/\f7 a1 l=f7 pz l - f7 a.c l):=by have e:=z8 d3;have d:=q5 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\o5 (g4 n) (h5 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),k4 n j (w.tt&&&n))/\f7 (pz - a.c) l+h4+j3 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cl,cm g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:j3 ws l=f7 a.c l+j3 r l:=by{rw[Li y l];simp only[j3,bq,cp]};have h3:j3 (nw::r) l=f7 a.c l+j3 r l:=by{simp only[j3,bq,cp,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},k4 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,k4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),k4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:f7 a.c l=0;{rcases Kj (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Kc v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Kh v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Dy (i w hw)),by omega⟩}};{have t:k4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,N4 (z _ c3)];rcases (E1 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=q5 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:j3 (nw::a::r) l=f7 a.c l+j3 (nw::r) l:=by{simp only[j3,bq,cp];omega};rw[d.2 l g] at b0;omega}
lemma hC {M:ℕ}{d j:W (ℕ×ℕ)}{i:W N}{a b:N}(e:aa)(l:∀ w ∈ i,f9 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (d4 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):d4 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[j1,j8,A5,an,al,aq] at f;rw[<- f];cases c:(d4 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=AC:=by
    by_contra h1;have m:a.s0.testBit r=AB:=by cases t:a.s0.testBit r<;>simp_all
    have g:(d4 i).testBit r=AB:=by
     rw[n1,n8,bp];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AC:=by
    by_contra h1;have m:b.s0.testBit r=AB:=by cases t:b.s0.testBit r<;>simp_all
    have g:(d4 i).testBit r=AB:=by
     rw[n1,n8,bp];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,j8,j1,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma jM {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f9 M c d a)(h:f9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,j8,j1,A5,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma jN {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f9 M c d a)(h:f9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,j8,j1,A5,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Z1 {g d e c:W N}{a b w:N}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ f1 d e c):w ∈ g:=by rw[f];unfold f1 at h;simp only[bg,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Jz {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W N}{a b k:N}{a0:aa}(j:∀ w ∈ q,f9 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:d8 AC (g2 a1 a0 a b::k::f1 h i g)=2^c.length - 1):d4 q=2^c.length - 1:=by rw[n1];have ha:f9 M c e a:=j a (f ▸ by simp);have hb:f9 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,n8];by_cases p:r < c.length;{simp only[p,decide_true,bp];have m:(d8 AC (g2 a1 a0 a b::k::f1 h i g)).testBit r=AB:=by{rw[o,ap];simp[p]};rw[n8,bp] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases jM ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,Z1 f s,d⟩}};{simp only[p,decide_false,BE];intro w y;change ¬ w.s0.testBit r=AB;rw[p3 (j w y)];simp[p]}
lemma gM (m:W N)(r:ℕ):(f4 m).testBit r=AB<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=AB/\t.s1.testBit r=AB:=by induction m with | nil=>simp only[f4,cf,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[f4,an,al,ad,af,Ea,bp,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BB o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[cg] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[bR,ci] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Jf {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W N}{a b g w:N}{q:aa}(o0:(ws.map N.tt).Nodup)(e2:∀ u ∈ ws,f9 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ f1 j l c)(y:k7 ((2^d.length - 1)^^^f4 ws) w=AC):l4 (2^d.length - 1) (g2 o q a b::g::f1 j l c)=AC:=by set p:=2^d.length - 1;have ha:f9 M d s a:=e2 a (a1 ▸ by simp);have hb:f9 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=Z1 a1 v;have t:f9 M d s w:=e2 w c3;have i:(a::b::f1 j l c).map N.tt |>.Nodup:=by{have hp:List.Perm (a::b::f1 j l c) ws:=by{rw[a1];unfold f1;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BL;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map N.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,bL _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(f1 j l c).map N.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=g2 o q a b::g::f1 j l c;have b2:∀ r,w.s1.testBit r=AB->(f4 ws).testBit r=AC->(f4 f).testBit r=AC:=by{intro r b1 e3;by_contra htrue;have ht:(f4 f).testBit r=AB:=by{cases h:(f4 f).testBit r<;>simp_all};rw[gM] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu l0=>M7 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AC:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=AC:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(g2 o q a b).s1.testBit r=AC:=by{cases h:(g2 o q a b).s1.testBit r with | false=>rfl | true =>{rcases jN ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=AC:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=g2 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,cg] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,bR,cg] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,bR] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,bR,ci] at a0;have a2:f1 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Z1 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (Z1 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,bq,List.nodup_append,az,bg,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:k7 (p^^^f4 f) w=AC:=by{unfold k7 at y ⊢;simp only[BM] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=AB->w.s1.testBit r=AB)->beq (land (p^^^f4 ws) e) 0=AC->beq (land (p^^^f4 f) e) 0=AC:=by{intro e o1 h4;have m1:land (p^^^f4 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^f4 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^f4 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[cf,j8,al];cases hm:e.testBit r;{simp};{simp only[CD];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=p4 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=AB:=by{simp[p,p0]};have h0':((p^^^f4 f)&&&e).testBit r=AC:=by{rw[<- j8,hz',cf]};rw[al,hm,CD,aq,e1] at h0';cases hd:(f4 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[N8];have d3:f.all (k7 (p^^^f4 f))=AC:=by{rw[List.all_eq_false];exact⟨w,bL _ (bL _ v),by simp[c1]⟩};simp[d3]
lemma M9 {l d e c:W N}{a b w:N}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ f1 d e c:=by rw[f] at j;unfold f1;simp only[bg,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Jm {g:W N}(c:(g.map N.tt).Nodup){x y:N}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[bq,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma iJ {r p s m:W N}{a b i h:N}(f:(r.map N.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:N->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f1 p s m,P w=AB:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,M9 g (bs.mp d).1 h1.1 h1.2,(bs.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,M9 g (bs.mp c).1 h2.1 h2.2,(bs.mp c).2⟩};exfalso;have e:((r.filter P).map N.tt).Nodup:=f.sublist (List.filter_sublist.map N.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[bq,List.map_nil,az,BV] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,bq,AL,bq] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=AB:=by{rw[<- Jm f (g ▸ (bs.mp c).1) (by simp) a0];exact (bs.mp c).2};have a2:P b=AB:=by{rw[<- Jm f (g ▸ (bs.mp d).1) (by simp) q];exact (bs.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,cg] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,bR] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma iI {m p q l:W N}{a b j i g:N}{us:W N}(s:(m.map N.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:N->aa)(r:m.filter P=j::i::g::us):∃ w ∈ f1 p q l,P w=AB:=by have c:((m.filter P).map N.tt).Nodup:=s.sublist (List.filter_sublist.map N.tt);rw[r] at c;simp only[bq,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,M9 o (bs.mp f).1 c1.1 c1.2,(bs.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,M9 o (bs.mp e).1 c2.1 c2.2,(bs.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,M9 o (bs.mp d).1 z.1 z.2,(bs.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Lz {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f9 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=AC:=by rw[e.hs1,e.hlo,e.hhi,aq,x7,x6];have f:¬ r < c.length:=by{omega};simp[f]
lemma Dk {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->c5->aa)(i:W N)(a4:∀ w ∈ i,f9 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (d4 r) (b5 r)=g1 M g l (2^d.length - 1) e (m+2) AC v q r)(b3:c=AB->∀ v q r,r.length=succ i.length->nK v q (d4 r) (b5 r)=g1 M g l (2^d.length - 1) e (m+2) AC v q r)(h:(v5 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>g1 M g l (2^d.length - 1) e (m+2) AC s.ls s.pz s.ws)=AB):y4 M (2^d.length - 1) e (d4 i) ls pz c nD nK (b5 i)=AB:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Jn _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold K1 at p;dsimp only at p;cases y:F1 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:y3 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Ls,List.any_cons,any_nil,CC,ble_eq.mpr c0,ai,<- c2,n1,ad] at p;have b1:beq (lor (d4 i) a.s1) t=AB:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (d8 AC z) (d8 AC o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (d4 i) a.s1=t:=by{intro x hx d1;rw[n1];apply ao;intro r;rw[j1,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=AB:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- j1,h,ap];simp[hr]);rw[<- hx] at b2;have c3:d8 AC i|||a.s1=((d8 AC z|||d8 AC o)|||a.a0)|||a.s0:=by{rw[hs,C5,T1,w7,<- jS qa];apply ao;intro j;simp only[an,g3];cases (d8 AC z).testBit j<;>cases (d8 AC o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,n8,p4 qa];have h0:i.any (fun w=>(g3 AC w).testBit r)=AC:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=AB;rw[p3 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold y4;apply (Kv _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[La M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[n1] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[n1] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma gI {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->c5->aa}{d:W N}{u1 u2:N}(a2:∀ w ∈ d,f9 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:k7 ((2^c.length - 1)^^^f4 d) u1=AC)(a3:k7 ((2^c.length - 1)^^^f4 d) u2=AC):y4 q (2^c.length - 1) m (d4 d) ls pz f nD nK (b5 d)=AC:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,k7 (e^^^f4 d) u=AC->∃ r,e.testBit r=AB/\(d4 d).testBit r=AC/\∀ a ∈ d,a≠u->a.s1.testBit r=AC:=by{intro u hu hv;unfold k7 at hv;simp only[BM] at hv;have h4:∃ r,(land (e^^^f4 d) u.a0).testBit r=AB:=by{by_contra k;push Not at k;have hz:land (e^^^f4 d) u.a0=0:=ao fun r=>by{rw[cf];cases h:(land (e^^^f4 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2};rcases h4 with ⟨r,hr⟩;rw[j8,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=AB/\u.s0.testBit r=AC:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=AB->u.s1.testBit r=AB:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=AB:=by{have h3:r < c.length:=by{by_contra n;rw[Lz j r (cn n)] at g;cases g.1};change (2^c.length - 1).testBit r=AB;rw[ap];exact decide_eq_true h3};have z:(f4 d).testBit r=AC:=by{have h1':=hr.1;rw[s] at h1';cases hd:(f4 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=AC:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (M7 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[n1,n8];cases h:d.any (fun w=>(g3 AC w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[g3,g.2])};{have b1:=a2 a ha;rw[g3,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,i7,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (d4 d) a.s1) e=AC:=fun a ha=>o3 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[j1,an,k2,e1 u1 h1 b0,i7] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[j1,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->N9 q e m (d4 d) ls pz f nD nK (b5 p) v p0=AC:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[N9,b5];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma jL {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:j7)(f:(c.ws.map N.tt).Nodup)(i:∀ w ∈ c.ws,f9 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=f7 c.pz l)(a1:c.ws.length<=k+4):(n9 d c.ws||(v4 M (2^b2.length - 1) (j9 a4.length) (k+2) (nb,c)).any (fun q=>g1 M d g (2^b2.length - 1) (j9 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB->g1 M d g (2^b2.length - 1) (j9 a4.length) (k+3) nb c.ls c.pz c.ws=AB:=by intro h;set m:=2^b2.length - 1;set gd:=j9 a4.length;set r5:=h6 M d g m gd k;unfold g1;dsimp only;rw[J9,D1];rw[ad] at h;cases d2:n9 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold v4 at t;rw[D1] at t;have e0:c.ws.length=k+4->(if beq (d8 AC c.ws) m then (p6 M m gd AC (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(AC,s)) else []).any (fun q=>g1 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=AB->(h6 M d g m gd (succ k)).fTight c.ls c.pz (d4 c.ws) (b5 c.ws)=AB:=fun i0 hk=>by{dsimp only[h6];cases a3:beq (d4 c.ws) m;rw[<- n1,a3] at hk;simp at hk;dsimp only;rw[<- n1,a3] at hk;simp only[i8,AT,bj] at hk;rw[Kd];obtain⟨o,a,p,b,j,z,e,v⟩:=(G2 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Jr e i0).mpr v;apply (C2 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Ds AC i0 z).trans hP⟩;exact inr ⟨y,(Ds AB i0 z).trans hP⟩};cases nb;{simp only[ah,aj,i8] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[h6];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (d4 c.ws) m=AB/\N0 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (b5 c.ws)=AB:=by{cases a3:beq (d4 c.ws) m;rw[<- n1,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- n1,a3] at t;simp only[i8,AT,bj] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(G2 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Ka e c0).mpr v;exact (Jt c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,N2 d h1,d2,l0.1];exact l0.2;simp only[o3 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bj,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[h6];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:U3 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (d4 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (b5 c.ws)=AB:=by{unfold U3;rw[i3,ad];rcases t with hB | hU;{left;rw[w5];obtain⟨o,a,p,b,j,z,e,v⟩:=(G2 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Km e g0).mpr v;apply (C2 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Eg AC rfl g0 z).trans hP⟩;exact inr ⟨y,(Eg AB rfl g0 z).trans hP⟩};{right;exact Dk g gd (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact G6 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact G6 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,N2 d h1,d2];exact k0;simp only[o3 h1];exact k0};{dsimp only[h6];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(v5 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>g1 M d g m gd (k+2) AC s.ls s.pz s.ws)=AB->y4 M m gd (d4 c.ws) c.ls c.pz AB (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (b5 c.ws)=AB:=fun hU=>Dk g gd (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=G6 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(G3 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (d4 c.ws) m->(p6 M m gd AB (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>g1 M d g m gd (k+2) AB s.ls s.pz s.ws)=AB->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,m8 c.ls a.tt b.tt (g2 gd e a b).tt=AB/\(r3 M d g m gd k c.pz e a b c.ws (f1 o p j)=AB\/(p5 M d g m gd k c.pz d0 e a b c.ws (f1 o p j)=AB/\(d0=AB\/l4 m (g2 gd e a b::a::f1 o p j)=AB\/l4 m (g2 gd e a b::b::f1 o p j)=AB))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(G2 ..).mp hB;simp only[AE] at v;rw[J1] at v;dsimp only at v;simp only[o3 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),g3,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,i7,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold r3;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold p5;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨i7,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold p5;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:d8 AC (g2 gd e a b::a::b::f1 o p j)=lor (d4 c.ws) (g2 gd e a b).s0:=by{rw[De,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have z4:b ∈ c.ws:=by{rw[z];simp};have k1:d4 c.ws=m:=hC e i t0 z4 (beq_eq.mp (by rwa [<- l2]));have p0:d0=AB:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (g2 gd e a b).s0=d8 AC (g2 gd e a b::a::b::f1 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold p5;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ f1 o p j->k7 (m^^^f4 c.ws) w=AC->¬ (l4 m (g2 gd e a b::a::f1 o p j)=AB\/l4 m (g2 gd e a b::b::f1 o p j)=AB):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[Jf f i z (inl rfl) hw hv] at r0;cases r0};{rw[Jf f i z (inr rfl) hw hv] at k0;cases k0}};unfold Fa;cases a3:beq (d4 c.ws) m;{dsimp only[Nat.add];rw[Mf];cases hf:c.ws.filter (fun w=>!k7 (xor m (f4 c.ws)) w) with | nil =>{rw[i3,ad];rcases t with hB | hU;{left;rw[w5];apply (C2 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AC a3.symm hB;have hK:=a0.elim J2 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(G5 AC AC a2 z (by simp)).trans hK⟩;exact inr ⟨y,(G5 AC AB a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[i3,ad];rcases t with hB | hU;{left;rw[Lq,w5];apply (C2 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AC a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (r3 M d g m gd k c.pz e a b c.ws (f1 o p j)) (p5 M d g m gd k c.pz AC e a b c.ws (f1 o p j)) (beq b.tt u1.tt)) (p5 M d g m gd k c.pz AC e a b c.ws (f1 o p j)) (beq a.tt u1.tt)=AB:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact J2 hd};{cases h0};{have s0:beq a.tt u1.tt=AB\/beq b.tt u1.tt=AB:=by{by_contra hnot;push Not at hnot;have e3:=bs.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (M9 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Dv AC a2 z).trans b4⟩;exact inr ⟨y,(Dv AB a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:y4 M m gd (d4 c.ws) c.ls c.pz AB (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (b5 c.ws)=AC:=by{have q0:((u1::u2::k3).map N.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map N.tt);have e3:=bs.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bs.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact gI i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AC a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Lr,w5];apply (C2 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (r3 M d g m gd k c.pz e a b c.ws (f1 o p j)) (AA (r3 M d g m gd k c.pz e a b c.ws (f1 o p j)) (p5 M d g m gd k c.pz AC e a b c.ws (f1 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (r3 M d g m gd k c.pz e a b c.ws (f1 o p j)) (p5 M d g m gd k c.pz AC e a b c.ws (f1 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AB:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact J2 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=iJ f z (fun w=>!k7 (m^^^f4 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Dw AC a2 z).trans b4⟩;exact inr ⟨y,(Dw AB a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[Ac,w5];apply (C2 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:r3 M d g m gd k c.pz e a b c.ws (f1 o p j)=AB:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=iI f z (fun w=>!k7 (m^^^f4 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(S9 AC a2 z).trans hd⟩;exact inr ⟨y,(S9 AB a2 z).trans hd⟩}}}};{rw[i3,ad];rcases t with hB | hU;{left;rw[w5];apply (C2 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;have hK:=a0.elim J2 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(G5 AB AC a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(G5 AB AB a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[h6];have j0:=beq_eq.mp h3;unfold Ez;rw[i3,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(G2 ..).mp hB;simp only[AE] at v;rw[J1] at v;dsimp only at v;simp only[U1 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),E7 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,o3 (by omega:succ c.ws.length≠succ (succ (succ k))),g3,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (d4 c.ws) m;{rw[Ac,w5];apply (C2 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:J5 M d g m gd k c.pz e a b c.ws (f1 o p j)=AB:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold J5;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Jz _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Jz _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Dn AC j0 z).trans hD⟩;exact inr ⟨y,(Dn AB j0 z).trans hD⟩};{have hF:C7 M d g m gd k c.pz e a b c.ws (f1 o p j)=AB:=by{unfold C7;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [Z0,A8] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [Z0,A8] at b0,e4⟩,hf⟩,hn⟩}};exact (Kk j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Dk g gd (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i c0 (E7 (by omega)).symm (fun _ _ r hr=>(G3 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[i8] at t;exact e0 (beq_eq.mp h4) t}}
lemma kM {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=AB/\o.testBit pq.1=AB/\M.testBit pq.2=AB/\o.testBit pq.2=AC)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ m2 (g4 p.1) (h5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W N}(j0:(t.map N.tt).Nodup)(f0:∀ w ∈ t,f9 M q f w)(z2:r4 m0 f (k+3) nb.toNat pz t)(zi:n7 (g4 M) (h5 M) o nb.toNat ls zs (t.map N.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map N.tt≠[o]):∃ (c:j7) (nb':aa),(if !nb||beq t.length (k+4) then d8 AC t=2^q.length - 1/\nb'=AC/\c ∈ p6 M (2^q.length - 1) (j9 f.length) AC (k+3) t.length ls pz t t [] 0 else (nb'=AB/\c ∈ p6 M (2^q.length - 1) (j9 f.length) AB (k+3) t.length ls pz t t [] 0)\/(nb'=AC/\c ∈ v5 M (2^q.length - 1) (j9 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f9 M q f w)/\r4 m0 f (k+2) nb'.toNat c.pz c.ws/\n7 (g4 M) (h5 M) o nb'.toNat c.ls k3 (c.ws.map N.tt).toFinset:=by have xg:=q2 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=Y7 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=j9 f.length;have x4:∀ l < f.length,32<=f7 pz l:=(D9 f.length pz z2.1).mp (T0 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:i9 (g4 M) (h5 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W N),(g.map N.tt).Nodup->(∀ w ∈ g,f9 M q f w)->(g.map N.tt).toFinset=insert z m->(chkT=AB->g.length=k+3)->(chkS=AB->g.length=k+2)->⟨cls,b0,g⟩ ∈ D0 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold D0;cases chkT;{simp only[k8];cases chkS;{simp};{simp[Ke hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[S8 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:N) (r:W N),d8 d (nw::x::r)=y->beq (lor (g3 d nw|||d8 d r) (g3 d x)) y=AB:=by{intro d nw x r hc;rw[beq_eq,j1,<- hc,w7,w7];apply ao;intro i;simp only[an];cases (g3 d nw).testBit i<;>cases (d8 d r).testBit i<;>cases (g3 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=q2 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=u8 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map N.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg N.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:N} {l0 l1 a1:W N},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map N.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ g4 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n7 (g4 M) (h5 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f9 M q f w)->(g.map N.tt).toFinset=insert z m->d8 d g=y)->∃ c ∈ p6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f9 M q f w)/\r4 m0 f (k+2) nu_out c.pz c.ws/\n7 (g4 M) (h5 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=q2 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BL;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BL (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=fun hm=>(az.mp s1).1 (bL _ hm);have t0:b.tt ∉ r.map N.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map N.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,f9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:y3 M z t=AB:=Lh b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:m8 ls a.tt b.tt z=AB:=mE ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨AC,h⟩) (fun h=>⟨AB,h⟩)};let nw:N:=g2 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:f9 M q f nw:=by{have xn:shiftRight gd 5=u9 f.length:=iM f.length;cases e<;>(simp only[nw,g2,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact mI d2 p0 | exact nA d2 p0)});have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have z4:(t.map N.tt).toFinset=insert a.tt (insert b.tt (r.map N.tt).toFinset):=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map N.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- z4,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W N:=match s,k1 with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,AC=>d1 | true,AC=>d1 - a.c | false,AB=>d1 - b.c | true,AB=>(d1 - a.c) - b.c;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map N.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,f9 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BU,aN,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=gR (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (iK z2 zy) x4 s k1;have a2:r4 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt N.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=T0 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[D9 f.length d1 e2];intro l hl;have y0:=(D9 f.length b0 a2.1).mp c1 l hl;have e4:=z8 d2;have w0:=z8 p0;have xc:∀ j < f.length,31<=f7 d1 j:=fun j hj=>by{have hq:f7 d1 j+f7 nw.c j=f7 pz j+f7 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((z8 e3).2 j hj).1;omega};have hsub_le:f7 b0 l<=f7 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(q5 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(q5 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=q5 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=q5 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:d8 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (d8 d l0)) (d8 d l1)) (d8 d a1)=d8 d r:=by{simp[r,C5,bc]};have xf:⟨z,b0,g⟩ ∈ q3 M y gd d (k+3) t.length ls pz t a b (g3 d a) (g3 d b) (lor (lor 0 (d8 d l0)) (d8 d l1)) r a1 e:=by{unfold q3;have hpor':m8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AB:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[j8,j1,<- o0] using zw};have hfr':(if e then K0 M z t else J6 z t)=AB:=by{cases e<;>simp only[↓reduceIte,ac];exact gW qa;exact hI qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=kI (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BS])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,g2] using h1};have r5:beq (land d1 gd) gd=AB:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:N)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (d8 d l0)) (d8 d l1)) (d8 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=g3 d nw|||d8 d r:=by{rw[k2,j1,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,k8,bg];have w2:∀ (x:N),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (g3 d nw|||d8 d r) (g3 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||A4 y (d8 d r) nw.s0 nw.a0 x.s0 x.a0) then D0 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=AB:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AB:=beq_eq.mpr c1;have i7:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||A4 y (d8 d r) nw.s0 nw.a0 x.s0 x.a0)=AB:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact jD hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,i7,xl,Bool.or_true,CE,i8];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AB:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have i7:beq (g3 d nw|||d8 d r) y=AB:=by{simpa[beq_eq,w7] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (d8 d r) nw.s0) y||beq (lor (d8 d r) nw.a0) y))=AB:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact jC hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,i7,xm,CE,i8];exact t3 nu_out m b2 AC (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AB:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AB:=beq_eq.mpr c1;simp only[r2,y1,CE,i8];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ p6 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ p6 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply hM l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f1 (l0.reverse++[]) l1.reverse a1=r from by simp[f1,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n7 (g4 M) (h5 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f9 M q f w)->(g.map N.tt).toFinset=insert z m->d8 d g=y)->∃ c ∈ p6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f9 M q f w)/\r4 m0 f (k+2) nu_out c.pz c.ws/\n7 (g4 M) (h5 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=lT zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (lM M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=AB;{have zo:d8 AC t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Di hp f0 xg;simp at zl};{exact S8 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:n7 (g4 M) (h5 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt N.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:ab ℕ) m;have:=ck wa.tt {wb.tt};simp at this;omega};exact gZ k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Di hp a0 (e1 ▸ q2 h4));exact⟨c,AC,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=AC:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>Dl hp a0 (e1 ▸ l3));exact⟨c,AB,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:n7 (g4 M) (h5 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=q2 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=u8 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt N.tt,<- br j0,hs];have:=bx ({a.tt}:ab ℕ) m;rw[bv] at this;omega};have qa:y3 M z t=AB:=Lh b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:F1 ls a.tt z=AB:=lS ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BB zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BL};have v0:((a::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=(az.mp v0).1;have r0:(r.map N.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,f9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:N:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:f9 M q f nw:=by{subst z1;exact mJ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have z4:(t.map N.tt).toFinset=insert a.tt (r.map N.tt).toFinset:=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (r.map N.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- z4,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=gX (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map N.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,f9 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BU,aN,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt N.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=T0 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[D9 f.length (pz - a.c) e2];intro l hl;have y0:=(D9 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=z8 d2;have zf:=q5 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:d8 AC g=y:=Di hp a0 (e1 ▸ x1);have k2:lor (lor 0 (d8 AC l0)) (d8 AC a1)=d8 AC r:=by{simp[r,C5]};have xq:⟨z,b0,g⟩ ∈ K1 M y gd (k+3) t.length ls pz t a (lor 0 (d8 AC l0)) r a1:=by{unfold K1;simp only[show F1 ls a.tt (xor M a.tt)=AB from by simpa[A5,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=AB from beq_eq.mpr x2,show y3 M (xor M a.tt) t=AB from by simpa[A5,<- z1] using qa,ag,k8,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:N)=nw from by simp[nw,z1],show lor (lor (lor 0 (d8 AC l0)) (d8 AC a1)) a.a0=g3 AC nw|||d8 AC r from by rw[k2,j1,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (g3 AC nw|||d8 AC r) y=AB from by simpa[beq_eq,w7] using q0]};{right;have r2:ble (succ t.length) (k+3)=AB:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr c1;have i7:beq (lor (g3 AC nw|||d8 AC r) a.s0) y=AB:=a3 AC nw a r q0;simp only[r2,y1,i7,CE,i8,BV];rfl}};have zm:⟨z,b0,g⟩ ∈ v5 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ v5 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=jI l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=AC:=o3 (by omega);exact⟨⟨z,b0,g⟩,AC,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma iY {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=AB/\a3.testBit pq.1=AB/\M.testBit pq.2=AB/\a3.testBit pq.2=AC)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ m2 (g4 p.1) (h5 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W N),(i.map N.tt).Nodup->(∀ w ∈ i,f9 M b3 a4 w)->r4 avM_fn a4 k r.toNat pz i->n7 (g4 M) (h5 M) a3 r.toNat ls zs (i.map N.tt).toFinset->zs.length<=k->g1 M a3 (M^^^a3) (2^b3.length - 1) (j9 a4.length) k r ls pz i=AB:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=Y7 e d;cases r<;>simp[g1,J8,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact Dj e (q2 d) f};{exact Dj e (q2 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Kn e (fun w hw=>(o w hw).sub) c1 b2 (q2 d) f};{exact Kn e (fun w hw=>(o w hw).sub) c1 b2 (q2 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=u8 (q2 d);rw[br e,bt] at hc;omega};have q:∀ l < a4.length,32<=f7 pz l:=(D9 a4.length pz m.1).mp (T0 a0 e o m (q2 d) f);apply @jL M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map N.tt=[a3];{left;simp[J8,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=kM hp a0 e o m d f hg;unfold v4;simp only[D1];by_cases v:(!r||beq i.length (k+4))=AB;{simp only[v,i8] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (d8 AC i) (2^b3.length - 1)=AB:=beq_eq.mpr z;simp only[a1,i8,AT,bj,bp];exact⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def E5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*E5 tt rest
def E6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*E6 tt rest
lemma iA (e:ℕ)(c:W (ℕ×ℕ)):U4 (E5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[E5],fun l g=>by simp at g⟩ | cons p d h =>{unfold E5;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cd,ce];have:=h.1;omega};{cases l with | zero =>{rw[q9];simp only[AZ];have i:((if beq (land e p.1) 0 then 1 else 0)+64*E5 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j8] using j} | succ l =>{rw[q8];have m:((if beq (land e p.1) 0 then 1 else 0)+64*E5 e d)/64=E5 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cr g)}}}
lemma iB (e:ℕ)(c:W (ℕ×ℕ)):U4 (E6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[E6],fun l g=>by simp at g⟩ | cons p d h =>{unfold E6;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cd,ce];have:=h.1;omega};{cases l with | zero =>{rw[q9];simp only[AZ];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*E6 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j8] using j} | succ l =>{rw[q8];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*E6 e d)/64=E6 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cr g)}}}
lemma Aa {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W N}(p:∀ w ∈ g,f9 M f c w)(h:g.length<=63):j5 g < 64^c.length/\∀ l < c.length,f7 (j5 g) l=j3 g l/\j3 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[j5,j3,Z8],by simp[j3]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,f9 M f c x:=fun x r=>p x (bL _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=z8 m
  have j:=Dd c.length w.c (j5 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change f7 (w.c+j5 d) l=f7 w.c l+j3 d l /\
   f7 w.c l+j3 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def k9:ℕ:=36
def e9:ℕ:=68719476735
def i5:ℕ:=18609705132
lemma lO:e9=2^k9 - 1:=by decide +kernel
lemma N5 (r:ℕ):e9.testBit r=decide (r < k9):=by rw[lO,ap]
def Md:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def nY (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def E9:W (W aa):=Md.map nY
def a8:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def R2 (M:ℕ):ab ℕ:=(a8.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d6 (M k:ℕ):Prop:=¬ m2 (g4 M) (h5 M) (i5&&&M) k 1 (R2 M)
def K6 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:N):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (v9 e w.tt)&&beq w.hi (v8 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (E5 w.tt d)&&beq w.b (E6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (u9 d.length) w.c)
def R3 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):N :=
 let lo:=v9 e w
 let hi:=v8 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=E5 w d
 let b:=E6 w d
 let c:=lor a b
 let nc:=xor (u9 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def A0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then A0 xs d else A0 xs (x::d)
lemma Ee {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:N} (h:K6 M d c w=AB):f9 M d c w:=by
 unfold K6 at h;simp only[af,ca,beq_eq,j8,j1,A5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact iA w.tt c
 . rw[p];exact iB w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def i6 (N:W (W aa)) (i:ℕ):ℕ:=B8 (N.map fun w=>w.getD i AC)
lemma jX (N:W (W aa)) (i r:ℕ):(N.map fun w=>w.getD i AC).getD r AC=(N.getD r []).getD i AC:=by simp only[cl,CA];cases N[r]?<;>simp
lemma A9 (N:W (W aa)) (i r:ℕ):(i6 N i).testBit r=(N.getD r []).getD i AC:=by rw[i6,Ed,jX]
lemma En {N:W (W aa)} {r:ℕ} (h:r < N.length):N.getD r [] ∈ N:=by simp only[cl,cm h,Option.getD_some];exact bu h
lemma Em {N:W (W aa)} {r:ℕ} (h:N.length<=r):N.getD r []=[]:=by simp[BG h]
lemma jZ {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AC=w.getD i AC:=by
 simp only[step,cl];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BG (by simp;omega),BG (by omega)]
lemma jY {w:W aa} {g:Gate}:(step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by simp[step]
lemma Lu (N:W (W aa)) (g:Gate) (r:ℕ):(N.map (fun w=>step w g)).getD r []=if r < N.length then step (N.getD r []) g else []:=by
 simp only[cl,CA];by_cases h:r < N.length
 . simp[h]
 . simp[h]
lemma Fc {N:W (W aa)} {L:ℕ} (c:∀ w ∈ N,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):i6 (N.map (fun w=>step w g)) i=i6 N i:=by
 apply ao;intro r;rw[A9,A9,Lu];by_cases h:r < N.length
 . simp only[h,↓reduceIte];rw[jZ (by rw[c _ (En h)];exact d)]
 . simp only[h,↓reduceIte];rw[Em (cn h)]
lemma kR {N:W (W aa)} {L:ℕ} (c:∀ w ∈ N,w.length=L) {i:ℕ} (d:L<=i):i6 N i=0:=by
 apply ao;intro r;rw[A9,cf];by_cases h:r < N.length
 . exact List.getD_eq_default _ _ (by rw[c _ (En h)];exact d)
 . rw[Em (cn h)];rfl
lemma lW {N:W (W aa)} (hN:N.length=k9) (i r:ℕ) (hr:k9<=r):(i6 N i).testBit r=AC:=by rw[A9,Em (by omega)];rfl
lemma Mb {x:ℕ} (c:∀ r,k9<=r->x.testBit r=AC):x&&&e9=x:=by apply ao;intro r;rw[al,N5];by_cases h:r < k9<;>simp[h];exact c r (cn h)
lemma Me {x:ℕ} (c:∀ r,k9<=r->x.testBit r=AC):x|||e9=e9:=by apply ao;intro r;rw[an,N5];by_cases h:r < k9<;>simp[h];exact c r (cn h)
def Fe (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma E8 {N:W (W aa)} {L:ℕ} (d:∀ w ∈ N,w.length=L) (e:N.length=k9) (g:Gate) (z:ℕ) (c:∀ r,(r < k9->z.testBit r=g.op.eval (g.inputs.map fun i=>(N.getD r []).getD i AC))/\(k9<=r->z.testBit r=AC)):i6 (N.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[A9,Lu];by_cases h:r < N.length
 . simp only[h,↓reduceIte];have:=jY (w:=N.getD r []) (g:=g);rw[d _ (En h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Mh:GateOp->aa
 | GateOp.not=>AB
 | _=>AC
def B1 (gs:W Gate):ℕ:=(gs.filter fun g=>Mh g.op).length
lemma gP (C:Circuit):B1 C.gates=PEqualNP.NotBracket.notCount C:=by unfold B1 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma kT {N:W (W aa)} {L:ℕ} (t:∀ w ∈ N,w.length=L) (o:N.length=k9) (av:ab ℕ) (c:∀ i,k4 e9 av (i6 N i)) (g:Gate) (hg:Fe g):∃ z,(k4 e9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ g4 e9 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ h5 e9 a))/\i6 (N.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=lW o;have s:∀ r,k9<=r->e9.testBit r=AC:=fun r f=>by rw[N5];simp;omega
 have hmk':∀ r,r < k9->e9.testBit r=AB:=fun r f=>by rw[N5];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨e9,inl (inr (inl rfl)),E8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),E8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨e9,inl (inr (inl rfl)),E8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i6 N i,inl (c i),E8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[A9,GateOp.eval],m i r⟩
  . refine ⟨i6 N i,inl (c i),E8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[A9,GateOp.eval],m i r⟩
  . refine ⟨e9^^^i6 N i,?_,E8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:e9^^^i6 N i=0
        . exact inl (inl e)
        . by_cases d:e9^^^i6 N i=e9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i6 N i,l,ba.mpr ⟨cs _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,A9,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i6 N i&&&i6 N j,?_,E8 t o _ _ ?_⟩
    . by_cases e:i6 N i&&&i6 N j=0
      . exact inl (inl e)
      . by_cases d:i6 N i&&&i6 N j=e9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bf,Mb (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Mb (m i)];exact c i
            . by_cases he:i6 N i=i6 N j
              . left;rw[he,cc];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[A9,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨i6 N i|||i6 N j,?_,E8 t o _ _ ?_⟩
    . by_cases e:i6 N i|||i6 N j=0
      . exact inl (inl e)
      . by_cases d:i6 N i|||i6 N j=e9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,BZ];exact c j
          . rw[b0,bd,Me (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,cj];exact c i
            . rw[a0,Me (m i)] at d;exact absurd rfl d
            . by_cases he:i6 N i=i6 N j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[A9,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨e9^^^i6 N i,?_,E8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:e9^^^i6 N i=0
        . exact inl (inl e)
        . by_cases d:e9^^^i6 N i=e9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i6 N i,l,ba.mpr ⟨cs _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,A9,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def U8 (gs:W Gate) (N:W (W aa)):W (W aa):=gs.foldl (fun N g=>N.map (fun w=>step w g)) N
lemma lE (c:W Gate):∀ N,U8 c N=N.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro N;simp[U8]
 | cons g c d=>intro N;show U8 c (N.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma lF (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Fe g)
  (m:tgt≠0) (l:tgt≠e9) :
  ∀ (L:ℕ) (N:W (W aa)) (av:ab ℕ),(∀ w ∈ N,w.length=L)->N.length=k9 ->
   (∀ i,k4 e9 av (i6 N i))->∀ o,i6 (U8 gs N) o=tgt ->
   m2 (g4 e9) (h5 e9) tgt gs.length (B1 gs) av:=by
 induction gs with
 | nil =>
  intro L N av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L N av hl hN d o ho;obtain ⟨z,hz,f⟩:=kT hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ N.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(N.map (fun w=>step w g)).length=k9:=by simp[hN]
  have e:B1 gs<=B1 (g::gs):=by
   unfold B1;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k4 e9 av (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Fc hl g hi];exact d i
    exact inl (J3 (ih (fun g hg'=>hg g (bL _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k4 e9 (insert z av) (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Fc hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     J3 (ih (fun g hg'=>hg g (bL _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k4 e9 (insert z av) (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Fc hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:B1 (g::gs)=B1 gs+1:=by
     unfold B1;rw[AR,ite_eq_left (by simp[Mh,j])];simp
    have h:B1 (g::gs) - 1=B1 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (bL _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma nB:E9.length=k9:=by decide +kernel
lemma Mg:∀ w ∈ E9,w.length=12:=by decide +kernel
lemma Do:i5≠0/\i5≠e9/\i5&&&e9=i5:=by decide +kernel
lemma lZ:(AG 12).all (fun i=>let x:=i6 E9 i
 beq x 0||beq x e9||(a8.map (fun u=>land u e9)).contains x)=AB:=by decide +kernel
def Z5 (i j w:Nat):Nat:=X9 (CH 2 i) fun pi=>X9 (CH 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q89 (i j w:Nat):Z5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Z5;rw[Fm,Fm,Aw,Aw];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma iR (i j w k:Nat):(Z5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q89];by_cases e:i=j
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
def m9:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Z5 i j (m9 xs w)
def Dt:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Dt xs)
lemma S7 (c:W (Nat×Nat)) (w k:Nat):(m9 c w).testBit k=w.testBit (Dt c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (iR i j _ k).trans (e _)
lemma iO (c:W (Nat×Nat)):Function.Injective (m9 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Dt c).surjective k;simpa only[S7] using congrArg (fun z:Nat=>z.testBit j) d
lemma iN (c:W (Nat×Nat)) (a b:Nat):m9 c (a&&&b)=m9 c a&&&m9 c b:=by apply ao;intro j;simp only[S7,al]
lemma iZ (c:W (Nat×Nat)) (a b:Nat):m9 c (a|||b)=m9 c a|||m9 c b:=by apply ao;intro j;simp only[S7,an]
lemma iP (c:W (Nat×Nat)) (a b:Nat):m9 c (a^^^b)=m9 c a^^^m9 c b:=by apply ao;intro j;simp only[S7,aq]
lemma iC (c:W (Nat×Nat)):m9 c 0=0:=by apply ao;intro j;simp[S7]
lemma Dc (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):m2 (g4 m) (h5 m) g k nu s->m2 (g4 (m9 i m)) (h5 (m9 i m)) (m9 i g) k nu (s.image (m9 i)):=by
 let f:=m9 i;have t:Function.Injective f:=iO i;have z0:f 0=0:=iC i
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
      . exact aN.mpr (inl (iN i a b))
      . rcases bb.mp h with rfl;exact aN.mpr (inr (bb.mpr (iZ i a b)))
    . simpa only[BR] using p nu _ n
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,ba.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bb.mp c with rfl;exact bb.mpr (iP i m a)
    . simpa only[BR] using p (nu - 1) _ n
def l8 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ m2 (g4 M) (h5 M) (i5&&&M) k 1 (l8 M A)
def H4:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::H4 xs (am/2) else H4 xs (am/2)
def B (am:ℕ):W ℕ:=H4 a8 am
lemma iF {M k:ℕ} (h:d6 M k):V M a8 k:=h
lemma Ko {M k:ℕ} (h:V M a8 k):d6 M k:=h
lemma lJ {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):l8 M A ⊆ l8 M d:=by intro x c;simp only[l8,ba,au,ar] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Js {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:V M c k):V M A k :=
 fun d=>e (J4 d (lJ h))
lemma hO {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AB) (e:V M c k):V M A k :=
 Js (fun a d=>bl.mp (bk.mp h a d)) e
lemma Z3 (L:W ℕ):∀ (d a:ℕ),a ∈ H4 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[H4] at c
 | cons x xs e =>
  intro d a c;simp only[H4] at c;split_ifs at c
  . rcases aw.mp c with rfl | f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
lemma gQ (c:ℕ) {M k:ℕ} (h:d6 M k):V M (B c) k :=
 Js (fun a d=>Z3 a8 c a d) h
def a7 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n7 (g4 M) (h5 M) (i5&&&M) 1 0 zs S
lemma Cx {M K:ℕ} {A:W ℕ} (h:a7 M A K []):V M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=Kq g;exact h e S d i (fun _ f=>nomatch f) c
lemma jK (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AB) (h1:a7 M s K e) (z:a7 M A K (w::e)):a7 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aw.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[l8,ba,au,ar] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def P0 (M:ℕ) (d:W ℕ) (l:W N):aa:=d.all (fun r=>(l.map N.tt).contains (land r M))
def m6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W N :=
 let e:=y5 M d (AG k9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (A0 raw []).map (R3 e f)
def T8 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W N)
  (A:W ℕ):aa :=
 let g:=y5 M d (AG k9)
 beq (land M e9) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j9 e.length) &&
 beq j (m5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map N.tt).Nodup &&
 f.all (K6 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map N.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def f6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=y5 M d (AG k9)
 beq (land M e9) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (j9 e.length) &&
 beq i (m5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m4 (M d f g:ℕ):aa :=
 let e:=y5 M d (AG k9)
 beq (land M e9) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c6 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (j9 d.length) &&
 beq f (m5 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c9 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:m4 M c d j=AB) (i:c6 M f g K e=AB):f6 M c d j f g K e=AB:=by unfold f6;unfold m4 at h;unfold c6 at i;simp only[af] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma jE (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W N) (A:W ℕ):T8 M c f i g h K e d A=(f6 M c f i g h K e&&decide (d.map N.tt).Nodup&&d.all (K6 M (y5 M c (AG k9)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map N.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ll:∀ (d c:W ℕ) (y:ℕ),y ∈ A0 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[A0]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AB
  . have g:x ∈ c:=bl.mp e;rw[A0,ite_eq_left e,f,aw];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[A0,ite_eq_right e,f,aw,aw];tauto
lemma jF:∀ (d c:W ℕ),c.Nodup->(A0 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[A0];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AB
  . rw[A0,ite_eq_left e];exact f c h
  . rw[A0,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma nX (c d:W (ℕ×ℕ)) (w:ℕ):(R3 c d w).tt=w:=rfl
lemma lB (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (R3 c d)).map N.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bq,e,nX]
lemma Lw (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(m6 M c d A).map N.tt=A0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 lB _ _ _
lemma kS {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AC) (f:beq y M=AC):K6 M c d (R3 c d y)=AB:=by unfold K6 R3;simp only[e,g,f,ah,CG,CD]
lemma Lv {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:N} (e:w ∈ m6 M c d A):∃ x ∈ A,w=R3 (y5 M c (AG k9)) d (land x M)/\beq (land x M) 0=AC/\beq (land x M) M=AC:=by
 simp only[m6,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Ll _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bs,ar,af,
  ca] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Ld {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:f6 M c e i f g K d=AB):T8 M c e i f g K d (m6 M c d A) A=AB:=by
 rw[jE,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Lw];exact jF _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Lv l;exact kS (by rw[j8,j8,be,cc]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((m6 M c d A).map N.tt).contains (land x M))=AB
   rw[Lw];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Ll _ _ _).mpr;left;simp only[bs,ar,af,ca];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Lv l;exact bl.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma F {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=lK d c
lemma gU {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:V M A d):V M A e :=
 fun f=>h (N6 f c (le_refl 1))
lemma iE {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AB) (h:a7 M A K c):a7 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma gJ {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):a7 M A K d:=by intro zs S e f _ c;exact h (J4 (N6 (Jp (q2 c)) e (le_refl 1)) f)
def g6 (Q M:Nat) (A:W Nat) (k:Nat):=¬ m2 (g4 M) (h5 M) (Q&&&M) k 1 (l8 M A)
def K5 (Q:Nat) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W N)
  (A:W ℕ):aa :=
 let g:=y5 M d (AG k9)
 beq (land M e9) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j9 e.length) &&
 beq j (m5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map N.tt).Nodup &&
 f.all (K6 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map N.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Mj (Q:Nat) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n7 (g4 M) (h5 M) (Q&&&M) 1 0 zs S
lemma Lb {Q:Nat} {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W N} {A k0:W ℕ} (h2:K5 Q M c p0 k1 m o K d z A=AB) (hL:∀ p ∈ d,g6 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>P0 M k0 l&&H7 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n7 (g4 M) (h5 M) c 1 0 zs (l.map N.tt).toFinset):Mj Q M A K k0:=by
 unfold K5 at h2
 simp only[af,ca,beq_eq,ble_eq,j8,A5,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=y5 M c (AG k9)
 have v:∀ pq ∈ g,M.testBit pq.1=AB/\c.testBit pq.1=AB /\
   M.testBit pq.2=AB/\c.testBit pq.2=AC:=Lj M c (AG k9)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ m2 (g4 p.1) (h5 p.1) (c&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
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
 have b0:(l.map N.tt).Nodup:=by
  have r2:(l.map N.tt).Sublist (z.map N.tt):=List.Sublist.map N.tt List.filter_sublist;exact zc.sublist r2
 have i:∀ w ∈ l,f9 M g d w:=fun w hw =>
  Ee (zb w (bs.mp hw).1)
 have e4:(l.map N.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[l8,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n7 (g4 M) (h5 M) c 1 0 zs (l.map N.tt).toFinset:=e4 ▸ o0;have htr':=q2 hpor'
 have h3:l.length<=K+1:=by
  have:=u8 htr';rw[br b0,bt] at this;omega
 have t2:=Df K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=Aa i (by omega)
 have b1:=q5 d.length (m5 K d) (j5 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cl,cm e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:r4 (fun M'=>l8 M' A) d K 1 (o - j5 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cl,cm e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,l8 (d.getD f (0,0)).1 A,by omega,ct _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have i7:(o - j5 l)&&&m=m:=by
  rw[l2];exact T0 (avM_fn:=fun M'=>l8 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=Dl v i htr';rw[hl,K2] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < k9,M.testBit b=AB/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[cf];by_cases h4:b < k9
      . by_cases a0:M.testBit b=AB
        . exact cu.mpr (k b h4 a0)
        . have s1:M.testBit b=AC:=cu.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,N5] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < k9,M.testBit b=AB/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < k9
      . by_cases a0:M.testBit b=AB
        . have y2:c.testBit b=AB:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AC:=cu.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,N5] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Ks,Z9,List.mem_flatMap,ar,bs,List.mem_range,
       af,ca]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:H7 k1 m o K l=AB:=by
  unfold H7;simp only[zi,ah,ai,af,ble_eq,beq_eq,j8];refine ⟨⟨⟨h3,i7⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact Dl v i htr'
    . simp only[ag];exact S8 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ke v b0 i htr' t h
    . rfl
 have k2:P0 M k0 l=AB:=by
  simp only[P0,bk,j8,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>P0 M k0 l&&H7 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma jW {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W N} {A k0:W ℕ} (h2:T8 M c p0 k1 m o K d z A=AB) (hL:∀ p ∈ d,V p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>P0 M k0 l&&H7 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n7 (g4 M) (h5 M) c 1 0 zs (l.map N.tt).toFinset):a7 M A K k0:=Lb (Q:=i5) h2 hL m1
lemma hH {K m:ℕ} (d:a8.all (fun x=>(land x e9==x)&&(x != 0)&&(x != e9))=AB) (h:a7 e9 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n7 (g4 e9) (h5 e9) i5 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&e9=x/\x≠0/\x≠e9:=by
  have f:=bk.mp d x (Z3 a8 m x e);simpa[af,j8,and_assoc] using f
 have j:i5&&&e9=i5:=Do.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact ba.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
lemma b8 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AB) (d:V M c k):V M A k:=hO h d
lemma d7 (c:ℕ) {M k:ℕ} (h:d6 M k):V M (B c) k:=gQ c h
lemma Cu {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:V M A d):V M A e:=gU c h
lemma b7 {M k:ℕ} (h:d6 M k):V M a8 k:=h
lemma f3 {M k:ℕ} (h:V M a8 k):d6 M k:=h
lemma e5 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AB) (g:a7 M d K c) (f:a7 M A K (w::c)):a7 M A K c:=jK w e g f
lemma d9 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AB) (h:a7 M A K c):a7 M A K d:=iE e h
lemma j4 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:V M A K):a7 M A K c:=gJ c h
lemma j6 {M K:ℕ} {A:W ℕ} (h:a7 M A K []):V M A K:=Cx h
lemma U {a b:aa} (h:(a&&b)=AB):a=AB:=(af a b ▸ h).1
lemma O {a b:aa} (h:(a&&b)=AB):b=AB:=(af a b ▸ h).2
lemma J {a b c d:aa} (h:(((a&&b)&&c)&&d)=AB):a=AB:=U (U (U h))
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AB):b=AB:=O (U (U h))
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AB):c=AB:=O (U h)
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AB):d=AB:=O h
def O6 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Y3 {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ O6 M A<->x ∈ l8 M A:=by
 simp only[O6,l8,bs,ar,ba,au,
  af,ca,j8]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cu.mpr (fun h=>e (beq_eq.mp h)),cu.mpr (fun h=>d (beq_eq.mp h))⟩
def a5 (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::a5 (n/4096)
def Z (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m9 xs M) M'&&beq (m9 xs (land i5 M)) (land i5 M')&&(O6 M A).all (fun x=>(O6 M' A').contains (m9 xs x))
lemma a6 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:Z e M f A g=AB) (h:V f g k):V M A k:=by unfold Z at c;simp only[af,beq_eq,j8,bk,bl] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Dc e M (i5&&&M) k 1 (l8 M A) l;rw[o,m] at hb';apply h;apply J4 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Y3.mp (d x (Y3.mpr j))
lemma Dp:∀ (c:W ℕ) (m:ℕ),c.Nodup->(H4 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[az] at e
  unfold H4
  split_ifs
  . rw[az]
    exact ⟨fun d=>e.1 (Z3 c (m/2) x d),Dp c (m/2) e.2⟩
  . exact Dp c (m/2) e.2
def h7 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub e9) M_sub&&!beq (land i5 M_sub) 0&&!beq (land i5 M_sub) M_sub&&ble K ((A.filter (fun u=>i4 M_sub u)).length+K_sub)
lemma h9 {M_sub K_sub K m:ℕ} (s:a8.all (fun x=>(land x e9==x)&&(x != 0)&&(x != e9))=AB) (c3:a8.Nodup) (c:h7 M_sub K_sub K (B m)=AB) (hL:V M_sub (B m) K_sub):a7 e9 (B m) K (B m):=by
 unfold h7 at c;simp only[af,ca,beq_eq,ble_eq,j8] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i5&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i5&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i5&&&e9=i5:=Do.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&e9=x/\x≠0/\x≠e9:=by
  have hp:=bk.mp s x (Z3 a8 m x hx);simpa[af,j8,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[l8,ba,au,ar] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact au.mpr o
  . intro hx;have o:=au.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=q2 l
 have g:∀ t ∈ (B m).toFinset,k4 M_sub (l8 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=au.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Cy j c2 c1 zs 1 (B m).toFinset (l8 M_sub (B m)) b2 g;have v:(B m).Nodup:=Dp a8 m c3
 have f:((B m).toFinset.filter (fun w=>i4 M_sub w=AB)) =
   ((B m).filter (fun w=>i4 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>i4 M_sub w=AB)).card =
   ((B m).filter (fun w=>i4 M_sub w)).length:=by
  rw[f,br (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (N6 d1 d (le_refl 1))
def O0 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W N->W ℕ->ℕ->ℕ->ℕ->W N->W j7
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W j7) []
    (let l:=f.reverse
     AA (motive:=fun _=>W j7) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l4 e l) (beq len K))
       (beq (d8 AC l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AF (motive:=fun _=>W j7) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W j7)
       (AA (motive:=fun _=>W j7) []
        (O0 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W j7) []
       (X9 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W j7) []
         (X9 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W j7) []
           (O0 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def o4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W N):W j7:=O0 h e K g M d (O7 AB d) 0 f 0 []
lemma kN (d c:W N):j5 (d++c)=j5 d+j5 c:=by
 induction d with
 | nil=>simp[j5]
 | cons w e ih=>change w.c+j5 (e++c)=(w.c+j5 e)+j5 c;omega
lemma Cz {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W N} (f:∀ w ∈ g,f9 M c e w) (r:ℕ) (j:c.length<=r):(d8 d g).testBit r=AC:=by
 rw[n8];simp only[BE];intro w h;have i:=Lz (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AB);rw[(f w h).hs0,al,i,bh];decide
 . change ¬ (w.s1.testBit r=AB);rw[i];decide
lemma Jq {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W N} (f:∀ w ∈ g,f9 M c e w) (h:d8 AC g=2^c.length - 1):d8 AB g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AB:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,n8,bp] at o;obtain ⟨w,j,d⟩:=o;rw[n8,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=AB at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Cz f r i,ap];simp[l]
lemma Jg {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W N} (i:p.Sublist f) (h:∀ w ∈ l,f9 M c d w) (g:∀ w ∈ f,f9 M c d w) (e:d8 AB (l++p)=2^c.length - 1):lor (d8 AB l) (d8 AB f)=2^c.length - 1:=by
 apply ao;intro r;change ((d8 AB l)|||(d8 AB f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AB:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,C5,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[n8,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(d8 AB f).testBit r=AB:=by
      rw[n8,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Cz h r j,Cz g r j,ap];simp[q]
lemma hZ {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W N} (m:∀ w ∈ p,f9 M l c w) (s:∀ w ∈ q,f9 M l c w) (v:(p++q).length<=K+1) (hg:(m5 K c - j5 (p++q))&&&j9 c.length=j9 c.length):(m5 K c - j5 p)&&&j9 c.length=j9 c.length:=by
 have y:=Df K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,f9 M l c w:=fun w hw=>by
  rcases bg.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=Aa o (by omega);have i:=Aa m (by simp at v;omega)
 have h:=q5 c.length (m5 K c) (j5 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cl,cm d];exact bu d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=q5 c.length (m5 K c) (j5 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cl,cm d];exact bu d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[D9 c.length _ h.1] at hg;rw[D9 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:j3 p e<=j3 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[j3]
  | cons w ws ih=>simp only[bR,j3];exact Nat.add_le_add_left ih _
 omega
lemma Jh {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W N),l2.Sublist s->((c.reverse++s).map N.tt).Nodup->(∀ w ∈ c.reverse++s,f9 M d lanes w)->P0 M c3 (c.reverse++l2)=AB->H7 (2^d.length - 1) (j9 lanes.length) (m5 K lanes) K (c.reverse++l2)=AB->(⟨0,m5 K lanes - j5 (c.reverse++l2),c.reverse++l2⟩:j7) ∈ O0 (2^d.length - 1) (j9 lanes.length) K c3 M s (O7 AB s) c.length (m5 K lanes - j5 c.reverse) (d8 AB c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold H7 at v;simp only[af,ca,ble_eq,beq_eq,j8] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AB:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:d8 AB c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jq t l
  unfold O0
  have h0:(!c.isEmpty&&beq (d8 AB c.reverse) (2^d.length - 1))=AB:=by
   simp[c1,l1]
  have e4:AA
    (AA AB (l4 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (d8 AC c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AB:=by
   cases h1:c.length.beq (K+1)
   . simp only[o6];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m5 K lanes - j5 c.reverse,c.reverse⟩:j7) ∈
   AA (motive:=fun _=>W j7) [] [⟨0,m5 K lanes - j5 c.reverse,c.reverse⟩]
    (AA
     (AA AB (l4 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (d8 AC c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,f9 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:f9 M d lanes w:=t w (BH _ (List.mem_cons_self));have i:∀ x ∈ s,f9 M d lanes x:=fun x hx=>t x (BH _ (bL _ hx))
  have k1:∀ x ∈ c.reverse++l2,f9 M d lanes x:=fun x hx=>by
   rcases bg.mp hx with ha | hl
   . exact g x ha
   . exact t x (BH _ (z.subset hl))
  have h:=v;unfold H7 at h;simp only[af,ca,ble_eq,beq_eq,j8] at h
  have m:d8 AB (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jq k1 l
  rw[kK AB (w::s)];unfold O0;simp only[bg];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AC:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bq,az] at h4;rw[AL,bg] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map N.tt hsub').subset c2)
   have j:lor (d8 AB c.reverse) (d8 AB s)=2^d.length - 1 :=
    Jg hsub' g i m
   simp only[a1,j,CG]
   have hnd':((c.reverse++s).map N.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map N.tt)
   have hwf':∀ x ∈ c.reverse++s,f9 M d lanes x:=fun x hx=>by
    rcases bg.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=AB:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aF] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:j5 (w::c).reverse=j5 c.reverse+w.c:=by
    rw[ay,kN];change j5 c.reverse+(w.c+0)=_;omega
   have e2:sub (m5 K lanes - j5 c.reverse) w.c =
     m5 K lanes - j5 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,f9 M d lanes x:=fun x hx=>by
    rw[ay,bg,BV] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,f9 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m5 K lanes - j5 (w::c).reverse)&&&j9 lanes.length =
     j9 lanes.length:=by
    apply hZ o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (d8 AB c.reverse) w.s1=d8 AB (w::c).reverse:=by
    rw[ay,C5];change (d8 AB c.reverse)|||w.s1=(d8 AB c.reverse)|||(w.s1|||0);simp
   have j:lor (d8 AB (w::c).reverse) (d8 AB s)=2^d.length - 1:=by
    apply Jg hsub' o i;rw[q];exact m
   simp only[y,o6,↓reduceIte,Fm,e2,j8,a2,CG,b0,j]
   have hnd':(((w::c).reverse++s).map N.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,f9 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma Mi {Q:Nat} {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W N} {A k2:W ℕ} (b2:K5 Q M d a2 c2 j f K c m A=AB) (hL:∀ p ∈ c,g6 Q p.1 A (p.2 - 1)) (k1:(o4 c2 j f K k2 M m).all (fun s=>!g1 M d a2 c2 j K AB s.ls s.pz s.ws)=AB):Mj Q M A K k2:=by
 have m1:=b2;unfold K5 at b2
 simp only[af,ca,beq_eq,ble_eq,j8,A5,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=y5 M d (AG k9)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Lj M d (AG k9)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ m2 (g4 p.1) (h5 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,f9 M a1 c w:=fun w hw=>Ee (x w hw);apply Lb m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - j5 l,l⟩:j7) ∈ o4 c2 j f K k2 M m:=by
  unfold o4;rw[d3,r,t]
  have h1:=Jh p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[j5,d8] using h1
 have c3:∀ w ∈ l,f9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map N.tt).Nodup:=k.sublist (i.map N.tt);have htr':=q2 d2
 have p1:l.length<=K+1:=by
  have:=u8 htr';rw[br e1,bt] at this;omega
 have o0:=Df K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=Aa c3 (by omega)
 have z:=q5 c.length (m5 K c) (j5 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cl,cm e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:r4 (fun t2=>l8 t2 A) c K 1 (f - j5 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cl,cm e];exact bu e
  have i7:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,l8 (c.getD g (0,0)).1 A,by omega,ct _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,i7.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=iY (avM_fn:=fun t2=>l8 t2 A) s0 r2 h3 o K AB 0
  (f - j5 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - j5 l,l⟩ c1;change !g1 M d a2 c2 j K AB 0 (f - j5 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma jA {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W N} {A k2:W ℕ} (b2:T8 M d a2 c2 j f K c m A=AB) (hL:∀ p ∈ c,V p.1 A (p.2 - 1)) (k1:(o4 c2 j f K k2 M m).all (fun s=>!g1 M d a2 c2 j K AB s.ls s.pz s.ws)=AB):a7 M A K k2:=Mi (Q:=i5) b2 hL k1
lemma e6 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:f6 M c f i e g K d=AB) (m:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(o4 i e g K j M (m6 M c d A)).all (fun s=>!g1 M c f i e K AB s.ls s.pz s.ws)=AB):a7 M A K j :=
 jA (Ld l) m h
lemma f8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:f6 M c f i e g K d=AB) (l:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(o4 i e g K [] M (m6 M c d A)).all (fun s=>!g1 M c f i e K AB s.ls s.pz s.ws)=AB):V M A K :=
 Cx (e6 j l h)
lemma n5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:f6 M c f i e g K d=AB) (m:∀ p ∈ d,d6 p.1 (p.2 - 1)) (h:(o4 i e g K [] M (m6 M c d a8)).all (fun s=>!g1 M c f i e K AB s.ls s.pz s.ws)=AB):d6 M K :=
 Ko (f8 j (fun p l=>iF (m p l)) h)
lemma iD {M c f j e g K:ℕ} {d:W (ℕ×ℕ)} {A l:W ℕ} {i:W N} (q:i=m6 M c d A) (m:f6 M c f j e g K d=AB) (o:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(o4 j e g K l M i).all (fun s=>!g1 M c f j e K AB s.ls s.pz s.ws)=AB):a7 M A K l:=by subst q;exact e6 m o h
lemma iQ {M c f j e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {i:W N} (o:i=m6 M c d A) (l:f6 M c f j e g K d=AB) (m:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(o4 j e g K [] M i).all (fun s=>!g1 M c f j e K AB s.ls s.pz s.ws)=AB):V M A K:=by subst o;exact f8 l m h
abbrev V0 (cell target ngoal m60 guard k:ℕ) (s:j7):aa :=
 !g1 cell target ngoal m60 guard k AB s.ls s.pz s.ws
abbrev U6 (cell target ngoal m60 guard k:ℕ) (q:aa×j7):aa :=
 !g1 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (o4 M60 GD BI K req M (m6 M T L A)).all (V0 M T NG M60 GD K)
lemma kG {K v t:ℕ} {g:W ℕ} (b0:f6 e9 i5 t v 0 0 K []=AB) (y:a8.all (fun x=>(land x e9==x)&&(x != 0)&&(x != e9))=AB) (a2:(o4 v 0 0 K [] e9 (m6 e9 i5 [] a8)).all (fun s=>g.any (fun m=>s.ws.map N.tt==B m))=AB) (a1:∀ m ∈ g,a7 e9 (B m) K (B m)):d6 e9 K:=by
 have c:=Ld (A:=a8) b0;have a0:=c;unfold T8 at c
 simp only[af,ca,beq_eq,ble_eq,j8,A5,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=y5 e9 i5 (AG k9)
 have i:∀ w ∈ m6 e9 i5 [] a8,f9 e9 r [] w :=
  fun w hw=>Ee (k w hw)
 apply Ko;apply Cx;apply jW a0 a9;intro l hl zs hz hp;obtain ⟨d,j⟩:=bs.mp hl;have p:l.Sublist (m6 e9 i5 [] a8):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - j5 l,l⟩:j7) ∈
   o4 v 0 0 K [] e9 (m6 e9 i5 [] a8):=by
  unfold o4
  have h1:=Jh (lanes:=[]) b1 (fun _ h=>by cases h)
   (m6 e9 i5 [] a8) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,j9,m5] using z)
  rw[q];simpa[j5,d8,j9,m5] using h1
 have h:=bk.mp a2 ⟨0,0 - j5 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact hH y (a1 m hm) zs hz hp
lemma Mk {M T ng d gd bi k:Nat} {A:W Nat} {ds:W (Nat×Nat)}
 (h:K5 T M T ng d gd bi k ds (m6 M T ds A) A=AB)
 (hs:∀ p ∈ ds,g6 T p.1 A (p.2-1))
 (hd:(o4 d gd bi k [] M (m6 M T ds A)).all
 (fun s=>!g1 M T ng d gd k AB s.ls s.pz s.ws)=AB):g6 T M A k:=by
 have e:=Mi h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=Kq hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
abbrev cv:=[(801045487,13)]
abbrev cw:=[(255651855,10)]
abbrev cx:=[(251719695,9)]
abbrev cy:=[(783999022,10)]
abbrev cz:=[(255652800,10)]
abbrev da:=[(255651840,9)]
abbrev db:=[(218157069,8)]
abbrev dc:=[(7516193223,8)]
abbrev dd:=[(255651855,11)]
abbrev de:=[(251720655,11)]
abbrev df:=[(119304647,11)]
abbrev dg:=[(664535079,9)]
abbrev dh:=B 4031
abbrev di:=B 4094
abbrev dj:=B 4091
abbrev dk:=B 3839
abbrev dl:=B 3967
abbrev dm:=B 4093
abbrev dn:=B 2047
abbrev dp:=B 4063
abbrev dq:=B 4027
abbrev dr:=B 4087
abbrev dt:=B 4030
abbrev du:=B 3583
abbrev dv:=B 2043
abbrev dw:=B 2039
abbrev dx:=B 4079
abbrev dy:=B 4029
abbrev dz:=B 2046
abbrev ea:=B 2015
abbrev eb:=B 3551
abbrev ec:=B 3807
abbrev ed:=B 3838
abbrev ee:=B 3835
abbrev ef:=B 3823
abbrev eg:=B 3575
abbrev eh:=B 3579
abbrev ei:=B 3071
abbrev ej:=B 4023
abbrev ek:=B 4015
abbrev el:=B 3999
abbrev em:=B 3831
abbrev en:=B 3963
abbrev eo:=B 3935
abbrev ep:=B 3959
abbrev er:=B 3837
abbrev et:=B 3582
abbrev eu:=B 2045
abbrev ev:=B 2975
abbrev ew:=B 2031
abbrev ex:=B 3966
abbrev ey:=B 3039
abbrev ez:=B 3581
abbrev fa:=B 3965
abbrev fb:=8726282760
abbrev fc:=4363141380
abbrev fd:=1056964608
abbrev fe:=2181570690
abbrev ff:=34905131040
abbrev fg:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fh:=16515072
abbrev fi:=67645734912
abbrev fj:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev fk:=1090785345
abbrev fl:=0x7fffffffffffffff
abbrev fm:=258048
abbrev fo:=0x7ffffffffffffffffffffffff
abbrev fp:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fq:=0xffffffffffffffff
abbrev fs:=801045487
abbrev ft:=51266911215
abbrev fu:=16361779215
abbrev fv:=0xfffffffffffffffffffffffff
abbrev fw:=255652800
abbrev fx:=0xffffffffffffffffffffffff
abbrev fy:=783999022
abbrev fz:=784001966
abbrev ga:=255651855
abbrev gb:=0x7ffffffff
abbrev gc:=16110120975
abbrev gf:=0xfffffffffffffff
abbrev gg:=11814043659
abbrev gh:=14176800781
abbrev gi:=16106189775
abbrev gj:=0xfffffffff
abbrev gk:=16361780160
abbrev gl:=0x820820820
abbrev gm:=0x820820820820
abbrev gn:=0x20820820
abbrev gp:=251720655
abbrev gq:=0x1011821c32042852c63073883c9
abbrev gu:=664537575
abbrev gv:=46182346795
abbrev gw:=0xc31041451c63073483c9
abbrev gx:=16357848015
abbrev gy:=0x410820c32442852c63473883c9
abbrev ia:=784001920
abbrev ib:=766955565
abbrev ic:=0xfffff
abbrev ie:=11451115
abbrev ig:=0x820820820820820820820820820820820820820820820
abbrev ii:=83906565
abbrev ij:=16361780175
abbrev ik:=0x20820820820
abbrev il:=50105576259
abbrev im:=13962104832
abbrev io:=255652815
abbrev ip:=1161334956
abbrev iq:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ir:=0x820820820820820820820820820
abbrev it:=0x1411821c32442852c63473883c9
abbrev iu:=0x1011421c32042452c63073483c9
abbrev iv:=0x20820820820820820820820820
abbrev iw:=1863687
abbrev ix:=11811160075
abbrev iy:=0xc32042452c63073483c9
abbrev iz:=0x7fffffffffffffffffffffffffffffffffff
abbrev ja:=788724719
abbrev jb:=0x20820
abbrev jc:=13958696973
abbrev jd:=0x820820820820820820820820
abbrev je:=0x820c31041851c63073883c9
abbrev jf:=0x7ffffffffffffffffffffff
abbrev jg:=0x20820820820820820820820
abbrev jh:=9666035721
abbrev ji:=0x820820
abbrev jj:=218157069
abbrev jk:=7518027783
abbrev jl:=10119590
abbrev jm:=12516335
abbrev jn:=1864135
abbrev jo:=14180208640
abbrev jp:=0x820820820820820
abbrev jq:=713452355
abbrev jr:=664694823
abbrev js:=187478731
abbrev jt:=9666072576
abbrev ju:=9663713289
abbrev jv:=620908581
abbrev jw:=251720640
abbrev jx:=15200444419
abbrev jy:=0x20820820820820
abbrev jz:=0x3ffff
abbrev ka:=87593132
abbrev kb:=10385895
abbrev kc:=204521472
abbrev kd:=11814088715
abbrev ke:=11811205824
abbrev kf:=3461120
abbrev kg:=2929344
abbrev kh:=0x820c32042852c63073883c9
abbrev ki:=119304192
abbrev kj:=1161334796
abbrev kk:=68719476736
abbrev kl:=13962051584
abbrev km:=12250030
abbrev kn:=11814044352
abbrev ko:=755159085
abbrev kp:=255651840
abbrev kq:=234939278
abbrev kr:=119275520
abbrev ks:=0xffffffff
abbrev kt:=0x410820c31441851c63473883c9
abbrev ku:=0xa69a68a28a28a289e7a289258a49249249a69e49279e79a79e78e79a79e79e49a79249249259659e29629249249279a7927924
abbrev kv:=0x41041041041041001001041041041041000041040001040001041041040041040000000001040040000040000001001000000
abbrev kw:=0x41001000001000000040000001040000000000041041001000001000040001000000000040041000000001000001000000040
abbrev kx:=0x40041041001000041041041040000000000000000001000000000001000000040000000000000000000000000000000000000
abbrev ky:=0x40041040000000041041040001000001000001001040041040001000040040001000000000000041001001041040001041001
abbrev kz:=0x40040000040001000001000000040040041000000001001001000041000000000041001040000040000000000001000001000
abbrev la:=1864128
abbrev lc:=1573254
abbrev ld:=0x1000040001001000040000000000000040000001041001040000000001041040040040040001000000041040001041000041
abbrev lf:=0x1000001041040000000001000000000000040000000040001040000001000001000000001041000040000000000040000000
abbrev lg:=0x1000000040041001000000000000000041001001000041040000040040040001000000000000040001000041000040001000
abbrev lh:=53261
abbrev li:=11814089419
abbrev lj:=11814089408
abbrev lk:=11814088704
abbrev ll:=0x820820820820820820820820820820820
abbrev lm:=713190146
abbrev ln:=218157901
abbrev lp:=151031817
abbrev lq:=0x40041000000040000000000001041001040000000000041000001001040040000041001000000040040000040001001000
abbrev lr:=0x1001000040040040000000001000001040041040000040001001041000001001041000000000040000001040000041040
abbrev lu:=20805
abbrev lv:=0x40041000001000000000000040040000040000001041040001000001041000001041041040000000001041040001
abbrev lw:=766955520
abbrev lx:=688033833
abbrev ly:=620757029
abbrev lz:=187478027
abbrev ma:=117469639
abbrev mb:=117469632
abbrev md:=2928640
abbrev me:=13958697805
abbrev mf:=10918505
abbrev mg:=0x820820820820820820
abbrev mh:=7518028224
abbrev mi:=0x20820820820820820
abbrev mj:=783998976
abbrev ml:=771943296
abbrev mm:=749912108
abbrev mn:=70811820
abbrev mo:=251719695
abbrev mq:=221564928
abbrev mr:=201375756
abbrev ms:=0xffffffffffffff
abbrev mt:=50466061295
abbrev mu:=46182170667
abbrev mv:=44034162729
abbrev mw:=28679
abbrev mx:=15032672259
abbrev my:=14176801600
abbrev mz:=14176747533
abbrev na:=2663040
abbrev nd:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev nf:=87593088
abbrev nh:=749912064
abbrev ni:=238609280
abbrev nj:=168059712
abbrev nk:=168058883
abbrev nl:=7633633728
abbrev nm:=49404373934
abbrev nn:=46182346752
abbrev np:=45771
abbrev nq:=44023582761
abbrev nr:=33814343711
abbrev ns:=16357848000
abbrev nt:=16110121920
abbrev nv:=16106188815
abbrev nx:=15200445248
abbrev ny:=13962105664
abbrev nz:=12249984
abbrev oa:=11010090
abbrev ob:=1077448716
abbrev oc:=1022607420
abbrev od:=102236544
abbrev oe:=0x810c31841451c63873483c9
abbrev og:=87592972
abbrev oh:=9961510
abbrev oi:=7635468736
abbrev oj:=145635
abbrev ol:=1161334912
abbrev oo:=637536678
abbrev oq:=40349204517
abbrev os:=39738146853
abbrev ot:=15267324800
abbrev ou:=11814044363
abbrev ov:=9963942
abbrev ow:=70811692
abbrev ox:=65535
abbrev oy:=1863680
abbrev oz:=11012778
abbrev pa:=771940398
abbrev pb:=7516193216
abbrev pc:=713187330
abbrev pe:=664535079
abbrev pf:=5452595205
abbrev pg:=5368729605
abbrev ph:=234938382
abbrev pk:=218157056
abbrev pl:=187478016
abbrev pm:=184595147
abbrev pn:=167977
abbrev po:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev pp:=70811776
abbrev pr:=66588500030
abbrev ps:=50478379055
abbrev pt:=50176122926
abbrev pu:=49085153325
abbrev pv:=48330362925
abbrev pw:=45108169386
abbrev py:=44023414825
abbrev rb:=42540466215
abbrev rc:=40812153254
abbrev rd:=39728447525
abbrev re:=17476
abbrev rf:=16357786575
abbrev rg:=15200183107
abbrev rh:=14176800768
abbrev ri:=10383399
abbrev rj:=10226151
abbrev rk:=10117158
abbrev rl:=0x30260368f15e460761
abbrev rm:=0x1012023031842853861c72c83c9
abbrev rn:=0x1012023031442453461c72c83c9
abbrev ro:=174762
abbrev rp:=8915106
abbrev rq:=2929355
abbrev rr:=738377772
abbrev rs:=654473703
abbrev rt:=218103821
abbrev ru:=187433664
abbrev rv:=119304640
abbrev rx:=119275968
abbrev ry:=85217280
abbrev rz:=7635468743
abbrev sc:=7518027776
abbrev sd:=7516192775
abbrev se:=5453905920
abbrev sf:=5370019845
abbrev sg:=1157664908
abbrev sh:=11184768
abbrev si:=9850917
abbrev sj:=45105946627
abbrev sk:=16110121935
abbrev sl:=15200445251
abbrev sn:=15032442894
abbrev so:=15032410947
abbrev sp:=13962104845
abbrev sq:=13958643725
abbrev sr:=13019136001
abbrev ss:=11811160768
abbrev su:=0xa238e38e38e18e69a19678659658a69a18e38a59e79e7
abbrev sv:=0x480502543
abbrev sw:=0x3810825039843455064c794844950a5cba0c38e48f910
abbrev sx:=1580558348327
abbrev sy:=872628276
abbrev s2:=721599211
abbrev s3:=698781696
abbrev s4:=647498112
abbrev s5:=637689894
abbrev s6:=54093
abbrev s7:=50331843
abbrev s8:=469876764
abbrev s9:=45243
abbrev ta:=234938368
abbrev tb:=221565760
abbrev tc:=201376512
abbrev td:=184595136
abbrev te:=167797571
abbrev tf:=117440967
abbrev tg:=0x7fffffffffffff
abbrev th:=0x3fffffffffffff
abbrev ti:=0x18018130278520630738880b38d7d12520d33d4857
abbrev tj:=8788065
abbrev tk:=3994575
abbrev tm:=3993615
abbrev tn:=3728270
abbrev tp:=3222024192
abbrev tq:=1835463
abbrev ts:=1161334924
abbrev tu:=1157664780
abbrev tv:=1157664768
abbrev tw:=1077448832
abbrev tx:=1076400168
abbrev ty:=1073778828
abbrev tz:=0x8320960c64d68f751515
abbrev ua:=58254
abbrev ub:=56784
abbrev uc:=29127
abbrev ud:=87068716
abbrev ue:=83923084
abbrev uf:=83922956
abbrev ug:=798912
abbrev uh:=798723
abbrev ui:=62415
abbrev uj:=49085153280
abbrev uk:=49073541165
abbrev ul:=48330362880
abbrev um:=46171077355
abbrev uo:=42540466176
abbrev uq:=37590138915
abbrev ur:=37580963875
abbrev ut:=18609704972
abbrev uu:=15036112910
abbrev uv:=14180155392
abbrev uw:=0xffffffffffffffffffffffffffffffffffff
abbrev ux:=0x60700848964d04e4cf69309409575915a5db
abbrev uy:=0x5c15025434c544d759
abbrev uz:=0x24860c64d6ce68f554
abbrev va:=9701733
abbrev vb:=783813504
abbrev vc:=783810606
abbrev vd:=713190144
abbrev ve:=704801603
abbrev vf:=664694784
abbrev vg:=647651366
abbrev vh:=553650273
abbrev vi:=3727374
abbrev vj:=3702956
abbrev vk:=251659215
abbrev vl:=168059715
abbrev vm:=1331520
abbrev vn:=119304647
abbrev vo:=119304199
abbrev vp:=0x21861
abbrev vq:=0xc260c64d6ce68f554
abbrev vr:=48048
abbrev vt:=0x9a69a28a29249e79249a79e79e78a28a2
abbrev vu:=0x8e38e38e39a69a69a69a69a69a69a69a6
abbrev vw:=9666036288
abbrev vx:=9663677001
abbrev vy:=5370020160
abbrev vz:=0x120940d5
abbrev wc:=9853285
abbrev wd:=8785953
abbrev we:=87593100
abbrev wf:=83923116
abbrev wg:=47883
abbrev wh:=0x8a28a2
abbrev wi:=2575544076654180371294889052192
abbrev wj:=0x258659a69658a69a69a39249a69a6
abbrev wk:=0x20820820820820820820820820820
abbrev wl:=9150170671482912
abbrev wm:=732695275
abbrev wn:=704817834
abbrev wo:=704815146
abbrev wp:=698613801
abbrev wq:=679886849
abbrev wr:=647495718
abbrev wt:=587202595
abbrev wu:=579078467
abbrev wv:=335626260
abbrev ww:=238608398
abbrev wx:=218157888
abbrev wy:=187432971
abbrev wz:=178923
abbrev xa:=168043075
abbrev xb:=141474
abbrev xc:=119275527
abbrev xd:=0x8351531e35f3a1
abbrev xe:=66537906045
abbrev xf:=60942
abbrev xg:=51266908160
abbrev xh:=51266718656
abbrev xi:=51254590447
abbrev xj:=50478382016
abbrev xk:=49400670978
abbrev xl:=49392282435
abbrev xm:=49085337645
abbrev xn:=49073544000
abbrev xo:=47256354816
abbrev xp:=46182173419
abbrev xq:=45108166698
abbrev xr:=42530245095
abbrev xt:=41886157287
abbrev xu:=41886157248
abbrev xv:=37590141155
abbrev xw:=33294250015
abbrev xx:=16361717775
abbrev xy:=15204638739
abbrev xz:=15200183104
abbrev ya:=15032673088
abbrev yb:=12483
abbrev yc:=11811160779
abbrev yd:=10737689152
abbrev ye:=10737680387
abbrev yf:=0x8649239a18e5965965968a28a28
abbrev yg:=0x8619a69a29a59658619269a69a6
abbrev yh:=0x410820c31441851c62472882c9
abbrev yi:=0x41040000001040000041041041
abbrev yj:=0x404cc48d54f5d11de19f2612e3
abbrev yk:=0x4034630738844b652613694757
abbrev yl:=0x401cc18d20e2d1652613694757
abbrev ym:=0x259659659659659638e38e38e5
abbrev yn:=0x238e79e79e79e7861865964927
abbrev yo:=0x21924921964924924925961923
abbrev yp:=0x218a3924965925924924923963
abbrev yq:=9318435
abbrev yr:=8809283
abbrev yu:=3707052
abbrev yv:=1577092
abbrev yw:=1331205
abbrev yx:=0x228a2
abbrev yy:=0x228a1
abbrev yz:=0x1040001000001041001041041
abbrev za:=0x1000000001000000000041001
abbrev zb:=85459108
abbrev zd:=7518056455
abbrev ze:=7516193223
abbrev zf:=57582
abbrev zg:=53469
abbrev zh:=3222011907
abbrev zi:=19435656
abbrev zj:=143395
abbrev zk:=11983680
abbrev zl:=1157664896
abbrev zm:=11451072
abbrev zn:=1076400256
abbrev zo:=1076363272
abbrev zp:=1075314816
abbrev zq:=1073778860
abbrev zr:=0x8e38e38e48e49a38639a69a6
abbrev zt:=0x8a28a28e38e79259a68a28a7
abbrev zu:=0x8007c178320620968c64d60f
abbrev zv:=0x238e38e1
abbrev zw:=0xc224860c64d6ce68f751554
abbrev zx:=0x820c31041851c62072882c9
abbrev zy:=0x40000000000040001001040
abbrev zz:=0x269a69a69248e39a39669a6
abbrev L0:=0x259638e58a38e38e39a39a5
abbrev L3:=0x239a59a49a68e48e69a69a6
abbrev L6:=0x228a78a29259678e79e79e7
abbrev L8:=0x1040040041001041040041
abbrev St:=0x1040000001000040000041
abbrev aa0:=954204216
abbrev aa1:=801045440
abbrev aa2:=783813550
abbrev aa3:=766958445
abbrev aa4:=755161965
abbrev aa5:=732868651
abbrev aa6:=715825194
abbrev aa7:=715655850
abbrev aa8:=715653162
abbrev aa9:=683819024
abbrev ab0:=679624704
abbrev ab1:=654313959
abbrev ab2:=647653798
abbrev ab3:=630607909
abbrev ab4:=630456357
abbrev ab5:=61152
abbrev ab6:=587204800
abbrev ab7:=579231747
abbrev ab8:=503439390
abbrev ab9:=338788396
abbrev ac0:=335642636
abbrev ac1:=238608384
abbrev ac2:=238551936
abbrev ac3:=234881934
abbrev ac4:=221512512
abbrev ac5:=187478720
abbrev ac6:=184594443
abbrev ac7:=184550091
abbrev ac8:=184550080
abbrev ac9:=184549387
abbrev ad0:=167797504
abbrev ad1:=153391104
abbrev ad2:=151032393
abbrev ad3:=134234113
abbrev ad4:=0x4805c150254344d153759
abbrev ad5:=8792643
abbrev ad6:=3994560
abbrev ad7:=287043
abbrev ad8:=2658472
abbrev ad9:=0xc260c64d6ce68f554860
abbrev ae0:=0xc224864d6ce68f751554
abbrev ae1:=0xc224860c64d6ce68f860
abbrev ae2:=0xc224860c64d6ce68f554
abbrev ae3:=0x406466076c94cc48d54f
abbrev ae4:=0x40346307388652613694
abbrev ae5:=0x40041040041001041000
abbrev ae6:=(lh,5)
abbrev ae7:=(ii,5)
abbrev ae8:=(md,5)
abbrev ae9:=(kc,5)
abbrev af0:=(na,5)
abbrev af1:=(lp,5)
abbrev af2:=(kf,5)
abbrev af3:=(la,7)
abbrev af4:=(ju,5)
abbrev af5:=(zf,5)
abbrev af6:=(uc,8)
abbrev af7:=(ua,6)
abbrev af8:=(ro,6)
abbrev af9:=(mb,6)
abbrev ag0:=(ly,5)
abbrev ag1:=(jk,7)
abbrev ag2:=(fy,9)
abbrev ag3:=(pn,5)
abbrev ag4:=(ph,5)
abbrev ag5:=(oa,5)
abbrev ag6:=(mr,5)
abbrev ag7:=(kg,7)
abbrev ag8:=(jw,9)
abbrev ag9:=(iw,7)
abbrev ah0:=(iw,6)
abbrev ah1:=(gg,7)
lemma lH {M E z:Nat} {A:Finset Nat}
  (sub:M&&&E=M) (b:Bool)
  (h:Al (g4 M) (h5 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\Al (g4 E) (h5 E) b (A.image f) w:=by
 have nonflat (w:Nat) (hw:w&&&M=z) (hz:z≠0/\z≠M):w≠0/\w≠E:=by
  constructor
  . rintro rfl
    simp at hw
    exact hz.1 hw.symm
  . rintro rfl
    rw [Nat.and_comm,sub] at hw
    exact hz.2 hw.symm
 cases b with
 | false =>
  obtain ⟨x,y,hne,rfl,hxy⟩:=h
  have hfx:=agree x (by simp)
  have hfy:=agree y (by simp)
  have ne:f x≠f y:=by intro eq;rw [eq,hfy] at hfx;exact hne hfx.symm
  have hp:=Finset.mem_filter.mp hxy
  rcases Finset.mem_insert.mp hp.1 with h0 | h1
  . have eq:(f x&&&f y)&&&M=z:=by rw [E2,hfx,hfy,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw [H0,hfx,hfy,Finset.mem_singleton.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
 | true =>
  obtain ⟨x,rfl,hx⟩:=h
  have hz:=Finset.mem_filter.mp hx
  have eq:(E^^^f x)&&&M=z:=by rw [N4 sub,agree x (by simp),Finset.mem_singleton.mp hz.1]
  exact ⟨_,eq,f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Ly {M E z:Nat} {S S':Finset Nat} {b:Bool}
  (sub:M&&&E=M) (h:q6 (g4 M) (h5 M) b S z S')
  (f:Nat->Nat) (agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat) (g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   q6 (g4 E) (h5 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
 have ra:r ⊆ S:=by rw [eq];exact Finset.subset_union_right
 obtain ⟨w,split,hw⟩:=lH sub b hg f (fun x hx=>agree x (eq ▸ Finset.mem_union_left _ hx))
 have hn:w ∉ S.image f:=by
  intro h
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
  have old:=agree x hx
  rw [he,split] at old
  exact fresh (old.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x
 have gz:g z=w:=by simp [g]
 have gr:∀ x ∈ r,g x=f x:=by
  intro x hx
  have ne:x≠z:=fun h=>fresh (h ▸ ra hx)
  simp [g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
 . intro x hx
   rcases Finset.mem_insert.mp hx with rfl | old
   . rw [gz,split]
   . rw [gr _ old,agree _ (ra old)]
 . rw [eq,Finset.image_union]
 . rw [BR,gz,Finset.image_congr gr]
lemma kP {M E target:Nat} (sub:M&&&E=M) (zs:List Nat) :
  ∀ nu (S:Finset Nat) (f:Nat->Nat),
   i9 (g4 M) (h5 M) target nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=target/\vs.length=zs.length/\i9 (g4 E) (h5 E) y nu vs (S.image f):=by
 induction zs with
 | nil =>
  intro nu S f tr ok
  change S={target} at tr
  subst S
  exact ⟨f target,[],ok target (by simp),rfl,by simp [i9]⟩
 | cons z zs ih =>
  intro nu S f tr ok
  obtain ⟨S',hb | ⟨hn,hu,rest⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Ly sub hb.1 f ok
    obtain ⟨y,vs,hy,hlen,out⟩:=ih nu S' g hb.2 agree
    exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Ly sub hu f ok
    obtain ⟨y,vs,hy,hlen,out⟩:=ih (nu-1) S' g rest agree
    exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inr ⟨hn,step,out⟩⟩
def D4 (d:Nat):Nat:=2^(36+d)-1
def G1 (j:Nat):Nat:=i5+kk*j
lemma lG (d y:Nat) (hy:y&&&e9=i5) :
  ∃ j<2^d,y&&&D4 d=G1 j:=by
 change y&&&(2^36-1)=i5 at hy
 rw [AO] at hy
 change y % kk=i5 at hy
 unfold D4 G1
 rw [AO,Nat.pow_add]
 change ∃ j<2^d,y%(kk*2^d)=i5+kk*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right kk (2^d))
 have hb:y%(kk*2^d)<kk*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (kk*2^d)
 refine ⟨z/kk,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<kk)).2 (Nat.mul_comm kk (2^d) ▸ hb)
 . have h:z%kk=i5:=hm.trans hy
   rw [← h]
   exact (Nat.mod_add_div z kk).symm
def Ah (d j K:Nat) (U':List Nat):Prop :=
 ∀ y zs,y&&&D4 d=G1 j->zs.length≤K ->
  ¬i9 (g4 (D4 d)) (h5 (D4 d)) y 1 zs U'.toFinset
def Ep (d j K m k:Nat) (U':List Nat):Bool :=
 (m&&&D4 d==m)&&(G1 j&&&m != 0)&&(G1 j&&&m != m) &&
 decide (K≤k+(U'.toFinset.filter (fun w=>i4 m w=AB)).card)
lemma jO {d j K m k:Nat} {U':List Nat}
  (ok:Ep d j K m k U'=AB) (h:g6 (G1 j) m U' k) :
  Ah d j K U':=by
 simp only [Ep,BJ,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok
 intro y zs hy hl tr
 have hp:y&&&m=G1 j&&&m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (D4 d),sub]
 have inv:∀ x ∈ U'.toFinset,k4 m (l8 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact Or.inl h0
  by_cases h1:x&&&m=m
  . exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
   ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=Cy sub (by rw [hp];exact hn) (by rw [hp];exact hf) zs 1 _ _ tr inv
 rw [hp] at proof
 exact h (N6 proof (by omega) (le_refl 1))
abbrev Eq:=Nat×Nat×Nat
def kQ (d K:Nat) (U':List Nat) (b:Eq):Bool :=
 (b.1&&&D4 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K ≤ b.2.2+(U'.toFinset.filter (fun w=>i4 b.1 w=AB)).card)
def Lx (d K:Nat) (U':List Nat) (L:List Eq):Bool :=
 L.all (kQ d K U') &&
  (AG (2^d)).all (fun j=>L.any (fun b=>G1 j&&&b.1==b.2.1))
lemma Lc {d K:Nat} {U':List Nat} {L:List Eq}
  (ok:Lx d K U' L=AB)
  (proofs:∀ b ∈ L,g6 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AG (2^d),Ah d j K U':=by
 simp only [Lx,BJ,List.all_eq_true,List.any_eq_true,beq_iff_eq] at ok
 intro j hj
 obtain ⟨b,hb,eq⟩:=ok.2 j hj
 apply jO (m:=b.1) (k:=b.2.2)
 . unfold Ep
   rw [eq]
   exact ok.1 b hb
 . have masked:b.2.1&&&b.1=G1 j&&&b.1:=by rw [← eq,Nat.and_assoc,Nat.and_self]
   simpa only [g6,masked] using proofs b hb
lemma kE (a d K:Nat) (U':List Nat) (f:Nat->Nat)
  (sub:e9&&&D4 d=e9)
  (ok:(B a).all (fun w=>f (w&&&e9)&&&e9==w&&&e9)=AB)
  (eq:(l8 e9 (B a)).image f=U'.toFinset)
  (all:∀ j ∈ AG (2^d),Ah d j K U'):a7 e9 (B a) K (B a):=by
 intro zs S hl hs req tr
 have es:S=l8 e9 (B a):=by
  apply Finset.Subset.antisymm hs
  intro x hx
  simp only [l8,BX,BW,List.mem_map] at hx
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
  exact req w hw
 have agree:∀ x ∈ S,f x&&&e9=x:=by
  intro x hx
  have vv:=hs hx
  simp only [l8,BX,BW,List.mem_map] at vv
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv
  exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 have h:=q2 tr
 rw [Do.2.2] at h
 obtain ⟨y,vs,hy,hv,tr'⟩:=kP sub zs 1 S f h agree
 obtain ⟨j,hj,out⟩:=lG d y hy
 rw [es,eq] at tr'
 exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
def Fb:Nat->Nat->List (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Fb n (p/4096)
def Fn (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=m9 (Fb 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (O6 M A).all (fun w=>(O6 M' A').contains (f w))
lemma q8b (code:Nat) {M M' T T' k:Nat} {A A':List Nat}
  (ok:Fn code M M' T T' A A'=AB)
  (h:g6 T' M' A' k):g6 T M A k:=by
 unfold Fn at ok
 dsimp only at ok
 simp only [BJ,beq_iff_eq,List.all_eq_true,BF] at ok
 obtain ⟨⟨hm,ht⟩,coverage⟩:=ok
 intro b
 have on:=Dc (Fb 64 code) M (T&&&M) k 1 (l8 M A) b
 rw [hm,ht] at on
 apply h
 apply J4 on
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Y3.mp (coverage x (Y3.mpr hx))
lemma e7 (code:Nat) {M M' T T' k:Nat} {A A':List Nat}
 (p:g6 T' M' A' k) (ok:Fn code M M' T T' A A'=AB:=by decide +kernel):g6 T M A k:=q8b code ok p
lemma k5 {M T k:Nat} {A:List Nat} (pairs:Nat)
 (h:K5 T M T (M^^^T) pairs 0 0 k [] (m6 M T [] A) A=AB:=by decide +kernel)
 (hd:(o4 pairs 0 0 k [] M (m6 M T [] A)).all
 (fun s=>!g1 M T (M^^^T) pairs 0 k AB s.ls s.pz s.ws)=AB:=by decide +kernel):g6 T M A k :=
 Mk h a9 hd
lemma p7 {M T k:Nat} {A:List Nat} {ds:List (Nat×Nat)} (pairs gd bi:Nat)
 (hs:∀ p ∈ ds,g6 T p.1 A (p.2-1))
 (h:K5 T M T (M^^^T) pairs gd bi k ds (m6 M T ds A) A=AB:=by decide +kernel)
 (hd:(o4 pairs gd bi k [] M (m6 M T ds A)).all
 (fun s=>!g1 M T (M^^^T) pairs gd k AB s.ls s.pz s.ws)=AB:=by decide +kernel):g6 T M A k :=
 Mk h hs hd
lemma Ml (a d K:Nat) (U':List Nat) (f:Nat->Nat)
 (all:∀ j ∈ AG (2^d),Ah d j K U')
 (sub:e9&&&D4 d=e9:=by decide +kernel)
 (ok:(B a).all (fun w=>f (w&&&e9)&&&e9==w&&&e9)=AB:=by decide +kernel)
 (eq:(l8 e9 (B a)).image f=U'.toFinset:=by decide +kernel):a7 e9 (B a) K (B a) :=
 kE a d K U' f sub ok eq all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:g6 84 511 [7,56,73,146] 7:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M1:g6 86 511 [7,56,73,146] 6:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R0:g6 29 511 [7,56,73,146] 4:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R1:g6 28 511 [7,56,73,146] 4:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B7:g6 12 511 [7,56,73,146] 4:=k5 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8a:g6 4716 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,8),(wg,8),(zg,7),af5,(vr,5),(ub,5)]) gf ff 40359049378 (F (e7 gw q4) (F (e7 iy q4) (F (e7 je M1) (F (e7 oe R0) (F (e7 rn R1) (F (e7 rm B7) a9))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:g6 37 511 [7,56,73,146] 4:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H9:g6 285 511 [7,56,73,146] 6:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sC:g6 302 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma As:g6 270 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K8:g6 271 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:g6 303 511 [7,56,73,146] 4:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V2:g6 350 511 [7,56,73,146] 7:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:g6 267 511 [7,56,73,146] 7:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V3:g6 301 511 [7,56,73,146] 4:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sD:g6 854 4095 [15,240,273,546,1092] 8:=k5 gj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:g6 857 ox [15,240,3840,4369,8738,re] 8:=k5 gf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V4:g6 229 511 [7,56,73,146] 7:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma At:g6 102 511 [7,56,73,146] 6:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:g6 46 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sE:g6 5804 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(wg,8),(ub,8),(s9,7),(zf,6)]) fl 8521760 9582754 (F (e7 iy q4) (F (e7 gq q4) (F (e7 0x1011421c31041453073483c9 At) (F (e7 kt Nk) a9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sF:g6 334 511 [7,56,73,146] 6:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sG:g6 2366 4095 [15,240,273,546,1092] 9:=p7 (ds:=[(3003,8),(3549,7),(3822,6)]) gb 133152 145569 (F (e7 0xc31041451c62072482c9 V2) (F (e7 zx sF) (F (e7 yh K8) a9)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V5:g6 342 511 [7,56,73,146] 6:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P1:g6 358 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:g6 2908 4095 [15,240,273,546,1092] 9:=p7 (ds:=[(3549,8),(3822,7),(3003,6)]) gb 133152 145569 (F (e7 zx V2) (F (e7 yh V5) (F (e7 0x1022031041452462472c9 P1) a9)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sH:g6 4712 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,8),(zg,8),(wg,8),af5,(xf,5),(vr,5),(ub,5)]) tg 2233928386592 2582979684514 (F (e7 gw q4) (F (e7 je q4) (F (e7 iy q4) (F (e7 kt R1) (F (e7 gy B7) (F (e7 rn R1) (F (e7 rm B7) a9)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sI:g6 13453 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,8),(ub,8),(ab5,8),(xf,7)]) fl 8521760 9316514 (F (e7 gw V4) (F (e7 gq q4) (F (e7 it q4) (F (e7 gy M1) a9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sJ:g6 118 511 [7,56,73,146] 4:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sK:g6 5806 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(ub,8),(zg,7),(wg,7),(56589,7),(vr,7),(s9,5)]) fq ff 40324970722 (F (e7 gq q4) (F (e7 je At) (F (e7 iy M1) (F (e7 kh M1) (F (e7 iu M1) (F (e7 gw sJ) a9))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sL:g6 13449 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,8),(xf,8),(ub,8),(ab5,8)]) gf 8521760 9054370 (F (e7 gw V4) (F (e7 gy q4) (F (e7 gq q4) (F (e7 it q4) a9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ga:g6 374 511 [7,56,73,146] 5:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Au:g6 326 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gb:g6 340 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:g6 37582 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(wg,7),(s9,6),(zg,6),(56589,6),(xf,6),(vr,6),(ub,6),(ab5,6),af5]) fq wl 10575416982128931 (F (e7 iy V5) (F (e7 gw P1) (F (e7 je Ga) (F (e7 kh Au) (F (e7 gy K8) (F (e7 iu Gb) (F (e7 gq Au) (F (e7 it As) (F (e7 oe Fx) a9)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sM:g6 39630 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,6),(zg,6),(wg,6),(56589,6),(vr,6),(ub,6),(ab5,6),af5,(xf,5)]) fl wl 10579815028640036 (F (e7 gw P1) (F (e7 je Ga) (F (e7 iy Ga) (F (e7 kh P1) (F (e7 0x2012422c31041451c63073483c9 P1) (F (e7 gq P1) (F (e7 it sC) (F (e7 oe Fx) (F (e7 gy Fx) a9)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sN:g6 14492 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(s9,8),(vr,8),(56589,7),(xf,7)]) fl 8521760 9320610 (F (e7 0x1011023031443461c73483c9 V4) (F (e7 iu V4) (F (e7 kh At) (F (e7 gy At) a9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:g6 4714 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(zg,8),(s9,7),(wg,7),af5,(vr,5),(ub,5)]) gf ff 40359049442 (F (e7 je q4) (F (e7 gw M1) (F (e7 iy M1) (F (e7 kt R0) (F (e7 rn R1) (F (e7 rm B7) a9))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:g6 13 511 [7,56,73,146] 3:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:g6 922 ox [15,240,3840,4369,8738,re] 9:=p7 (ds:=[(s9,6),(zg,5),af5,(wg,5),(56589,5),(vr,5),(ab5,5),(xf,4),(ub,4)]) gf wl 10579815028640035 (F (e7 gw Nk) (F (e7 0x1011821c31041c51c63073883c9 eM) (F (e7 kt eM) (F (e7 0x410c32442052c63473083c9 R0) (F (e7 kh B7) (F (e7 iu R0) (F (e7 it B7) (F (e7 gy Nn) (F (e7 gq Nn) a9)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:g6 1946 ox [15,240,3840,4369,8738,re] 9:=k5 fl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:g6 856 ox [15,240,3840,4369,8738,re] 8:=k5 tg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sO:g6 597646 33554431 [31,992,31744,1015808,1082401,2164802,4329604,8659208] 12:=p7 (ds:=[(32472000,10),(24895200,10),(32441310,10),(24871671,10),(31388701,9),(29223963,9),(30439357,9),(28340091,9),(29361052,5),(22708245,5),(27033625,5),(30277660,5),(27290432,5),(20564992,5),(22729728,5),(19923571,5),(26240800,5)]) 0x3fffffffffffffffffffffffffffffffffffff wi 3138944343422282309644218673314 (F (e7 0x1811c22032444054464874c82c930a34b38c54d58e5cf610 No) (F (e7 0x1811c21432444054463c74c82c930a38c54d58e50f610 Np) (F (e7 0x1811c22032444054464874c84c94ca4cb40c54d58e5cf610 Np) (F (e7 0x1811c21432444054463c74c84c944a3cb40c54d58e50f610 No) (F (e7 0x4413c24834c44854464c748830928a34b38c58d50e5cf610 Nq) (F (e7 0x4013c24834c43c54064c73c82c928a34b38c54d50e5cf610 Nj) (F (e7 0x1c11422032442051c624720830928a34b38c58d50e5cf610 Nj) (F (e7 0x1811422032441451862472482c928a34b38c54d50e5cf610 Nq) (F (e7 0x1c12022432442452465875c8609 R0) (F (e7 0x4413c24c34c4445446587508609 B7) (F (e7 0x4813c24c34854865c7508609 B7) (F (e7 0x4414824c34c44c54c65875c8609 R1) (F (e7 0x1812022432c43453865475c8609 B7) (F (e7 0x4013c24c32c4285386547508609 R0) (F (e7 0x3c14424c3284305386507588609 R1) (F (e7 0x181142243144185186547508609 B7) (F (e7 0x1412022432843453865075c8609 B7) a9)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sP:g6 283 511 [7,56,73,146] 5:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sQ:g6 33657 ox [15,240,3840,4369,8738,re] 10:=p7 (ds:=[(ub,8),(ab5,8),(s9,7),(wg,7),(vr,6)]) fq 545392672 613300386 (F (e7 gq Fy) (F (e7 it Fy) (F (e7 gw H9) (F (e7 iy H9) (F (e7 iu sP) a9)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sR:g6 319 511 [7,56,73,146] 3:=k5 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sS:g6 33757 ox [15,240,3840,4369,8738,re] 9:=p7 (ds:=[(wg,7),(vr,7),(56589,6),(xf,6),(ub,6),(s9,5),af5,(zg,4)]) fl 142971416741920 165240873302178 (F (e7 iy H9) (F (e7 iu H9) (F (e7 kh K8) (F (e7 gy As) (F (e7 gq K8) (F (e7 gw V3) (F (e7 oe V3) (F (e7 je sR) a9))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma V6:g6 375 511 [7,56,73,146] 5:=k5 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sT:g6 343 511 [7,56,73,146] 4:=k5 jz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sU:g6 37615 ox [15,240,3840,4369,8738,re] 9:=p7 (ds:=[(vr,7),(s9,6),(zg,6),(xf,6),(ub,6),(ab5,6),(wg,5)]) gf 2233928386592 2512078649570 (F (e7 iu V5) (F (e7 gw V6) (F (e7 je V6) (F (e7 gy K8) (F (e7 gq Au) (F (e7 it K8) (F (e7 iy sT) a9)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sV:g6 38571 ox [15,240,3840,4369,8738,re] 9:=p7 (ds:=[(xf,7),(vr,7),(ab5,7),(s9,6),(ub,6),af5]) fl ff 39251224738 (F (e7 gy H9) (F (e7 iu V5) (F (e7 it H9) (F (e7 gw V6) (F (e7 gq Gb) (F (e7 kt V3) a9))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sW:g6 37581 ox [15,240,3840,4369,8738,re] 8:=k5 fq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sX:g6 341 511 [7,56,73,146] 3:=k5 ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sY:g6 949270 1048575 [15,240,3840,61440,69905,139810,279620] 11:=p7 (ds:=[(1044735,10),(1048335,10),(1048560,10),(987135,9),(766128,7),(905424,7),(768768,7),(721083,6),(852189,6),(723723,6),(921102,6),(723888,6),(905229,6),(978432,6),(917742,5),(975072,5),(855504,4)]) fo wi 3137686446512323943768686991457 (F (e7 0x34114214344438518648830938a34b40c3cd48e44f4d0 sS) (F (e7 0x28138248424534638744830a40c40d3ce48f4d0 sU) (F (e7 0x28138218348424534634744830a30b40c40d3ce44f4d0 sV) (F (e7 0x28118248424544840c40d44e48f4d0 sW) (F (e7 0x3411424433044063c74c9 H9) (F (e7 0x3811824833044063c74c9 H9) (F (e7 0x2413424432043054062c73c84c9 V5) (F (e7 0x1414431041454061c74084c9 As) (F (e7 0x1810824831041854061c74c9 As) (F (e7 0x2414432042454062c72084c9 Au) (F (e7 0x2810824832444854462c72484c9 V6) (F (e7 0x2411424432044062c74c9 Gb) (F (e7 0x3810824833043854063c73084c9 K8) (F (e7 0x2813824832443454462c73c84c9 V6) (F (e7 0x411424434441854864474c9 V3) (F (e7 0x3411424433841854863c74c9 V3) (F (e7 0x2811824832044062c74c9 sX) a9)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sZ:g6 2476 4095 [15,240,273,546,1092] 8:=k5 gj
abbrev mW:List Nat:=[63,4032,fm,fh,fd,fi,139620524162,279241048324,558482096648,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:a7 e9 (B 3007) 14 (B 3007):=Ml 3007 5 14 mW (fun w:Nat=>if w=fe then 139620524162 else if w=fc then 279241048324 else if w=fb then 558482096648 else if w=ff then 1134416758816 else w) (Lc (L:=[(481155613120,206243889280,9),(907315302400,344674308096,9),(907529945101,619632918540,9),(sx,137440530468,10),(1580558350784,1099513204864,10),(sx,1236952158244,10),(1623078207527,413474488356,10),(2041195003949,1375466422316,10),(1047149937600,825791348864,10),(1483458215973,1169388732452,9),(sx,481037914148,10),(sx,1443110588452,10),(sx,1580549541924,10),(1623078209984,1512986116224,10),(1046902211520,275955318912,10),(1046902211520,550833225856,10),(2131104821295,87593004,12),(1030796144655,68723183628,10),(1030796145615,893356904588,11)]) (by decide +kernel) (F (e7 0x6414c21c394468550620798860948a60b90c sG) (F (e7 0x3818025039843c58465479c830978a48b90c Fz) (F (e7 0x6c18420c39c46858069c798860978a6cb90c Fz) (F (e7 0x3414c39443854c65079884494ca5cba0c48f910 q8a) (F (e7 0x4413423833045c54c65074882c948a2cb50ca0d94e98f910 sH) (F (e7 0x3414c39444455c7a083894ca50b98c48f910 sE) (F (e7 0x6818029846457c68079487498ca7cba0c60d78e68f910 sI) (F (e7 0x8010825039848c55c7a0884998a54b9cc78d80e48f910 sK) (F (e7 0x6816c26436048058467c778878b7cc98d9ce94f910 sL) (F (e7 0x7418c2143a0468580680798860978a74b90c Fz) (F (e7 sw Nl) (F (e7 0x3815029844455c65c7a083494ca50b94c48e910 Nl) (F (e7 sw sM) (F (e7 0x6417c21c39446858062079887498ca2cba0c60d78e74f910 sN) (F (e7 0x8015022039847c54c61c794884954a54b9cc78d48e94f910 Nm) (F (e7 0x8415422439c47c54c61c794880950a80b98c78d48e94f910 Nm) (F (e7 0x410820c31441453463873c844930a4cb50c54d5ce48f6506916d27536149559969d7a18919 sO) (F (e7 0x3c13823433045455064c748830934a38b3cc9cd98e94f910 sQ) (F (e7 0x410820c31c520624724834938a3cb30c4cd50e54f4909519929d3914 sY) a9))))))))))))))))))))
abbrev mX:List Nat:=[137438953535,274877910976,549756071936,1099528142848,2266668990464,fk,fe,fc,fb,17452565520,ff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mZ:a7 e9 dx 14 dx:=Ml 4079 6 14 mX (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=fm then 549756071936 else if w=fh then 1099528142848 else if w=fi then 2266668990464 else w) (Lc (L:=[(481086668995,137455730816,7),(481371882772,412652404740,7),(481187332681,274894684168,7),(756065275913,206175244296,7),(756115619852,618542432268,7),(756585496616,68719509544,7),(1306232356897,1099528405024,7),(1718191439872,618545577984,7),(1306266435619,1305687359520,8),(893453885824,549822922880,7),(756132401165,uf,8)]) (by decide +kernel) (F (e7 0x9431841c5986607648909 q4) (F (e7 0x81102943204285986687708909 V4) (F (e7 0x1811826032442456c6987948909 q4) (F (e7 0xc29433043c59c66076c8909 V2) (F (e7 0x3810826833c43c56c69c7948909 V2) (F (e7 0xc11429433c44459c66c7748909 Fy) (F (e7 0x4814826035c4145746a07948909 q4) (F (e7 0x3813c29c3504545a066876c8909 V2) (F (e7 0x1439444854c65c7a0860964a74b90c sZ) (F (e7 0x3812026833441c56469c7988909 q4) (F (e7 0x820c39443053863c79c860968a6cb90c sD) a9))))))))))))
lemma h8:a8.all (fun x=>(Nat.land x e9==x)&&(x != 0)&&(x != e9))=AB:=by decide +kernel
lemma i1:a8.Nodup:=by decide +kernel
abbrev gE:List (ℕ×ℕ):=[]
abbrev gF:List (ℕ×ℕ):=[]
abbrev gG:List (ℕ×ℕ):=[]
abbrev gH:=[(jc,6),(sn,4),(11811205131,5)]
abbrev eN:=[(170601,5),(10750569,4),(10918464,4)]
abbrev eO:=[(my,7)]
abbrev eP:List (ℕ×ℕ):=[]
abbrev eQ:=[(jh,4)]
abbrev eR:=[(11717376,4)]
abbrev eS:List (ℕ×ℕ):=[]
abbrev eT:=[ag4,(s5,4),(wo,4)]
abbrev eU:=[(oz,6),af8,(11717420,5),(jl,7),ag5,(nz,7),(sh,5)]
abbrev eV:=[(rc,7),(pw,7),(xo,4),(49404373888,7),(km,9)]
abbrev eW:List (ℕ×ℕ):=[]
abbrev eX:List (ℕ×ℕ):=[]
abbrev eY:=[(rp,5),(lc,5),(oh,5)]
abbrev eZ:=[(ov,7)]
abbrev fB:=[(me,8)]
abbrev fC:List (ℕ×ℕ):=[]
abbrev fD:=[(ix,5),(jh,4)]
abbrev fE:=[(100688256,5),(s7,5),(24966,5),(yb,5),(tf,7),(mb,7)]
abbrev fF:=[(ui,9)]
abbrev fG:=[af7,(910,4),(me,7),(mw,5),ae6,(sd,5)]
abbrev fH:=[(np,6),af7,(ke,6),(me,7),af4,(ix,5)]
abbrev fI:=[(np,6),(nv,7),af7,(ke,6),(me,7)]
abbrev fJ:List (ℕ×ℕ):=[]
abbrev fK:=dc
abbrev fL:=[(um,9)]
abbrev Nt:=[(yc,8)]
abbrev Nu:=dc
abbrev Nv:=[(pk,5),ae6,ae7]
abbrev Nw:=db
abbrev Nx:=db
abbrev Ny:List (ℕ×ℕ):=[]
abbrev Nz:=[ae7,af4,af1,(rt,5),ae6,(pf,5),(jc,7),(mz,7),(rh,6)]
abbrev Oa:=[(ko,9)]
abbrev Ob:=[(16357847055,10)]
abbrev Oc:=dc
abbrev Od:=[(jc,6),(pf,5),af4]
abbrev Oe:=[(gi,9),(5368709445,5),af4,(vx,5),(pf,5),(ke,6),(gh,8),(rf,9),(nl,6)]
abbrev Of:=[(24966,5),(lu,5),(83220,5)]
abbrev Og:=[(um,9),(ur,5),(oq,6),(nq,6),(xr,9),(42530404839,10),(46892497643,10),(ja,11),(38168168675,7),(37581109475,7),(py,4),(rd,4)]
abbrev Oh:=[(ur,5)]
abbrev Oi:=[(uq,8)]
abbrev Oj:=[(uj,7),(uo,7),(kn,7)]
abbrev Ok:=[(mv,7),(ur,5),(py,4)]
abbrev Ol:=[(uq,8)]
abbrev Om:=[(uj,7),(ul,7),(nn,7),(uo,7),(mj,7)]
abbrev On:List (ℕ×ℕ):=[]
abbrev Oo:=[(ul,7),(nn,7),(kn,7),(xu,7)]
abbrev Op:=[(rd,4)]
abbrev Oq:=[(os,7),(ul,7),(mv,7),(nq,6),(xo,4)]
abbrev Os:=[(uj,7),(mv,7),(oq,6),(os,7)]
abbrev Ot:=[(rc,7),(nn,7),(pw,7),(uo,7),(nm,10),(xi,12),(50175937454,10),(kn,7),(xv,9),(xh,10),(mu,9),(rb,10),(xg,10),(xj,10),(pv,10),(pu,10)]
abbrev Ou:=[(oj,8)]
abbrev Ov:=[ae6]
abbrev Ow:=[(si,6),(ri,9),(596377635,8),(vf,8),(579338274,5),(rk,6)]
abbrev Ox:=[(gu,11)]
abbrev Oy:=[(jr,11)]
abbrev Oz:=[(ie,11)]
abbrev Pa:List (ℕ×ℕ):=[]
abbrev Pb:=[ae8,(37449,4),(uh,5),ag7,(yb,5),(ug,5)]
abbrev Pc:List (ℕ×ℕ):=[]
abbrev Pd:List (ℕ×ℕ):=[]
abbrev Pe:=[(rr,6)]
abbrev Pf:=[ah0,(wy,6),(vo,9),(lz,9),(vi,5),(ac1,6),(kp,9),(ww,8),(kr,5),ae8]
abbrev Pg:=[(ib,11)]
abbrev Ph:=[(aa3,12)]
abbrev Pi:=[af3]
abbrev Pj:=[(wd,5)]
abbrev Pk:=[(oj,8),(jl,7),(yq,8),af3,(wc,8),(tj,6)]
abbrev Pl:=[(s2,11)]
abbrev Pm:=[(mq,8)]
abbrev Pn:=[ag8]
abbrev Po:=[(mq,8)]
abbrev Pp:=[af3,af9,(ki,6),ae8,af2,(pk,5),ae9,af0,(tc,5),(vm,5),ag7]
abbrev Pq:=da
abbrev Pr:=[ag9,(vm,5),af3,(uh,5)]
abbrev Ps:=[af6]
abbrev Pt:=[af6]
abbrev Pu:=[(zh,5),(ix,5),(11814043648,5),(jh,5)]
abbrev Pv:=[(iw,8)]
abbrev Pw:=[ag9,af3]
abbrev Px:=[ag8]
abbrev Py:=[(kg,6),(lk,6),(ke,6),(kn,6)]
abbrev Pz:List (ℕ×ℕ):=[]
abbrev Qa:=[(mq,6)]
abbrev Qb:=[ae9,(ta,5),(pk,5),(ry,5),(od,5),(rv,8),af9,(tb,7)]
abbrev Qc:=[af0,(od,5),ag7,(rx,7),ag8,(kp,8)]
abbrev Qd:=[(24966,5),af7,ag4,(167772810,5)]
abbrev Qe:=[(ad1,5),af2,(221511680,5),(ry,5),(kr,5),ae8,(pl,7),(ki,7)]
abbrev Qf:=[af3,(ru,7),(jw,8),(kp,9)]
abbrev Qg:=[(ac5,8),(la,6),(ki,6),(wx,5),(ru,6),(pl,6),(mq,6),(rv,8),(ac4,5),(3461952,5),(td,6),(tb,7)]
abbrev Qh:=cz
abbrev Qi:=[(uh,5),ae8,ag3,(wd,5),(nn,7)]
abbrev Qj:=[(46171074603,8)]
abbrev Qk:=[ah1,(mv,7)]
abbrev Ql:=[(nn,8)]
abbrev Qm:=[(gg,6),(lk,6),(mv,6),(xq,5),(nq,6)]
abbrev Qn:=[(ri,9)]
abbrev Qo:=[(wz,9)]
abbrev Qp:=[(ui,9)]
abbrev Qq:=[(ie,10),(tk,10)]
abbrev Qr:=[(oj,8)]
abbrev Qs:=[(11184810,9)]
abbrev Qt:=[(km,10)]
abbrev Qu:=[(zm,7),(ie,9),(kb,9),(km,9),(si,6),af8,ag5,(9175075,5),(2275,5),(zj,5)]
abbrev Qv:=da
abbrev Qw:=db
abbrev Qx:=cx
abbrev Qy:=[af3,af2,ae8,(vm,5),(oy,5)]
abbrev Qz:=[(vo,9)]
abbrev Ra:=cx
abbrev Rb:=[(ry,5),(mw,5),ae6,ae7,ag6,ae9,(xc,6)]
abbrev Rc:=db
abbrev Rd:List (ℕ×ℕ):=[]
abbrev Re:=[(nh,6)]
abbrev Rf:=cx
abbrev Rg:List (ℕ×ℕ):=[]
abbrev Rh:=[(ki,6),af2,ae9,ae7,ae8,ag9,(mo,7)]
abbrev Ri:=[(lw,9)]
abbrev Rj:=[(lw,9)]
abbrev Rk:=[(ko,9)]
abbrev Rl:=[(nh,5)]
abbrev Rm:=[ag0,(nh,5),(lx,6),(lw,7),(ko,8),(si,6),(mm,6),(wp,6)]
abbrev Rn:=[(ww,8)]
abbrev Ro:=[(pa,7),(s5,4),ag4,(oh,5),ag5,(wo,4)]
abbrev Rp:=[(la,6),(zm,7)]
abbrev Rq:=[(ta,5),(58240,5)]
abbrev Rr:=[(ml,7),(nz,7),(mj,7)]
abbrev Rs:=[af0,ae9,(ml,7)]
abbrev Rt:=[ag2,(oo,6),(715827882,8),(aa2,9),(ia,9),(ml,7)]
abbrev Ru:=[(sh,6)]
abbrev Rv:=[(nh,6),(s4,6),(sh,6),(mj,8),(nz,8),(vb,8)]
abbrev Rw:=[(ia,10)]
abbrev Rx:=[ag2,(jl,7),(km,9),af8,(ia,9),(ml,7)]
abbrev Ry:=[ag8,(ss,5),(pb,5),(ke,7),(nl,7),(ot,7)]
abbrev Rz:=[(771943342,10)]
abbrev Sa:=[(647498150,9)]
abbrev Sb:=[(ab2,10)]
abbrev Sc:=[(sn,4)]
abbrev Sd:=[(nh,5),(mm,6),ag2,(aa2,9),(km,9),ag5,(11717376,4),(nz,7),(oh,5),(vb,7),(749734700,5)]
abbrev Se:=[ag3,ag0,ag5,(9175075,5),(732868608,7),(aa1,10),(kb,9),(ie,9),(jm,11),(si,6),af8,(ib,10),(vf,7),(664537536,7),(zm,7),(ja,11),(oh,5),(mj,7),(800852975,11),(oo,6),(wp,6),ag2,(fz,11),(rs,9),(s2,9),(gu,9),(wm,9),(aa5,9),(jr,9),(647651328,4)]
abbrev Sf:=cv
abbrev Sg:=[(jt,5),(ke,6),(vw,5),(kn,7)]
abbrev Sh:=[(jh,5),(vx,5),(yc,8),(kd,9),(vw,5),(lj,9)]
abbrev Si:=[(li,11)]
abbrev Sj:=[af0]
abbrev Sk:=[ag7]
abbrev Sl:=[af2,ae8,ae6]
abbrev Sm:=[ag6,af2,(jj,8),(mq,8),(lz,8),(tm,9),af1]
abbrev Sn:=dd
abbrev So:=[(jj,8),ae7,(pg,4),ae6,(pk,5),af4,(jc,7),af1]
abbrev Sp:=[(kp,10)]
abbrev Sq:=[(fw,11)]
abbrev Sr:=df
abbrev Ss:=df
abbrev Su:=[(ko,10)]
abbrev Sv:=[(ac2,6),ae9,af0]
abbrev Sw:=dg
abbrev Sx:=dg
abbrev Sy:=dg
abbrev Sz:=[(3728256,6),(ac1,6),(ac2,6)]
abbrev Ta:=[(lc,5),(od,5),(wr,6),(ab4,6),(xc,6),(ab1,8),(pe,8)]
abbrev Tb:=cx
abbrev Tc:=cx
abbrev Td:=[af6]
abbrev Te:=[af6]
abbrev Tf:=[(rt,5),(mo,7),(np,6),(kq,8),(lu,5),ae6,(150995529,5),(tf,6)]
abbrev Tg:=[(tj,6),(2396736,4)]
abbrev Th:=[(vc,8),ae9,ag6,(wr,6),(pa,8),(mj,8)]
abbrev Ti:List (ℕ×ℕ):=[]
abbrev Tj:=[(vc,8),ae9,(oh,5),(ww,8),(238551054,5)]
abbrev Tk:=[ae9,ag6,(ta,5),(rk,6),(vg,8)]
abbrev Tl:=[(vc,8),ag6,(749731884,5),(oh,5),(mm,8)]
abbrev Tm:=[ae9,ag6,(wr,6),(vc,8)]
abbrev Tn:=[(gu,10),(fw,10),(ga,10),(gp,10),(od,5),ae7,(lc,5),ae6,(mw,5),af9,(ab1,8),(rv,8),(9850880,5),(738377728,5),(ri,8),(vk,8),(ib,10),(jr,10),(fy,10),af7,(ab4,6),(xc,6)]
abbrev To:=cv
abbrev Tp:=[(rz,11)]
abbrev Tq:=cv
abbrev Tr:=[(lj,9)]
abbrev Ts:=cz
abbrev Tt:=[(vy,5)]
abbrev Tu:=[(se,5),(nl,6),(vy,5),(mh,7)]
abbrev Tv:=[(oi,9)]
abbrev Tw:=cz
abbrev Tx:=[(fw,10),(ns,10)]
abbrev Ty:=[(oy,5),(pb,5),(29120,5),(lk,7),af3,(mh,7),(kn,7),(ny,8)]
abbrev Tz:=[(jo,9),(nt,10)]
abbrev Ua:=[(jk,6),ah0,(5370040320,4),(pg,4),(tp,4)]
abbrev Ub:=[(im,6),(la,6),(lj,8),(sc,4),(mh,6),(ny,7),(7518056896,7)]
abbrev Uc:=[(nt,9),(uv,6),(im,6),(oi,8),(lk,6),(ke,6),(7635468288,6),(mh,6),(kn,7),(jo,8)]
abbrev Ud:=cz
abbrev Ue:=[(kd,9)]
abbrev Uf:=cw
abbrev Ug:=[af2]
abbrev Uh:=[(se,5),(15267323918,7),ag1,(gh,8),(jo,8),(sf,5)]
abbrev Ui:=cw
abbrev Uj:=[ah1,(sn,4),(nv,7),(lk,6),ag1]
abbrev Uk:=[(gc,10)]
abbrev Ul:=cw
abbrev Um:=[(gh,8),(jh,5),ah1,ag1,(jo,8)]
abbrev Un:=cw
abbrev Uo:=da
abbrev Up:=cw
abbrev Uq:=[(gh,9)]
abbrev Ur:=da
abbrev Us:=[ag9,ae8,ae6]
abbrev Ut:=[ah1,ag1]
abbrev Uu:=[ah0]
abbrev Uv:=[(yw,4)]
abbrev Uw:=[(im,6),(3461133,5),(jh,4),(jc,6),(sf,4)]
abbrev Ux:=[(uu,5),(gg,6),(im,6),(lk,6),(sq,4),(jk,6),ah0,(nv,7),(tm,7),(sp,7)]
abbrev Uy:List (ℕ×ℕ):=[]
abbrev Uz:List (ℕ×ℕ):=[]
abbrev Va:=[(aa0,6),(sy,6),(s8,6),(15974460,7),(mm,8)]
abbrev Vb:=[(s8,6)]
abbrev Vc:=[(aa0,6),(477216768,6),(nh,5),(1022607360,7),(sy,6),(s8,6),(13844532,6),(939753528,6),(15974460,7)]
abbrev Vd:=[(mo,7),(jj,6),(xx,9),ag4,(ac6,5),ah0,(ki,6),(im,6),(jc,6),(mq,6),(pl,6),(117469191,5),(gc,9),(wy,6),(mz,6),(uv,6),(ga,9)]
abbrev Ve:=[af0,(lc,5),(ua,7)]
abbrev Vf:=[(174720,5),af0,(ro,7),ag5,(2622090,5),(2470,5),(910,5),(oz,7),(jl,8),(tn,8)]
abbrev Vg:=[(ro,7),(ua,7),(45108341376,7),(rc,8),(pw,8),(km,10)]
abbrev Vh:=[ah0,(la,6),ae8,ag7,(tn,8),(lc,5),(2622090,5),(ui,9)]
abbrev Vi:=[(ri,9),(wt,5),ae7,(ry,5),(kr,5),(596377600,5),ag0,(jv,7),(ki,7)]
abbrev Vj:=[(637536640,5),(ga,10),(km,10),(fw,10),(ru,6),(la,6),(oz,7),(jl,8),(2275,5),(ma,9),(pm,9),(kq,9),(255591375,10),(tk,10),(gu,10),(ie,10)]
abbrev Vk:=[(gk,11),(fu,11),(xt,9),(xp,9),(11811205835,9),(7633633735,9),(nm,11),(fs,13)]
abbrev Vl:=[(li,11)]
abbrev Vm:=[(rz,11)]
abbrev Vn:=[(gi,11)]
abbrev Vo:=[(gg,8)]
abbrev Vp:=[(jc,7),(jh,5),(im,7),(kd,9),(jk,8)]
abbrev Vq:=[ag0,(553783329,5),ae7,(151589,5)]
abbrev Vr:=[(jv,8)]
abbrev Vs:=[(oy,5),ag9,ag1,(kd,9),(im,8),(tp,5),(sc,5)]
abbrev Vt:=[(pl,7),(ad1,5),af1,ae8,(uh,5)]
abbrev Vu:=[ae6,af2,af4,(iw,8),(jc,7),(im,7),(kd,9),(yw,5)]
abbrev Vv:=[ag1,ag9,af4,ae6,(jc,8),(pg,5),ah1,(sd,5)]
abbrev Vw:=[af2,(jc,7),(lk,7),ah1,ag1,ag9,(im,7),ae6,(oy,5),ae8,af4,(mw,5),(sd,5),(sc,5),(sq,5),(kl,5),(jt,5)]
abbrev Vx:=[(pb,5),(29120,5),(nt,10),(ou,9),(me,8),(jn,9),(gc,11)]
abbrev Vy:=[(sk,12)]
abbrev Vz:=[(jh,5),(gh,8),(jo,8),ag1,ah1,(gx,11),(fu,11),(gk,11),(vx,5),(vw,5),(vy,5),(jt,5),(se,5),(zh,5),(sf,5),(7518028231,9),(ou,9)]
abbrev Wa:=[(ij,13)]
abbrev Wb:=dd
abbrev Wc:=df
abbrev Wd:=[af6,ag8,(ac7,8),(ln,9)]
abbrev We:=de
abbrev Wf:=[(jj,8),(iw,8),(lz,9),(mq,8)]
abbrev Wg:=dd
abbrev Wh:=[(lz,9)]
abbrev Wi:=[af0,ag7,(pm,8),(lz,8),af1]
abbrev Wj:=[(pm,9)]
abbrev Wk:=[(ac6,5),(yb,5),af0,ae8,ag7,(ug,5),(pm,8)]
abbrev Wl:=[(ug,5),ae7,af2,af0,ae9,af3,(ga,10),(fw,10),af7,af9,(pl,6),(uh,5),(jn,9),(yb,5),(vm,5),(lu,5),(js,10),(gp,10)]
abbrev Wm:=[(io,12)]
abbrev Wn:=[(io,12)]
abbrev Wo:=de
abbrev Wp:=[(ml,7),(la,6),ag8,(ru,6),(ia,9),(kb,9),(kq,9),(wz,9),(ui,9),(gu,10),(ln,7),(vk,9),(wm,9),(620910949,7),(688036457,7)]
abbrev Wq:=cv
abbrev Wr:=[(ie,11)]
abbrev Ws:=[(11184810,9)]
abbrev Wt:=[(11448363,9)]
abbrev Wu:=[(oz,7),(np,6),af8,ag3,(rp,5),ag5,(xb,5)]
abbrev Wv:=[ag3,(wd,5),ae6,(rt,5),ag0,(ko,9),(lu,5),(lx,7),(jv,7),(kq,8),(gp,10),(fy,10),(vh,5),(ie,10),(gu,10)]
abbrev Ww:=cv
abbrev Wx:=cy
abbrev Wy:=[(lj,8),(oi,8),(ni,8),(kp,9),(xm,11),(rz,10),(li,10),(pt,11)]
abbrev Wz:=[(sk,12)]
abbrev Xa:=[(kq,9)]
abbrev Xb:=cy
abbrev Xc:=[(kq,9),(km,10)]
abbrev Xd:=[af8]
abbrev Xe:=[ag2,(aa7,7),(637692326,7),(ia,9),(ac3,6),(od,5),ag6,(tc,5)]
abbrev Xf:=[ag2,(wn,7),(tc,5),ae9,af0,(ia,9),af7,(jl,7)]
abbrev Xg:=cy
abbrev Xh:=cy
abbrev Xi:=[(170601,5)]
abbrev Xj:=[(nz,7),(mj,7)]
abbrev Xk:List (ℕ×ℕ):=[]
abbrev Xl:=[(nh,5),(rk,5),ag4,(aa6,6),(aa8,5)]
abbrev Xm:=[(jl,7),ag4,(tn,7),af7,af8,(ov,6),(oz,6),(aa6,6),(nh,5),(oo,6),(sh,5),(s4,5),(ac3,6),(vg,6),(aa7,7),(ia,8),ag2]
abbrev Xn:=[(wx,5)]
abbrev Xo:=[(gc,9),(xp,9),(oq,6),(xx,9),ah0,(ny,7),(np,6),(rb,9),(pu,9),(pv,9),(gv,9),(kb,9),(xm,11),(oi,8),(fu,11),(jj,6),(lj,8),(ac5,8),(rv,8),(um,9),(xr,9),(xt,9),(rf,9),(gi,9),(uv,6),(jl,7),(ie,9),(si,6),(mh,6),(wp,6),(oo,6),(ln,7),(wy,6),(fw,10),af9,(os,6),(nq,6),(lw,7),af8,(gg,6),(mv,6),(wm,9),(ib,9),(rx,6),(40349206885,7),(me,7),(jr,9),(rs,9),(gu,9),(s2,9),(aa5,9),(fz,11),(ia,8),ag2,ag4,(xq,5),(mm,6),(41449685030,6),(s6,5),(ac4,5),(sh,5),(wx,5),(s4,5),(rk,5),(aa8,5),(s5,4),(10918464,4),(wo,4)]
abbrev Xp:=[(32220241950,11)]
abbrev Xq:=[(22548578325,4),(26843545625,4),(20406075392,4),(22554083328,4),(26850099200,4),(mz,7),(im,7),(lk,7),(jc,7),(31632654336,7),(25087967232,7),(jo,9),(gc,11),(rh,6),(gh,9),(27924103194,8),(23628087318,8),(33814216735,11)]
abbrev Xr:=[(66537902141,13)]
abbrev Xs:=[af1,(ry,5),ae7,(uh,5),(gh,10),(gc,11),(ga,11),(iw,8),(ki,7),(lz,9),(jo,10)]
abbrev Mm:=[af4,(9814671369,5),(151589,5),ag3,ag0,(687865897,5),af1,(rt,5),ae6,(pf,5),(pg,5),ae7,(rd,5),(py,5),(35433615393,5),(35987128353,5),(oq,8),(nq,8),(lx,8),(jv,8),(mz,8),(jc,8)]
abbrev Mn:=[(si,7)]
abbrev Mo:=[(yq,8),(tj,6),(lu,5),(rj,8),af6,(wc,8)]
abbrev Mp:=[ag8,(29120,5),(ac8,5),(pb,5),(ss,5),(mb,7),(my,8),(3221237952,5),(3271557312,5),(nl,7),(ke,7),(td,7)]
abbrev Mq:=[(s7,5),(yb,5),(ln,9),(gp,11),(ac7,8),af6,(rf,11),(gi,11),(ns,11)]
abbrev Mr:=[af1]
abbrev Ms:=[ae7,af9,(s7,5)]
abbrev Mt:=[ae7,(wt,5),(ac8,5),af1,ag0,(jw,8),(jv,7),(jj,8),(ab6,5),(s7,5),(lx,7),(ac9,5),(755159040,6),(vh,5),(ma,8)]
abbrev Mu:=[(mw,5),(lu,5),(yb,5),af9,(jj,8),af1,(pm,8),(jw,8),(jv,7),(lx,7),(pk,5),(zj,5),(145600,5),(137313,5),ag3]
abbrev Mv:=de
abbrev Mw:=[af6,(jv,8),(587204835,8)]
abbrev Mx:=[(rs,11)]
abbrev My:=[(145600,5),ae7,af1,(ac9,5),(lx,7),(jv,7),(jw,8),(wt,5),(ab6,5),ag0,ag3,(ko,9),af9,(td,6),(mw,5),(zj,5),(np,6),(gp,10),(tf,6)]
abbrev Mz:=[(gc,11)]
lemma b9:(((((((((((Z (a5 0x80678784950c48d54f392513) im kg a8 a8)&&(Z (a5 vz) jc im a8 a8))&&((Z (a5 0x4034638844b652694757) s5 va a8 a8)&&(Z (a5 0xc20c57cd84e8117d93da85d) sn s5 a8 a8)))&&((Z (a5 0x400c27c67878483523133d4) 11811205131 tq a8 a8)&&(Z (a5 0x403411c24c31cc38d20e50f15e45f2e05e1) jl nv a8 a8)))&&((Z (a5 0x7cd80e8d1) rc jl a8 a8)&&(Z (a5 0x4813027854c73487cb5cd44e8d15533d4857) nn jl a8 a8)))&&(((((Z (a5 0xc22487cd84e8d1554) pw jl a8 a8)&&(Z (a5 0x4816027854c76487cb5cd74e8d1513694817) uo jl a8 a8))&&((Z (a5 0x5c150254344d8df) xo sn a8 a8)&&(Z (a5 0x1801813022063073882520d33d4) s6 tq a8 a8)))&&((Z (a5 0x1422c844e) 170601 s6 a8 a8)&&(Z (a5 0xc2248554) 10750569 va a8 a8)))&&((Z (a5 0x4403c23052c62485d2554) 10918464 va a8 a8)&&(Z (a5 0x3803033c520620920b68c60f6d1812795857) my mf dm dm))))&&(((((Z (a5 0x5c64482c98cb4cc34e1cf7d15581da8db85d51e3607e1363) 49404373888 xn dn dm)&&(Z (a5 0x2c614c04d0cf5d2) oz kg a8 a8))&&((Z (a5 0x3411c24c3307188489) ug 910 a8 a8)&&(Z (a5 0x60c778c84d553) jh ug a8 a8)))&&((Z (a5 0x403523133d51de19f261) np gg a8 a8)&&(Z (a5 0x7406416832c620914c64d08f) oo np a8 a8)))&&((Z (a5 0xc22483593da45d) ro oo a8 a8)&&(Z (a5 0x5c05425052c624824b4523d4397) 11717376 va a8 a8))))&&(((((Z (a5 0x4813025073885533d4) kf lc dh di)&&(Z (a5 0x14c04e0cf5d24d4) oa kf dn dh))&&((Z (a5 0x3806826833466480493cc6ce68f) ph s6 a8 a8)&&(Z (a5 0xc264d6ce7513da) wo s5 a8 a8)))&&((Z (a5 0x5c14c254350544d44e2d91da25b21d) nz pa dn dl)&&(Z (a5 0x3401c24c34462c85c93cc5ce54f) sh s6 a8 a8)))&&((Z (a5 0x4d44d531e3603a1) oy kl dh dh)&&(Z (a5 0x14c2cd5ce0521d31d4) rp oy di dh))))&&((((((((Z (a5 0x3020d83da) lh ii di dh)&&(Z (a5 0x401421434cc5ce50f) oh lh di di))&&((Z (a5 0x18018130278520630738880b2520d33d4857) me rj dh di)&&(Z (a5 0x2003816821cc64e) 100688256 mw dm dh)))&&((Z (a5 0x18130220d) lu mw di dh)&&(Z (a5 0x1801c204860c64e) s7 lu dm di)))&&((Z (a5 0x2001c23863481cc04e) 24966 lu dm di)&&(Z (a5 0x1801c204834e) yb lu dm di)))&&(((((Z (a5 0xc278c7cd84e) ix mw dh dh)&&(Z (a5 xd) iw gg dh dh))&&((Z (a5 0x1801813021cc18d18e2520d33d4) np iw dm dh)&&(Z (a5 0x8320960c64d68f) tf np dm dm)))&&((Z (a5 0x38034130320620968c64d60f) mb np dm dm)&&(Z (a5 0x407c14c27c678748814c8cd5ce0d885955a) mu ma dh dm)))&&((Z (a5 0x400853523133d53971de19f261223) ui mu dl dh)&&(Z (a5 0x3803413c320608c) ua np a8 a8))))&&(((((Z (a5 0x48018178230354c24d84e51e21f) ny nv a8 a8)&&(Z (a5 vz) me ny a8 a8))&&((Z (a5 0x380341302) mw mw dk dh)&&(Z (a5 0x3813070083d30d4) lh lc dk di)))&&((Z (a5 0x8007c178309e821) sd ix dk dh)&&(Z (a5 0x8407c17832463cc) ke np a8 a8)))&&((Z (a5 0x48054278c84e7983da) jt ii dh dh)&&(Z (a5 0x3cc8527950de021) ju jt du dh))))&&(((((Z (a5 0x8407c1783) ix ix du dh)&&(a8.all (fun a=>a==fb||du.contains a)))&&(([fk,fe,fc,fb].all (fun r=>(fb::[fk,fe,fc]).contains r))&&(a8.all (fun a=>a==fc||dk.contains a))))&&(([fk,fe,fc].all (fun r=>(fc::[fk,fe]).contains r))&&(a8.all (fun a=>a==fe||dl.contains a))))&&(([fk,fe].all (fun r=>(fe::[fk]).contains r))&&(a8.all (fun a=>a==fk||dh.contains a))))))&&(((((((([fk].all (fun r=>(fk::[]).contains r))&&(Z (a5 0x1422c844e8e0) um gi a8 a8))&&((Z (a5 0x8c01427c604878c8ce) ur lu dn di)&&(Z (a5 0x8c678780914c00d08f752613695) oq kg a8 a8)))&&((Z (a5 0x44e0121540d58e0) nq im a8 a8)&&(Z (a5 0x1421432c82c960c64d74e68f8e08e1) xr gi a8 a8)))&&((Z (a5 0x8520b78c7cd811) ze oj ec dv)&&(dp.all (fun a=>a==fc||ec.contains a))))&&((((([fc].all (fun r=>(fc::[]).contains r))&&(Z (a5 0x1813026037853486497cb68f811761) 42530404839 mt dn dp))&&((Z (a5 0x1816023037856483497cb6ce851760) 46892497643 mt dn dp)&&(Z (a5 0xc524b78c7cd851) yc oj eb dv)))&&((Z (a5 0x60f39269561e6e1) pk jt dj dh)&&(Z (a5 vz) lh kf dh dh)))&&((dq.all (fun a=>dj.contains a))&&(dq.all (fun a=>dh.contains a)))))&&(((((Z (a5 0xc260c6ce68f) jj jj ek dq)&&(Z (a5 0x120d5) ju jt dh dh))&&((Z (a5 0xc260c6ce3da) lp ii dh dh)&&(Z (a5 0x60c6ce68f0120d4095) rt kf dh dh)))&&((Z (a5 0x78c80e) pf ii dh dh)&&(Z (a5 0x4816023054c764834b513694397) ki ov dh di)))&&((Z (a5 0x78c80d84e5135547988593da) im ki dh dh)&&(Z (a5 vz) jc im dh dh))))&&(((((Z (a5 0x78c84d80e0120d30946d9) mz ki dh dh)&&(dh.all (fun a=>a==fd||ek.contains a)))&&(([fm,fd].all (fun r=>(fd::[fm]).contains r))&&(dh.all (fun a=>a==fm||dq.contains a))))&&(([fm].all (fun r=>(fm::[]).contains r))&&(Z (a5 rl) ko gh di dh)))&&((Z (a5 0x3026037850463486497cb68f81185d) 16357847055 aa4 dh di)&&(el.all (fun a=>dh.contains a))))))&&((((((((Z (a5 0x1802011c508720b78c80d7d1) ze oj eo dv)&&(Z (a5 0x80078220678c80e) 5368709445 lu dp di))&&((Z (a5 0x78c00e78f8520d4795) ju kf dp dh)&&(Z (a5 0x8407822462480cc84e) vx lu dp di)))&&((Z (a5 0x60c64e68f4d44d5) kr kf dh dh)&&(Z (a5 0x81209369479801979a) pf kr dp dh)))&&((Z (a5 ae1) rf gi a8 a8)&&(Z (a5 zu) nl np a8 a8)))&&(((((dp.all (fun a=>a==fe||eo.contains a))&&([fk,fe,fc,fb].all (fun r=>(fe::[fk,fc,fb]).contains r)))&&((dp.all (fun a=>a==fk||el.contains a))&&([fk,fc,fb].all (fun r=>(fk::[fc,fb]).contains r))))&&(([fc,fb].all (fun r=>(fc::[fb]).contains r))&&(dp.all (fun a=>a==fb||eb.contains a))))&&(([fb].all (fun r=>(fb::[]).contains r))&&(Z (a5 0x18130260334864968f15e2df460761) ja gx dn dp))))&&(((((Z (a5 0x401423464481cc2ce) xb lu di di)&&(Z (a5 0x8520b391) 24966 xb di di))&&((Z (a5 0x10108540738b28d211) 83220 xb di di)&&(Z (a5 0x7402c11428c46462c87ca60c64d74e790) 38168168675 95703 dn di)))&&((Z (a5 0x4402c11428c43462c87ca44e790) 37581109475 95703 dn di)&&(Z (a5 0x10c21437878488c9) py 910 a8 a8)))&&((Z (a5 0x11437878088c9) rd 910 a8 a8)&&(Z (a5 0xc224864d6ce68f751554860) 50175937454 nm dn dn))))&&(((((Z (a5 0x8402415437d21d31d519f1a1) kn gg dp dh)&&(ea.all (fun a=>dn.contains a)))&&((Z (a5 0x4816027855476c884b5cd74e8d1513694817) uj jl a8 a8)&&(ea.all (fun a=>dp.contains a))))&&((Z (a5 0x8c05c114385255315585f8e1) mv gg dp dh)&&(Z (a5 0x48130278550738880b5cd44e8d15533d4857) ul jl a8 a8)))&&((Z (a5 uy) mj pa dn dl)&&(Z (a5 0x4805c150315309531e45f3a1) si gg a8 a8)))))=AB:=by decide +kernel
abbrev q8E:=G (H (I b9))
abbrev q8i:=G (H b9)
abbrev q8k:=H (G b9)
abbrev q8u:=G (I b9)
abbrev q8B:=G (G b9)
abbrev vQ:=O q8E
abbrev vR:=J b9
abbrev vZ:=I b9
abbrev wB:=U q8E
abbrev wC:=H b9
abbrev wN:=U (G q8k)
abbrev wT:=U (I q8k)
abbrev wV:=G b9
abbrev xS:=O (I q8i)
abbrev xT:=O (H q8i)
abbrev xU:=O (G q8u)
abbrev yA:=O (J q8i)
abbrev yB:=O (J q8B)
abbrev yI:=O (H q8B)
abbrev yK:=J vZ
abbrev yX:=O (G q8i)
abbrev qd:=J vR
abbrev qe:=H vR
abbrev qf:=I vR
abbrev qg:=G vR
abbrev qi:=J wC
abbrev qj:=H wC
abbrev qk:=I wC
abbrev qm:=I vZ
abbrev qn:=J wV
abbrev qo:=I wV
abbrev q10:=O (H q8u)
abbrev q1N:=U (I q8u)
abbrev q1P:=H vZ
lemma c4:(((((((((((Z (a5 0x4008334630738944b4cc48d50f5d1) ri wz dw dv)&&(Z (a5 0x4064660774b4cc48d5d1) 596377635 oj dw dv))&&((Z (a5 0x5c04815024c544630738834b752613694657) vf rj dr di)&&(Z (a5 0x5c04c274664814c04e) 579338274 lu dr di)))&&((Z (a5 0x5c04c250344634838914c04e4cf) rk s6 dr di)&&(dw.all (fun a=>dr.contains a))))&&((Z (a5 yl) gu jr ew dw)&&(Z (a5 0x400c21cc18d24e2d11921d33d42d71d819955a2dd) ie jr dv dw)))&&(((((Z (a5 xd) iw gg a8 a8)&&(Z (a5 0xc260c64d6ce554) wy iw a8 a8))&&((Z (a5 0x3403023c34cc48e54f) md lh dj di)&&(Z (a5 0x3404c331e35f4a1) uh ix dj dh)))&&((Z (a5 0x3413c230524818b554497) kg ov dj di)&&(Z (a5 0x3401c218e) yb mw dj dh)))&&((Z (a5 0x18d48e1921d31d4) ug oy dj dh)&&(Z (a5 0x400833463073894cc48d50f652613695) vo rq ep dq))))&&(((((Z (a5 ae3) lz rq ep dq)&&(Z (a5 0x5025434c5351057) vi 11714604 ep dz))&&((Z (a5 0x5025434c535165d) ac1 rr dr di)&&(Z (a5 0x4805025434c535165d) kp ko dr di)))&&((Z (a5 0x5025434c535105765d) ww mm dr di)&&(Z (a5 0x652613694) kr kr dl dh)))&&((Z (a5 0x4cc48e54f3524d4) md kf dl dh)&&(ep.all (fun a=>dr.contains a)))))&&(((((ep.all (fun a=>dl.contains a))&&(Z (a5 ad4) ib ga dz ep))&&((Z (a5 0x4864c75cb) yq oj dv dv)&&(Z (a5 0x2001811c338630734950c48d4cf) la np dj dm)))&&((Z (a5 0x1802011c238d513) la iw dh dh)&&(Z (a5 0x4461475c800d48e093) wc 10385856 dj dh)))&&((Z (a5 0x1424865c844e) wd lu di di)&&(Z (a5 0x4403052c65d2) tj tj dj di))))&&((((((((dv.all (fun a=>dj.contains a))&&(Z (a5 0x400c26466076c874b60c64d24e7516526133d4757) s2 kb eu dv))&&((Z (a5 0x4411423070083d30d4) pn lc dn di)&&(Z (a5 0x75261369415801909a) ly kr dn dh)))&&((Z (a5 0x5c04814c214c5cd48e) 9175075 mw dn dh)&&(Z (a5 0x4813026054c734864b5cd44e7515533d46d7) 732868608 jl a8 a8)))&&((Z (a5 0x6c06826033cc55851a49b) mq jj eh dq)&&(Z (a5 0x3802016823466483cc24d6ce3d82593da) jw ma dl dm)))&&(((((en.all (fun a=>dl.contains a))&&(Z (a5 sv) mq jj dq dq))&&((Z (a5 0x3403813021cc20d18e652693614) mb iw a8 a8)&&(Z (a5 0x20960c64d68f515) rx kg a8 a8)))&&((Z (a5 0x346307388652613694) ki rx a8 a8)&&(Z (a5 0x3803023c350c48e54f) kf lh dj di)))&&((Z (a5 0x3813c26876c8513554) kc lc dj di)&&(Z (a5 0x3413c2248554) na lc dj di))))&&(((((Z (a5 0x3803c220624868c6ce) tc lu dj di)&&(Z (a5 0x38030220650c48e) vm lu dj di))&&((dj.all (fun a=>a==fk||dq.contains a))&&([fk,fe,fb].all (fun r=>(fk::[fe,fb]).contains r))))&&((dj.all (fun a=>a==fe||en.contains a))&&([fe,fb].all (fun r=>(fe::[fb]).contains r))))&&((dj.all (fun a=>a==fb||eh.contains a))&&(Z (a5 uz) fw fw dx dj))))&&(((((ef.all (fun a=>dx.contains a))&&(em.all (fun a=>dr.contains a)))&&((ee.all (fun a=>dj.contains a))&&(Z (a5 0x480502) vm lu dr di)))&&((Z (a5 0x4804813034de49f361) uh ix dr dh)&&(ej.all (fun a=>dh.contains a))))&&((ej.all (fun a=>dr.contains a))&&(Z (a5 0x34038130538608734b08c20d391) uc oj dy dv)))))&&((((((((Z (a5 0x38034130520620b08c391) uc oj dt dv)&&(Z (a5 0x7c04c34a1) zh ix dp dh))&&((Z (a5 0x4d47e0) 11814043648 kl dh dh)&&(Z (a5 0x8520d4020) jh kl dp dh)))&&((el.all (fun a=>dp.contains a))&&(Z (a5 xd) iw gg dq el)))&&(([63,4032,fm,fh].all (fun r=>(fm::[63,4032,fh]).contains r))&&(dh.all (fun a=>a==63||dt.contains a))))&&((((([63,4032,fh].all (fun r=>(63::[4032,fh]).contains r))&&(dh.all (fun a=>a==4032||dy.contains a)))&&(([4032,fh].all (fun r=>(4032::[fh]).contains r))&&(dh.all (fun a=>a==fh||ej.contains a))))&&(([fh].all (fun r=>(fh::[]).contains r))&&(Z (a5 0x18018130220630738838d2520d33d4) ui jn dm dh)))&&((Z (a5 0x3803413c230320624868c64d6ce60f) jw ui dm dm)&&(er.all (fun a=>dm.contains a)))))&&(((((Z (a5 0x3803c268c6ce51855a) kc ii dk dh)&&(Z (a5 0x3816853c76cb651) ta xb dk di))&&((Z (a5 0x3923d33146986d9) pk kr dk dh)&&(Z (a5 0x38030250c48e698) ry ii dk dh)))&&((Z (a5 0x2001c268c64e5184da) od ii dk dh)&&(Z (a5 0x34e4d47e0) lk im a8 a8)))&&((Z (a5 0x1802411c355385f) kn gg a8 a8)&&(Z (a5 0x20960c64d68f51561e65f3a1) rv lj a8 a8))))&&(((((Z (a5 sv) mq jj a8 a8)&&(dk.all (fun a=>a==4032||er.contains a)))&&(([4032,fm,fh,fd].all (fun r=>(4032::[fm,fh,fd]).contains r))&&(dk.all (fun a=>a==fm||ee.contains a))))&&(([fm,fh,fd].all (fun r=>(fm::[fh,fd]).contains r))&&(dk.all (fun a=>a==fh||em.contains a))))&&(([fh,fd].all (fun r=>(fh::[fd]).contains r))&&(dk.all (fun a=>a==fd||ef.contains a))))))&&(((((((([fd].all (fun r=>(fd::[]).contains r))&&(Z (a5 uz) fw fw du dk))&&((Z (a5 0x3403c21cc24e4d855a) na ii dl dh)&&(Z (a5 0x6401c24c368c20e50f) od lh dl di)))&&((Z (a5 0x1cc18d24e1921d33d41d819955a) kg ki dl dh)&&(Z (a5 0x1cc18d20e652613694) rx ki dl dh)))&&((Z (a5 0x48030260350c68f5584de360661) kp gh dl dp)&&(Z (a5 0x1802411c355361e6df661) ru gg dh dh)))&&(((((Z (a5 0xc524b64d6d1) 167772810 xb di di)&&(Z (a5 0x18130260334864968f) jw kq dh di))&&((Z (a5 0x61e6e1) ad1 jt dh dh)&&(Z (a5 0x5536d9) 221511680 kr dh dh)))&&((Z (a5 0x480502) ry ii dh dh)&&(Z (a5 0x5543183593da) md kr dh dh)))&&((Z (a5 0x60c64d6ce5543da) pl ki dh dh)&&(Z (a5 0x24860c64d6ce5543da) ac5 rv a8 a8))))&&(((((Z (a5 0x1802011c238d513) la iw a8 a8)&&(Z (a5 0x3803c230320624868c6ce60f) wx s6 a8 a8))&&((Z (a5 0x1802411c260c6cd64e553554) ru iw a8 a8)&&(Z (a5 0x6466076c94cc48d54f) pl kg a8 a8)))&&((Z (a5 0x48054250324860c6ce68f) ac4 s6 a8 a8)&&(Z (a5 sv) 3461952 s6 a8 a8)))&&((Z (a5 0x6c06416032463cc) td np a8 a8)&&(a8.all (fun a=>a==4032||dm.contains a)))))&&((((([4032,fm,fh,fk,fe,fc,fb].all (fun r=>(4032::[fm,fh,fk,fe,fc,fb]).contains r))&&(a8.all (fun a=>a==fm||dj.contains a)))&&(([fm,fh,fk,fe,fc,fb].all (fun r=>(fm::[fh,fk,fe,fc,fb]).contains r))&&(a8.all (fun a=>a==fh||dr.contains a))))&&(([fh,fk,fe,fc,fb].all (fun r=>(fh::[fk,fe,fc,fb]).contains r))&&([fk,fe,fc,fb].all (fun r=>(fk::[fe,fc,fb]).contains r))))&&(([fe,fc,fb].all (fun r=>(fe::[fc,fb]).contains r))&&(Z (a5 0x401421433463074483894cc48d5ce50f4de49f2e0461) kb gi a8 a8)))))=AB:=by decide +kernel
abbrev q8g:=G (I c4)
abbrev q8j:=H c4
abbrev q8l:=G (G c4)
abbrev q8z:=O (I (G q8j))
abbrev q8A:=U (J (J (G c4)))
abbrev q8D:=J c4
abbrev vK:=I c4
abbrev wA:=G c4
abbrev wK:=I q8j
abbrev wL:=U (J (J q8j))
abbrev wQ:=G q8j
abbrev wY:=H vK
abbrev xO:=G q8g
abbrev xP:=I q8g
abbrev xV:=O (J q8l)
abbrev xW:=I q8D
abbrev yC:=J q8D
abbrev yD:=U (G q8l)
abbrev yE:=O (H q8l)
abbrev yJ:=J vK
abbrev yM:=G q8D
abbrev yN:=H q8j
abbrev yZ:=I wA
abbrev zA:=O (I q8l)
abbrev zD:=H q8D
abbrev zY:=J q8j
abbrev zZ:=H q8g
abbrev qs:=I vK
abbrev qu:=H wA
abbrev q11:=O (J q8g)
abbrev q12:=O (G xW)
abbrev q13:=U (G wK)
abbrev q14:=U (I wK)
abbrev q15:=U (H wK)
abbrev q16:=U (G wQ)
abbrev q17:=U (I wY)
abbrev q18:=O (J wQ)
abbrev q1J:=U xO
abbrev q1K:=U xP
abbrev q1L:=J wA
lemma c7:(((((((((((Z (a5 0x3cc0cf4521550de021) pn jt dj dh)&&(Z (a5 0x4405c114248d44e) wd mw dj dh))&&((Z (a5 0x7823030467c834984e15e8e0461) 46171074603 me di dh)&&(Z (a5 0x7c04c3852) gg gg dp dh)))&&((Z (a5 0x18048130278520650738880b2525533d4857) ny rj dh di)&&(Z (a5 0x5c68c844954c84e7944de7e0361) nn ny dr dh)))&&((Z (a5 0x4805c15431538df) mv gg a8 a8)&&(Z (a5 0x7c04c28c61475c88520d3554) xq tq a8 a8)))&&((((([63,fm,fh,fi].all (fun r=>(fh::[63,fm,fi]).contains r))&&(a8.all (fun a=>a==fi||dp.contains a)))&&(([63,fm,fi].all (fun r=>(fi::[63,fm]).contains r))&&(a8.all (fun a=>a==63||di.contains a))))&&(([63,fm].all (fun r=>(63::[fm]).contains r))&&(Z (a5 yj) ie gv a8 a8)))&&((Z (a5 0x1422c844e) wz ui dm dm)&&(eu.all (fun a=>dm.contains a)))))&&(((((Z (a5 0x4403413c32c614c5d2) 11184810 rq dz dq)&&(Z (a5 0x3414c21c530748818b44d5ce1913d3554257) zm jl a8 a8))&&((Z (a5 0x2c01422c81cc04e) 2275 lu dn di)&&(Z (a5 0x44034130214c44e) zj mw dn dh)))&&((dn.all (fun a=>a==63||dz.contains a))&&([63,4032,fm,fh].all (fun r=>(63::[4032,fm,fh]).contains r))))&&((dn.all (fun a=>a==fm||dv.contains a))&&([4032,fm,fh].all (fun r=>(fm::[4032,fh]).contains r)))))&&(((((dn.all (fun a=>a==4032||eu.contains a))&&(dn.all (fun a=>a==fh||dw.contains a)))&&((Z (a5 0x6c03c264634804968c) mo ln ef dq)&&(Z (a5 0x3464c704864948d00e60f012513094695) vo ad6 ee ej)))&&((Z (a5 0x30260304634864968f) mo ln ed dq)&&(Z (a5 0x380302698) ii ii dk dh)))&&((Z (a5 0x3803c268c6ce3d80da) mr ii dk dh)&&(Z (a5 0x50c48e4cf69865b09e020061) xc rh dk dh))))&&((((((((dk.all (fun a=>a==63||ed.contains a))&&([63,fm,fh,fd].all (fun r=>(63::[fm,fh,fd]).contains r)))&&(([fh,fd].all (fun r=>(fd::[fh]).contains r))&&(Z (a5 vq) ga ga du dk)))&&((eh.all (fun a=>du.contains a))&&(ee.all (fun a=>dk.contains a))))&&((Z (a5 0x50c54f5d1392698) nh s3 dw dv)&&(Z (a5 0x50c48e54f5d1698) lw lw dv dw)))&&(((((Z (a5 0x3510120940d505765d) mo lw en dv)&&(Z (a5 0x30238400e31061a61c) ii wv dj di))&&((Z (a5 0x3404c248e) iw iw dj dh)&&(Z (a5 0x20608c00e0cf0120940d5698) ln tb a8 a8)))&&((Z (a5 0x30260304634864968f) mo ln a8 a8)&&(dj.all (fun a=>a==fc||ee.contains a))))&&((Z (a5 0x4805c154250360c74d6ce68f153459) ib ga dx dj)&&(ew.all (fun a=>dx.contains a)))))&&(((((dz.all (fun a=>di.contains a))&&(Z (a5 0x3806825034467485c93cc6ce54f) nh s6 a8 a8))&&((Z (a5 0x7466076c914c00d0cf4521530d5) lx kg a8 a8)&&(Z (a5 0x5c674844954c6ce614) lw tb a8 a8)))&&((Z (a5 rl) ko gh dn dp)&&(Z (a5 0x4805c154315361e75f6e1) wp gg a8 a8)))&&((dn.all (fun a=>a==fd||ew.contains a))&&(Z (a5 0x4816023054c764834b5cd74e513694757) vf jl a8 a8))))&&(((((Z (a5 0x6414c21c560748818b74d5ce191693497) 664537536 jl a8 a8)&&(Z (a5 0x5d215805909a) oh kr dn dh))&&((Z (a5 zw) 800852975 jm dn dn)&&(Z (a5 0x521530941585d909a) oh kr dl dh)))&&((Z (a5 0x4cc5ce54f0521540d5) oa kf dl dh)&&(dl.all (fun a=>a==fh||ep.contains a))))&&((Z (a5 uy) fy fy dn dl)&&(Z (a5 0x2c61474485c974b14c04d04e4cf6515d20d30d46d7) 715827882 12516288 a8 a8)))))&&((((((((Z (a5 ae0) aa2 km dn dn)&&(Z (a5 0x6c06416833de35f3a1) ta ix du dh))&&((Z (a5 0x2402011c33de39f361) 58240 ix du dh)&&(Z (a5 0x6483496ce2df760461) ml ot dj du)))&&((dv.all (fun a=>dn.contains a))&&(dj.all (fun a=>a==ff||dv.contains a))))&&(([ff].all (fun r=>(ff::[]).contains r))&&(Z (a5 0x24864d6ce68f751554) ia ia dx dj)))&&(((((Z (a5 0x6876c864974b6cd64e68f751) ml ml dm dj)&&(Z (a5 0x6876486c974b38d) ml ml dx dm))&&((ew.all (fun a=>dn.contains a))&&(Z (a5 0x4cc50f5d16526957571d821b2dd) s4 s3 dw dv)))&&((Z (a5 0x4cc54f5d13521d825b2dd) sh s3 dw dv)&&(Z (a5 0x6876486c974b38d513) mj nz dw dw)))&&((Z (a5 0x24864d6ce68f751554) vb nz dw dw)&&(Z (a5 0x3815036854cf6516d7) fy fy dj dl))))&&(((((Z (a5 0x7c08417831de25f1a1) ss ix dl dh)&&(Z (a5 0x7c08017831de21f1a1) pb ix dl dh))&&((Z (a5 0x7c08417833523d33151de25f1a1) ke gg dl dh)&&(Z (a5 0x7c08017836526936151de21f1a1) nl gg dl dh)))&&((Z (a5 0x6876c86496cd64e68f81f860) ot ot dl du)&&(Z (a5 0x4634864908c68f0d815e2df460761) 771943342 ns dm dl)))&&((Z (a5 0x7406416832c620914c64d08f5d2515) 647498150 rq dz dq)&&(Z (a5 0x6404c31c57465c968c50f2116d2) vb mf dn dm))))&&(((((Z (a5 0x5c154250374d6ce68f1532df260221) 749734700 uu a8 a8)&&([63,4032,fm,fh,fd].all (fun r=>(63::[4032,fm,fh,fd]).contains r)))&&((Z (a5 yk) rs kb a8 a8)&&(Z (a5 0x1422c844e61e65f7606e1) s2 gi a8 a8)))&&((Z (a5 tz) gu ie a8 a8)&&(Z (a5 0xc224860c64d6ce751554) wm kb a8 a8)))&&((Z (a5 0x61e65f6e1763) aa5 gv a8 a8)&&(Z (a5 0x8360c64d68f75151561e65f3a1763) jr gv a8 a8)))))&&((((((((Z (a5 0x5c05024c544638834b752694657) 647651328 va a8 a8)&&([63,4032,fm,fh,fd].all (fun r=>(4032::[63,fm,fh,fd]).contains r)))&&((dn.all (fun a=>a==fi||ea.contains a))&&([fi].all (fun r=>(fi::[]).contains r))))&&((Z (a5 0x7c64c704834978c48d00e78f8525530d4795) kd ad6 eb ej)&&(Z (a5 0x84024154278c18d48e) vw mw dp dh)))&&((Z (a5 0x3cc852795) jt jt du dh)&&(eb.all (fun a=>du.contains a))))&&(((((eb.all (fun a=>dp.contains a))&&(Z (a5 0x3c23846ce6900da3dc) mr wv dj di))&&((Z (a5 0x6c06826033cc) jj jj eh dq)&&(Z (a5 0x2403c25431cc34e4cf) na lh du di)))&&((eg.all (fun a=>du.contains a))&&(Z (a5 ae3) lz rq eh eg)))&&((Z (a5 0x3803023c3) lh lh dj di)&&(eh.all (fun a=>dj.contains a)))))&&(((((Z (a5 0x3cc6d26150de021) lp jt du dh)&&(Z (a5 vq) ga ga ef eh))&&((Z (a5 0x38630708c00d812793) pg ug a8 a8)&&(Z (a5 0x48060230354c6ce5184de660361) kp gh eg dq)))&&((Z (a5 uz) fw fw em eg)&&(Z (a5 0x8320960c64d68f51561e65f3a1) vn li ee eb)))&&((Z (a5 0x400833463073894cc48d50f65261369561e65f221) vn li er eb)&&(Z (a5 rl) ko gh ed dq))))&&(((((Z (a5 0x4c250354564e68f6d11da21b25d) ac2 rr dr di)&&(Z (a5 0x6c03c254368c50f) kc lh du di))&&((eg.all (fun a=>dr.contains a))&&(Z (a5 0x4c704864948d00e60f5130946955d915a75b) pe ni ef eg)))&&((Z (a5 ux) pe ni em eg)&&(Z (a5 tz) gu ie dm dm)))&&((Z (a5 0x60748800974d5ce14f69309505b) pe ni ed eg)&&(Z (a5 0x2005031cc04e4cf) lc lh dk di)))))=AB:=by decide +kernel
abbrev q8m:=J c7
abbrev q8q:=G c7
abbrev q8s:=H c7
abbrev q8y:=I c7
abbrev vX:=H q8q
abbrev wH:=H q8m
abbrev wI:=J q8s
abbrev wM:=U (G (J q8y))
abbrev wR:=I q8m
abbrev wZ:=G q8m
abbrev xK:=O (G vX)
abbrev xX:=H q8s
abbrev xY:=J q8q
abbrev yG:=I q8s
abbrev yO:=O (H wH)
abbrev yP:=J q8y
abbrev yQ:=H q8y
abbrev yR:=G q8y
abbrev zE:=J q8m
abbrev zF:=G q8s
abbrev zG:=I q8y
abbrev zH:=I q8q
abbrev zI:=G q8q
abbrev zR:=O (J wH)
abbrev zT:=U (J vX)
abbrev qv:=J wI
abbrev q19:=O (J wZ)
abbrev q1a:=U (G wR)
abbrev q1b:=U (I wR)
abbrev q1f:=O (H xY)
abbrev q1R:=I wI
lemma e8:(((((((((((Z (a5 0x50368504e4cf6515db) wr rr dk di)&&(Z (a5 0x8c00e14f69875b51e4a05e1) ab4 rh dk dh))&&((Z (a5 0x2062c908c04d00e14f69875b) ab1 jw dk dh)&&(Z (a5 0x4c254350534e3511da25b21d) 3728256 rr dr di)))&&((Z (a5 ux) pe ni dk dr)&&([63,4032,fh,fd].all (fun r=>(63::[4032,fh,fd]).contains r))))&&(([4032,fh,fd].all (fun r=>(4032::[fh,fd]).contains r))&&(Z (a5 0x6023030466483496ce) mo ln et dq)))&&(((((Z (a5 0x2001811c538630734b08c20d391) uc oj ex dv)&&(Z (a5 0x6020cc6ce) rt ii di dh))&&((Z (a5 0xc224860c6ce) 150995529 lu di di)&&(Z (a5 0x8320960c64d68f) tf np a8 a8)))&&((di.all (fun a=>a==fk||dt.contains a))&&(di.all (fun a=>a==fe||ex.contains a))))&&((di.all (fun a=>a==fc||ed.contains a))&&(di.all (fun a=>a==fb||et.contains a)))))&&(((((Z (a5 0x18130260334864968f) gp gp dh di)&&(Z (a5 0x3803413023c3206698) gp gp dk dh))&&((Z (a5 0x38044130250c5cd48e) 9850880 mw dk dh)&&(Z (a5 0x3806824467483cc6ce) 738377728 lu dk di)))&&((Z (a5 0x3815033070084894cf45915a5db) ri kq dk di)&&(Z (a5 0x20608c04d00e0cf698) vk jw dk dh)))&&((Z (a5 ad4) ib ga dk dk)&&(Z (a5 yk) jr gu dk dk))))&&(((((Z (a5 0x50368504e4cf6516d7) vc mm dk di)&&(Z (a5 0x480543) 2396736 37449 dq dq))&&((Z (a5 0x6c03c564604934b68c08f391752095397) pa mf ef dq)&&(Z (a5 0x6c05433c57465c944b68c50f3916524d5357) mj mf ef dq)))&&((ef.all (fun a=>dk.contains a))&&(Z (a5 0x5c01424cc04e51815a) oh ii dr dh)))&&((Z (a5 0xc264d6ce68f554) 238551054 vi em eg)&&(em.all (fun a=>dk.contains a)))))&&((((((((Z (a5 0x8c50f3910524d535715835b39d) rk s3 ee dv)&&(Z (a5 0x1477485c944b04d64e4cf051093694695657) vg nz ee dw))&&((Z (a5 0x5c154250374d6ce68f153) 749731884 vi ed eg)&&(ed.all (fun a=>dk.contains a))))&&((ed.all (fun a=>di.contains a))&&(Z (a5 zw) fs fs du dk)))&&((du.all (fun a=>a==fi||eb.contains a))&&([fi,ff].all (fun r=>(fi::[ff]).contains r))))&&(((((Z (a5 0x8320960c64d68f515821) rz li ec eb)&&(dk.all (fun a=>a==fi||ec.contains a)))&&(([fi,fb,ff].all (fun r=>(fi::[fb,ff]).contains r))&&(Z (a5 0x68c60f81279551e821) se jt dk dh)))&&((Z (a5 0x80020150319f4a1) vy ix dp dh)&&(ec.all (fun a=>dp.contains a))))&&((ec.all (fun a=>dk.contains a))&&([fi,fb].all (fun r=>(fi::[fb]).contains r)))))&&(((((Z (a5 sv) jo gh dh dh)&&(Z (a5 0x1807822068081cc7ce) pb lu dh di))&&((Z (a5 0x1802011c238d) 29120 mw dh dh)&&(Z (a5 0x34e4d47e0) lk im dh dh)))&&((Z (a5 0x20080150378748978c7cd4cf) mh np dh dm)&&(Z (a5 0x1802411c355385f) kn gg dh dh)))&&((Z (a5 0x7c04c3812515821) sc jh a8 a8)&&(Z (a5 0x1802011c351351581f821) mh gg a8 a8))))&&(((((Z (a5 0x83515821) jk gg a8 a8)&&(Z (a5 0x38030381279551e821) 5370040320 jh a8 a8))&&((Z (a5 0x3463074cc48d7d2793) tp ug a8 a8)&&(Z (a5 0x1802011c238d51381f) 7518056896 zd a8 a8)))&&((Z (a5 0x60c6ce68f554860) uv im a8 a8)&&(Z (a5 0x78c7cd80e) oi rv a8 a8)))&&((Z (a5 0x7c6787808652613694) 7635468288 rx a8 a8)&&(Z (a5 sv) jo gh dp dp)))))&&(((((((([fi,fk,fe,fc,fb].all (fun r=>(fi::[fk,fe,fc,fb]).contains r))&&(Z (a5 0x6463480497cb68c08f8116d20940d5857) 15267323918 zk dk dj))&&((Z (a5 0x7c04c3812093515821) jk gg dp dh)&&(Z (a5 0x812094095020021) sf kl dp dh)))&&((eo.all (fun a=>dp.contains a))&&(Z (a5 0x4805025434c535105765d) ga ib dl dn)))&&((dl.all (fun a=>a==fi||eo.contains a))&&([fi,fc,fb].all (fun r=>(fi::[fc,fb]).contains r))))&&(((((Z (a5 vq) ga ga dx dj)&&(Z (a5 0xcc84d6ce0127936140d5098819) gh kp di dh))&&((Z (a5 0x800083852095821) sq jh a8 a8)&&(Z (a5 0x8351531e3a1) yw jh a8 a8)))&&((Z (a5 0x83515821) sf jh a8 a8)&&([fm,fi].all (fun r=>(fi::[fm]).contains r))))&&((Z (a5 ad9) xx gc a8 a8)&&(Z (a5 0x6023030466483496ce) ac6 s6 a8 a8))))&&(((((Z (a5 ae4) 117469191 tq a8 a8)&&(Z (a5 0x60c6ce68f0120d4095860) mz im a8 a8))&&((Z (a5 0x1010c27076c874b59955a5dd) aa0 oo a8 a8)&&(Z (a5 0x2003815031cc4cf252) tn tm a8 a8)))&&((Z (a5 0x38150250340758810944d5ce14f153554) 15974460 tn a8 a8)&&(Z (a5 0x502543584) 477216768 s8 a8 a8)))&&((Z (a5 0x5c150254358444d759) 1022607360 ab8 a8 a8)&&(Z (a5 0x10140738844b59951a5dd) 13844532 oo a8 a8))))&&(((((Z (a5 0xc26ce7107513da) 939753528 sy a8 a8)&&([63].all (fun r=>(63::[]).contains r)))&&((Z (a5 0x5025434844c531035101605761c65d) ga oc a8 a8)&&([63,fm,fh,fd,fi,fk,fe,fc,fb].all (fun r=>(fk::[63,fm,fh,fd,fi,fe,fc,fb]).contains r))))&&(([63,fm,fh,fd,fi,fe,fc,fb].all (fun r=>(63::[fm,fh,fd,fi,fe,fc,fb]).contains r))&&([fm,fh,fd,fi,fe,fc,fb].all (fun r=>(fm::[fh,fd,fi,fe,fc,fb]).contains r))))&&(([fh,fd,fi,fe,fc,fb].all (fun r=>(fh::[fd,fi,fe,fc,fb]).contains r))&&(a8.all (fun a=>a==fd||dx.contains a))))))&&(((((((([fd,fi,fe,fc,fb].all (fun r=>(fd::[fi,fe,fc,fb]).contains r))&&([fi,fe,fc,fb].all (fun r=>(fi::[fe,fc,fb]).contains r)))&&((Z (a5 0x78c7cd80e8d1) xt kb a8 a8)&&(Z (a5 0xc224878c7cd84e8d1554) xp kb a8 a8)))&&((Z (a5 0x1817823037c834984e) 11811205835 ui dl dm)&&(Z (a5 0x1817826037c864978c7cd80e68f) 7633633735 ui dl dm)))&&((Z (a5 0x4402c11433462c93cc2cd14f) ro np dl dm)&&(Z (a5 0x3403813c33920933d51de21f261) ua gg dl dh)))&&(((((Z (a5 0x2c64485c98cb1cc34e4cf7d15d24d4857) 45108341376 zk dl dj)&&(Z (a5 0x7c04c21c58c65c8812) rc rj dl di))&&((Z (a5 0x7c04c21c58c65c88520d3554257) pw rj dl di)&&(Z (a5 0x3401c24462c83cc24e) 174720 lu dl di)))&&((Z (a5 0x400c21cc24e4d855a) 2622090 ii dl dh)&&(Z (a5 0x1c508720b093217) 2470 rp dl di)))&&((Z (a5 0x1c508720b0d3257) 910 rp dl di)&&(Z (a5 0x4c21c55c80d3554257) oz ov dl di))))&&(((((Z (a5 0x3404c21c54465c8392) jl rj dl di)&&(Z (a5 0x401cc20e4d851a) lc ii dl dh))&&((Z (a5 0x6411c568720b74d211) 637536640 xb dl di)&&(Z (a5 0x401421cc18d2ce) 2275 mw dl dh)))&&((Z (a5 ae4) ma jn dl dh)&&(Z (a5 0xc224878c7cd84e554) ou jn dh dh)))&&((Z (a5 0x406466076c93523133d561e65f6e1) pm ou dl dh)&&(Z (a5 0x3403813c36466876c93920933d569e21f6e1) kq ou dl dh))))&&(((((Z (a5 ae2) 255591375 tk dl dl)&&(Z (a5 0x8351531e35f3a1463) ri mu dh dh))&&((Z (a5 0x14260c64d74e) wt mw dh dh)&&(Z (a5 0x4805c14c260c74d64e) 596377600 mw dh dh)))&&((Z (a5 0x12153094759) ly kr dh dh)&&(Z (a5 0x44d012153094759) jv ki dh dh)))&&((Z (a5 yl) gu jr dl dh)&&(Z (a5 0xc278c7cd84e8d15547987d93da8dd) gv jr dh dh)))))=AB:=by decide +kernel
abbrev q8r:=H e8
abbrev q8w:=J e8
abbrev vJ:=I e8
abbrev vS:=G e8
abbrev wG:=H q8r
abbrev wO:=H q8w
abbrev xE:=J q8r
abbrev xQ:=G q8w
abbrev xZ:=O (I wG)
abbrev yU:=G vJ
abbrev zB:=J vJ
abbrev zJ:=J q8w
abbrev zK:=I q8w
abbrev zL:=I q8r
abbrev zM:=G q8r
abbrev q1e:=U (I xQ)
abbrev q1g:=H vJ
abbrev q1i:=I vJ
abbrev q1j:=J vS
abbrev q1k:=O (G yU)
abbrev q1l:=H vS
abbrev q1m:=I vS
abbrev q1o:=G vS
abbrev q1S:=I wO
lemma d5:(((((((((((Z (a5 yj) ie gv dl dh)&&(Z (a5 ti) gi kb eo dv))&&((Z (a5 0x78c7cd80e) jk iw el dq)&&(Z (a5 0x83515821) jk gg dh dh)))&&((Z (a5 0x14214360c74e68f) ly lh di di)&&(Z (a5 0x130744b613757) 553783329 rp di di)))&&((Z (a5 0x1307388613694) ii lc di di)&&(Z (a5 0x38d44e012093154) 151589 oy dh dh)))&&(((((dt.all (fun a=>di.contains a))&&(dt.all (fun a=>dh.contains a)))&&((Z (a5 0x4805424c578c84e7d10d40577983da35d) kd ab3 ej dt)&&(Z (a5 0x48054250578c84e8117983da85d) im jv ej dt)))&&((Z (a5 0x3147954de3607e1) tp kl dr dh)&&(Z (a5 0x78c7cd80e) sc oy dh dh)))&&((Z (a5 0x7987d985b) kd lz dq dq)&&(Z (a5 0xd48e093) yw oy dj dh))))&&(((((Z (a5 0x10c27878483133d4) ju lc di di)&&(Z (a5 0xc20c578c84e8117983da85d) jc jv dt dt))&&((Z (a5 0x108530738b793817) pg rp di di)&&(Z (a5 0x83821) sd ix dh dh)))&&((Z (a5 vz) sq kl dh dh)&&([63,fm,fh,fi].all (fun r=>(63::[fm,fh,fi]).contains r))))&&(([fm,fh,fi].all (fun r=>(fm::[fh,fi]).contains r))&&([fh,fi].all (fun r=>(fh::[fi]).contains r)))))&&(((((dh.all (fun a=>a==fi||el.contains a))&&(Z (a5 0x78c48e78f852554795) jt kf dp dh))&&((Z (a5 0x801782507488693614) se lc dp di)&&(Z (a5 0x7c04c31c58120935152178211a3) 7518028231 mu dp dh)))&&((Z (a5 0x7c04c31c58522571a3) ou mu dp dh)&&(Z (a5 0x6406c16056c60c764b0cc24d6d1) ac7 oj dy dv)))&&((Z (a5 0xcc6ce2510126140d519709821d) ln lw dy dw)&&(dy.all (fun a=>dm.contains a)))))&&((((((((Z (a5 0x38020168334664960f) gp gp en dy)&&(Z (a5 0x403463073884d849951a) jn ma dj dm))&&((Z (a5 0x380302206) lu lu dj di)&&(Z (a5 0x3413023c318800e61a) pm kq dj di)))&&(([fk,fe,fb].all (fun r=>(fe::[fk,fb]).contains r))&&([fk,fb].all (fun r=>(fb::[fk]).contains r))))&&((Z (a5 0x3803413023c3206698) gp gp dj di)&&(Z (a5 ae2) io io dx dj)))&&(((((eu.all (fun a=>dn.contains a))&&(ez.all (fun a=>du.contains a)))&&((er.all (fun a=>dk.contains a))&&(fa.all (fun a=>dl.contains a))))&&((Z (a5 0x6876c864974b6cd64e68f751513554) ia ia dm dj)&&(Z (a5 0x3803413c220624868c64d6ce3d80da) kq ma dm dm)))&&((Z (a5 0xc224860c64d6ce68f) vk ui dm dm)&&(Z (a5 0x130738844b18d613694757) 620910949 jl a8 a8))))&&(((((Z (a5 0x18160230324d6ce15e2df760461) 688036457 nv a8 a8)&&(dm.all (fun a=>a==fk||dy.contains a)))&&(([fk,fe,fc,fb,ff].all (fun r=>(fk::[fe,fc,fb,ff]).contains r))&&(dm.all (fun a=>a==fe||fa.contains a))))&&(([fe,fc,fb,ff].all (fun r=>(fe::[fc,fb,ff]).contains r))&&(dm.all (fun a=>a==fc||er.contains a))))&&(([fc,fb,ff].all (fun r=>(fc::[fb,ff]).contains r))&&(dm.all (fun a=>a==fb||ez.contains a)))))&&((((([fb,ff].all (fun r=>(fb::[ff]).contains r))&&(dm.all (fun a=>a==ff||eu.contains a)))&&((dz.all (fun a=>dn.contains a))&&(et.all (fun a=>du.contains a))))&&((ex.all (fun a=>dl.contains a))&&(Z (a5 0x3404413c23051cc2cd24e1911921d30d42d71d82d955a19d) ie jr dt dw)))&&((Z (a5 0x14244e) pn lh di di)&&(Z (a5 0x10c26076c874b3133d4457) lx ov di di)))))&&((((((((Z (a5 0x130738844b613694757) jv ov di di)&&(Z (a5 0x3815036854cf6516d7) fy fy di dk))&&((Z (a5 0x1422c860c74e) vh lu di di)&&(Z (a5 0x30748800944d5ce14f1535540d545915a05b) 11448363 ni et eg)))&&((Z (a5 0xc2248554) oz ov di di)&&(Z (a5 0x401424cc5ce54f) oa lh di di)))&&(([fk,fe,fb,ff].all (fun r=>(fk::[fe,fb,ff]).contains r))&&([fe,fb,ff].all (fun r=>(fb::[fe,ff]).contains r))))&&((((([fe,ff].all (fun r=>(fe::[ff]).contains r))&&(di.all (fun a=>a==ff||dz.contains a)))&&((Z (a5 tz) gu ie di di)&&([fk,fe,fc,fb,ff].all (fun r=>(fc::[fk,fe,fb,ff]).contains r))))&&(([fe,fb,ff].all (fun r=>(fe::[fb,ff]).contains r))&&(Z (a5 0x4805c150254344d1537598df) xm fu a8 a8)))&&((Z (a5 0x400837c67878094cc48d50f6526136957987d921b) rz js dr dj)&&(Z (a5 0x407c67878494cc48d54f7987d985b) li js dr dj))))&&(((((Z (a5 0x5c15025434c544d7598df) pt pt dr di)&&(Z (a5 0x8360c64d68f751515821) rb gv a8 a8))&&((Z (a5 0x4805c154250360c74d6ce68f1538df860) pu gc a8 a8)&&(Z (a5 0x4805c150254344d1538df) pv gc a8 a8)))&&((Z (a5 0x5c04815038c678780914c5cd08f) os np a8 a8)&&(Z (a5 0x431049661c) ib oc a8 a8)))&&((Z (a5 0x17878088cb18d80e8d1613694757) 40349206885 jl a8 a8)&&([4032].all (fun r=>(4032::[]).contains r)))))&&(((((Z (a5 ae0) fz fz du dk)&&(Z (a5 0xc264d6ce68f751554) fy fy dx dj))&&((Z (a5 0xc224864d6ce751554) aa7 jl a8 a8)&&(Z (a5 0x8320964d68f75139b) 637692326 wn dx dj)))&&((Z (a5 0xc524b6dd) ac3 oo a8 a8)&&(Z (a5 0x641682) od lc dx di)))&&((Z (a5 0x68c08f6d20940d5) mr kf dx dh)&&(Z (a5 0x6c06822463cc) tc lu dx di)))))&&((((((((Z (a5 uy) fy fy dr di)&&(Z (a5 0x4420e1d02d151a4dc5dd) ov sy a8 a8))&&((Z (a5 0x406466c974b4cc54f5d1352) aa6 mf a8 a8)&&(Z (a5 0x2c02011c27466876485d2513) s4 tq a8 a8)))&&((Z (a5 0x4008334638944b4cc50f5d1652695757) vg mf a8 a8)&&(a8.all (fun a=>a==ff||dn.contains a))))&&((Z (a5 0x3404c24461475c8392) rk tq a8 a8)&&(Z (a5 0x7466486c914c04e0cf5d24d4) aa8 3461952 a8 a8)))&&((((([63,fm,fh,fd,fe,fc,ff].all (fun r=>(fh::[63,fm,fd,fe,fc,ff]).contains r))&&([63,fm,fd,fe,fc,ff].all (fun r=>(fc::[63,fm,fd,fe,ff]).contains r)))&&(([63,fm,fd,fe,ff].all (fun r=>(fe::[63,fm,fd,ff]).contains r))&&([63,fm,fd,ff].all (fun r=>(ff::[63,fm,fd]).contains r))))&&(([63,fm,fd].all (fun r=>(fm::[63,fd]).contains r))&&([63,fd].all (fun r=>(63::[fd]).contains r))))&&(([63,4032,fm,fh,fd,fe,fc,fb,ff].all (fun r=>(63::[4032,fm,fh,fd,fe,fc,fb,ff]).contains r))&&([4032,fm,fh,fd,fe,fc,fb,ff].all (fun r=>(fh::[4032,fm,fd,fe,fc,fb,ff]).contains r)))))&&((((([4032,fm,fd,fe,fc,fb,ff].all (fun r=>(fm::[4032,fd,fe,fc,fb,ff]).contains r))&&([4032,fd,fe,fc,fb,ff].all (fun r=>(fd::[4032,fe,fc,fb,ff]).contains r)))&&(([4032,fe,fc,fb,ff].all (fun r=>(4032::[fe,fc,fb,ff]).contains r))&&(Z (a5 0x8067c88c908c04e14f5184da5db4de660761) 41449685030 my a8 a8)))&&(([63,4032,fm,fh,fd,fi,fk,fe,fc,fb,ff].all (fun r=>(fk::[63,4032,fm,fh,fd,fi,fe,fc,fb,ff]).contains r))&&([63,4032,fm,fh,fd,fi,fe,fc,fb,ff].all (fun r=>(fh::[63,4032,fm,fd,fi,fe,fc,fb,ff]).contains r))))&&(([63,4032,fm,fd,fi,fe,fc,fb,ff].all (fun r=>(63::[4032,fm,fd,fi,fe,fc,fb,ff]).contains r))&&([4032,fm,fd,fi,fe,fc,fb,ff].all (fun r=>(4032::[fm,fd,fi,fe,fc,fb,ff]).contains r)))))&&((((([fm,fd,fi,fe,fc,fb,ff].all (fun r=>(fm::[fd,fi,fe,fc,fb,ff]).contains r))&&([fd,fi,fe,fc,fb,ff].all (fun r=>(fd::[fi,fe,fc,fb,ff]).contains r)))&&(([fi,fe,fc,fb,ff].all (fun r=>(fi::[fe,fc,fb,ff]).contains r))&&(h7 ft 13 14 ea)))&&((h7 gu 10 14 ew)&&(h7 jr 10 14 dw)))&&((h7 kb 10 14 dv)&&(h7 fs 12 14 eu)))))=AB:=by decide +kernel
abbrev q8f:=J (H (J d5))
abbrev q8t:=O (G (G (J d5)))
abbrev q8x:=H d5
abbrev vL:=G d5
abbrev vN:=I d5
abbrev vV:=J d5
abbrev wJ:=O q8f
abbrev xG:=U q8f
abbrev xH:=G q8x
abbrev xR:=I q8x
abbrev yH:=H q8x
abbrev yV:=J vL
abbrev zN:=J q8x
abbrev zV:=J vN
abbrev zW:=H vN
abbrev q1p:=J vV
abbrev q1q:=I vV
abbrev q1r:=U (J xH)
abbrev q1s:=I vN
abbrev q1t:=G vN
abbrev q1u:=O (I yV)
abbrev q1v:=H vL
abbrev q1w:=I vL
abbrev q1x:=G vL
abbrev q1M:=G vV
abbrev q1T:=H vV
lemma f2:((((((((((h7 ib 10 14 dz)&&((h7 fs 12 14 dn)&&(Z (a5 0x10088311279509e821) 22548578325 jh a8 a8)))&&((Z (a5 0x10088311279589e) 26843545625 jh a8 a8)&&(Z (a5 0x7c17828834c7488589) 20406075392 910 a8 a8)))&&((Z (a5 0x801782883507488589) 22554083328 910 a8 a8)&&(Z (a5 0x580883795) 26850099200 jh a8 a8)))&&(((((Z (a5 0x58088270350c80e68f79461561e8606e1) 31632654336 sp a8 a8)&&(Z (a5 0x58088270350c80e68f7946154de7e0661) 25087967232 sp a8 a8))&&((Z (a5 0x1000c288c7cd84e592554) 27924103194 iw ey dq)&&(Z (a5 0x10088c7cd80e592) 23628087318 iw ey dq)))&&((Z (a5 0x10040c59289e) 32220241950 gc ei dh)&&(Z (a5 0xc260c64d6ce68f710554860) 33814216735 xw ei ei)))&&((ev.all (fun a=>dh.contains a))&&(ev.all (fun a=>ey.contains a)))))&&(((((ev.all (fun a=>ei.contains a))&&(Z (a5 0x4805c150254358444d1537598df) 66537902141 nr ev ev))&&((h7 xe 13 14 ev)&&(Z (a5 sv) jo gh dq dq)))&&((Z (a5 ad9) fu fu ek dq)&&(h7 fu 12 14 (B 2991))))&&(((B 2991).all (fun a=>ek.contains a))&&(Z (a5 0x10c56076cb793857) 9814671369 rp di di))))&&(((((Z (a5 0x44e0121540d5) pn kf dh dh)&&(Z (a5 0x121540d561e7606e1) 687865897 kl dh dh))&&((Z (a5 0x78c80d8ce012093154) rd oy dh dh)&&(Z (a5 0x78c84d8ce0120d3154) py oy dh dh)))&&((Z (a5 0x130744b7938d7) 35433615393 rp di di)&&(Z (a5 0x160774b7938d7) 35987128353 rp di di)))&&((Z (a5 0x78c80e8d1) oq jv dt dt)&&(Z (a5 0x14244e8e0) nq jc dt dt))))&&((((((((Z (a5 0xc260c6ce7513da) lx jv dt dt)&&(Z (a5 0xc260c6ce68f860) mz jc dt dt))&&((Z (a5 0x4805025434c535165d7e3) 16361779200 uk ej dt)&&(h7 16361779200 11 14 (B 2999))))&&(((B 2999).all (fun a=>ej.contains a))&&(h7 fu 12 14 (B 3003))))&&(((B 3003).all (fun a=>dq.contains a))&&(Z (a5 0x4403413055c64c748b) yq oj dt dv)))&&(((((Z (a5 0x4805c150244d153) si iw dh dh)&&(Z (a5 ti) gi kb dy dt))&&((Z (a5 ae1) rf gi dy dy)&&(Z (a5 0x1802411c361e6df661) ac8 ix dh dh)))&&((Z (a5 0x1802411c385f) ss ix dh dh)&&(Z (a5 0x84d6ce25179361431519781921d) my mj dy dw)))&&((Z (a5 0x1923147951de3607e1) 3221237952 kl dm dh)&&(Z (a5 0x1926147951de6607e1) 3271557312 kl dm dh))))&&(((((Z (a5 zu) nl np dm dm)&&(Z (a5 0x8407c17832463cc) ke np dm dm))&&((Z (a5 0x6c06416032463cc) td np dm dm)&&(dy.all (fun a=>dh.contains a))))&&((h7 gx 12 14 (B 3005))&&((B 3005).all (fun a=>dy.contains a))))&&((h7 uk 11 14 (B 3006))&&((B 3006).all (fun a=>dt.contains a)))))&&(((((Z (a5 0x5805c154250370c74d6ce68f11215389e8df860) 65446871100 gc ei dh)&&(Z (a5 0x48054250360c6ce68f860) jo gh ek dq))&&((Z (a5 0x1802c11c260c74d64e) ab6 mw dh dh)&&(Z (a5 0x6406020466481cc04e) s7 lu dx di)))&&((Z (a5 0x44e0121540d561e7606e1) lx im dh dh)&&(Z (a5 0x61e65f6e1) ac9 ix dh dh)))&&((Z (a5 0x6c03c374644960c60f69839b) 755159040 ad2 ek dq)&&(Z (a5 0x7406022c62c814c74e) vh lu dx di)))))&&((((((((ek.all (fun a=>dh.contains a))&&(ek.all (fun a=>dx.contains a)))&&((Z (a5 0x14244e) zj mw dh dh)&&(Z (a5 0x1802c11c244d44e) 145600 mw dh dh)))&&((Z (a5 0x4403022c62c814c44e) 137313 lu dj di)&&(Z (a5 0x7406416052c660c64d751) 587204835 oj dt dv)))&&((Z (a5 rl) ko gh dh di)&&([63,4032,fm,fd].all (fun r=>(63::[4032,fm,fd]).contains r))))&&((((([4032,fm,fd].all (fun r=>(4032::[fm,fd]).contains r))&&([fm,fd].all (fun r=>(fm::[fd]).contains r)))&&((Z (a5 0x10028640c718) 1040445374 ja ei dh)&&(Z (a5 0x10040c59289e) pr ps ei dh)))&&((h7 pr 11 14 ey)&&(ey.all (fun a=>ei.contains a))))&&((h7 65446871100 10 14 (B 3055))&&((B 3055).all (fun a=>ei.contains a)))))&&(((((h7 pr 11 14 (B 3063))&&((B 3063).all (fun a=>ei.contains a)))&&((h7 pr 11 14 (B 3067))&&((B 3067).all (fun a=>ei.contains a))))&&((h7 1040445374 11 14 (B 3069))&&((B 3069).all (fun a=>ei.contains a))))&&((h7 pr 11 14 (B 3070))&&((B 3070).all (fun a=>ei.contains a)))))&&(((((h7 pr 11 14 ei)&&(h7 li 10 14 eb))&&((h7 io 11 14 (B 3567))&&((B 3567).all (fun a=>dx.contains a))))&&((h7 kp 9 14 eg)&&(h7 ga 10 14 eh)))&&((h7 fs 12 14 ez)&&(ez.all (fun a=>dm.contains a))))))&&((((((((h7 fs 12 14 et)&&(et.all (fun a=>di.contains a)))&&((h7 fs 12 14 du)&&(h7 ij 12 14 ec)))&&((h7 ga 10 14 ef)&&(h7 fw 10 14 em)))&&((h7 vn 10 14 ee)&&(h7 vn 10 14 er)))&&(((((h7 ko 9 14 ed)&&(h7 fs 12 14 dk))&&((h7 ij 12 14 eo)&&(h7 io 11 14 (B 3951))))&&(((B 3951).all (fun a=>dx.contains a))&&(h7 ga 10 14 ep)))&&((h7 io 11 14 en)&&(en.all (fun a=>dj.contains a)))))&&(((((h7 fs 12 14 fa)&&(h7 fs 12 14 ex))&&((h7 fs 12 14 dl)&&(h7 ps 11 14 el)))&&((h7 jo 9 14 ek)&&(h7 ps 11 14 ej)))&&((h7 gh 9 14 dq)&&(h7 gi 10 14 dy))))&&(((((h7 kb 10 14 dt)&&(h7 ps 11 14 dh))&&((h7 ij 12 14 dp)&&(h7 ft 13 14 dr)))&&((h7 io 11 14 dj)&&(h7 fs 12 14 dm)))&&((h7 fs 12 14 di)&&(h7 ft 13 14 (B 4095))))))=AB:=by decide +kernel
abbrev q8o:=U (J (J (I f2)))
abbrev q8C:=J f2
abbrev vM:=H f2
abbrev vO:=I f2
abbrev vT:=G f2
abbrev wD:=U (G (H q8C))
abbrev yW:=I vM
abbrev zO:=I q8C
abbrev zP:=G q8C
abbrev zQ:=H q8C
abbrev zX:=J vO
abbrev qb:=J q8C
abbrev q1y:=J vM
abbrev q1z:=H vM
abbrev q1A:=G vM
abbrev q1B:=H vO
abbrev q1C:=O (H yW)
abbrev q1D:=I vO
abbrev q1E:=G vO
abbrev q1F:=J vT
abbrev q1G:=H vT
abbrev q1H:=I vT
abbrev q1I:=G vT
lemma l5:((((((((f6 kg 2658432 270912 ic 0 0 5 gE)&&(f6 va 1048612 8653121 jz 0 0 3 gF))&&((f6 tq 1572996 262467 ic 0 0 4 gG)&&(f6 nv 1073778700 15032410115 gb jb 0x218a0 6 gH)))&&((f6 xn tv 47915879232 tg 32 31 6 eO)&&(f6 910 140 770 511 0 0 3 eP)))&&((f6 11717420 3178540 8538880 gj 32 32 4 eR)&&(f6 lc 1572996 258 255 0 0 4 eS)))&&(((((f6 pa 67141676 704798722 gb jb yy 6 eT)&&(f6 nm vj xk fx gn 0x208a58a2 9 eV))&&((f6 kl 1076887552 12885164032 511 0 0 4 eW)&&(f6 ii 83890180 16385 255 0 0 4 eX)))&&((f6 ov 1573028 8390914 ic jb vp 6 eY)&&(f6 rj 1573028 8653123 gb 32 32 7 eZ)))&&((f6 mw 4100 24579 255 0 0 4 fC)&&(f6 ma 83890308 33579331 gb gl 0x8618e38e3 8 fE))))&&(((((f6 oj 4256 141379 jz 0 0 7 fJ)&&(f6 mt zq xl jf 32 33 9 fK))&&((f6 mt zq xl jf 32 32 9 fL)&&(f6 jj uf ad3 jz jb yx 7 Nv)))&&((f6 rh tv 13019136000 ic 0 0 5 Ny)&&(f6 aa4 83922988 671238977 fl 32 32 9 Oa)))&&((f6 95703 69764 25939 ks jb vp 6 Of)&&(f6 xi 1157664940 50096925507 uw mg 0x9e79248218629659a2 11 Og))))&&(((((f6 uq 1074266144 36515872771 jz 32 34 7 Oh)&&(f6 xv 1074266272 36515874883 ks 32 32 8 Oi))&&((f6 xh 1161298048 50105420608 jf jb yx 9 Oj)&&(f6 mu 1076363304 45105807363 gb jb 0x248e1 8 Ok)))&&((f6 rb 1159200804 41381265411 fl 32 33 9 Ol)&&(f6 xg 1161334784 50105573376 fx gn 0x228a28a2 9 Om)))&&((f6 xu zp 40810842432 ks 0 0 6 On)&&(f6 xj tw 49400933184 jf ji wh 9 Oo))))=AB:=by decide +kernel
abbrev qc:=J l5
abbrev qh:=H l5
abbrev ql:=I l5
abbrev qp:=G l5
lemma l6:((((((((f6 os 1074790436 38663356417 ic 32 34 6 Op)&&(f6 pv 1076924460 47253438465 fq gn 0x258e28a2 9 Oq))&&((f6 pu 1160773676 47924379649 fq ji 0x8a38a2 9 Os)&&(f6 wz 37032 141891 gb 32 32 8 Ou)))&&((f6 s6 36876 17217 ic 32 32 5 Ov)&&(f6 jr 85463076 ab7 fl gl 0x9258a2864 10 Ow)))&&((f6 37449 36872 577 511 0 0 3 Pa)&&(f6 rq 2658440 270915 gj gl 0x8e3863923 8 Pb)))&&(((((f6 11714604 3178540 8536064 jz 0 0 4 Pc)&&(f6 rr 67141676 671236096 ic 0 0 5 Pd))&&((f6 mm 70287404 ab0 gb 32 33 7 Pe)&&(f6 aa3 ud 679889729 fo 32 32 11 Pg)))&&((f6 10385856 1577088 8808768 ks 32 32 7 Pi)&&(f6 tj 4128 8783937 4095 32 32 5 Pj)))&&((f6 kb 1577124 8808771 gf gl 0x9228e28e2 10 Pk)&&(f6 lj zn yd gj ji 0x861861 7 Py))))&&(((((f6 jj uf ad3 jz 0 0 5 Pz)&&(f6 tb 87068672 134497088 gj 32 32 6 Qa))&&((f6 kq 67141772 167797506 gb ji 0x8a2862 7 Qd)&&(f6 kp 87592960 168058880 gb gm 0x8618e38e38e3 8 Qe)))&&((f6 aa1 nf 713452352 fx 32 31 9 Qh)&&(f6 tk 3707020 287555 fq 32 32 9 Qp)))&&((f6 ln uf 134234945 gj 32 32 8 Qw)&&(f6 ad6 3707008 287552 gj gn zv 8 Qy))))&&(((((f6 s3 18911232 679870464 ic 0 0 5 Rd)&&(f6 lw 87068672 679886848 gj 32 34 8 Re))&&((f6 wv 335609860 16400 255 0 0 4 Rg)&&(f6 mm 70287404 ab0 gb 32 32 5 Rl)))&&((f6 12516288 3707008 8809280 th 2080 2081 7 Rp)&&(f6 ot 67141760 15200183040 0x7ffffff 2080 2145 6 Rq)))&&((f6 nz 3702912 8547072 gb 32 33 7 Ru)&&(f6 ns zl xz gf gl 0x8a28a4920 9 Ry))))=AB:=by decide +kernel
abbrev qq:=J l6
abbrev qr:=H l6
abbrev qt:=I l6
abbrev qw:=G l6
lemma l7:((((((((f6 ab2 68681892 578971906 th 32 32 9 Sa)&&(f6 uu 3702796 15032410114 gj 32 32 4 Sc))&&((f6 lj zn yd gj ji 0x8638a3 8 Sg)&&(f6 li 1076400264 10737689155 ms gl 0x865862965 10 Sh)))&&((f6 kg 2658432 270912 ic 32 33 6 Sj)&&(f6 rq 2658440 270915 gj 32 32 7 Sk)))&&((f6 tm 3706892 286723 gb jb 0x238e3 8 Sl)&&(f6 ni pp ad0 gj jb 0x238e2 8 Sv)))&&(((((f6 ni pp ad0 gj jb vp 7 Sz)&&(f6 vi 3702796 24578 jz 0 0 4 Ti))&&((f6 mh zp 6442713408 ic 32 33 6 Tt)&&(f6 oi 1159200896 6476267840 gj ji 0x8638a3 8 Tu)))&&((f6 nt tw ya fl gm 0x8628a28a4924 9 Ty)&&(f6 zd 1075318788 6442737667 gb gn 0x228a2820 6 Ua)))&&((f6 nt tw ya fl ik 0x218629208a2 8 Ub)&&(f6 zk 3182592 8801088 ks 32 33 6 Ug))))&&(((((f6 tm 3706892 286723 gb 32 32 6 Uu)&&(f6 3461133 3182604 278529 jz 32 32 4 Uv))&&((f6 sp 1076924428 12885180417 gb gn 0x22822860 6 Uw)&&(f6 sy 335609892 537018384 ic 0 0 5 Uy)))&&((f6 s8 ac0 134234128 jz 0 0 5 Uz)&&(f6 oc ab9 aa9 fl gn 0x208628a2 8 Va)))&&((f6 ab8 ac0 167796754 gj 32 32 6 Vb)&&(f6 oc ab9 aa9 fl jy 0x218a28a28638a2 8 Vc))))&&(((((f6 tn 3702924 25346 gb jb 0x208a2 7 Ve)&&(f6 nm vj xk fx gl 0x8228a38e3 10 Vg))&&((f6 tk 3707020 287555 fq gm 0x8249218a48e3 9 Vh)&&(f6 jr 85463076 ab7 fl jy 0x228a4924924920 9 Vi)))&&((f6 kd 1076400136 10737688579 gj 32 32 8 Vo)&&(f6 jv 83890212 537018369 ic ji wh 7 Vq)))&&((f6 ab3 84938788 545669121 gj 32 32 8 Vr)&&(f6 lz 19435528 168042499 gj gn zv 8 Vt))))=AB:=by decide +kernel
abbrev qx:=J l7
abbrev qy:=H l7
abbrev q1h:=I l7
abbrev q1n:=G l7
lemma w3:(((((f6 sk 1077448844 15032673091 fo ik 0x208a38a19a6 11 Vx)&&((f6 pt ow 50105311234 fx 32 32 10 Wx)&&(f6 wn 32936 704784898 ks 32 32 6 Xd)))&&((((f6 my tv 13019136832 gb 32 32 5 Xn)&&(f6 xw 18257383436 15036866579 fv 32 31 10 Xp))&&(f6 nr ut xy iq ir yf 12 Xq))&&(f6 xe 18609180716 47928725329 po 32 32 13 Xr)))&&((((f6 uk 1157664812 47915876353 fq ll vu 11 Mm)&&(f6 wc 1052708 8800577 ks 32 32 7 Mn))&&(f6 kb 1577124 8808771 gf gl 0x8a28a5922 10 Mo))&&(f6 ns zl xz gf mg 0x8e38e59628e5965961 10 Mp)))&&((((f6 ad2 16814088 134218305 ox 32 32 5 Mr)&&(f6 ma 83890308 33579331 gb jb 0x22862 7 Ms))&&(f6 rs 83890340 570583363 gf jb yx 10 Mw))&&(f6 ps 1077448748 49400930307 fo 32 32 11 Mz)))=AB:=by decide +kernel
lemma c8:(((((((m4 mf 2134056 8784449 gb)&&((m4 gg zo ye ic)&&(m4 km vj 8547074 fq)))&&(m4 gi ty so gf))&&((m4 gx sg rg fx)&&(m4 gh tu sr gb)))&&((((m4 ft ip il fg)&&((m4 fs ka jq fp)&&(m4 ga og nk fl)))&&((m4 fw nf nj fq)&&(m4 jn yv ad7 gb)))&&((m4 gv tx sj fl)&&(m4 jm yu yr fo))))&&((((m4 ie ad8 ad5 fl)&&((m4 ib ud wq fl)&&(m4 fy ow pc fq)))&&((m4 ia pp vd gf)&&(m4 fz mn lm fo)))&&((m4 gu zb wu fl)&&(m4 gp ue te fl))))&&((((m4 gk ol nx fo)&&((m4 fu kj jx fv)&&(m4 gc ob mx fq)))&&((m4 ij ts sl iz)&&(m4 io we vl fv)))&&((m4 js zi xa ms)&&(m4 ja wf ve fx))))=AB:=by decide +kernel
abbrev q8h:=H c8
abbrev q8n:=H (G c8)
abbrev q8p:=O (I (I c8))
abbrev q8v:=U (H q8h)
abbrev vU:=I c8
abbrev vW:=G c8
abbrev vY:=J c8
abbrev wE:=O (H q8h)
abbrev wF:=U (I q8h)
abbrev wP:=J q8h
abbrev wS:=U q8n
abbrev xJ:=O (H vU)
abbrev yF:=G q8h
abbrev yL:=G vY
abbrev yS:=O (G vU)
abbrev yT:=O q8n
abbrev yY:=O (I q8h)
abbrev zC:=I vW
abbrev zS:=U (I vU)
abbrev zU:=G vW
abbrev qz:=J vW
abbrev q1c:=U (H vU)
abbrev q1d:=U (G vU)
abbrev q1O:=H vY
abbrev q1Q:=U yL
lemma g7:((((((((((c6 mf jb yy 6 eN)&&(c6 gg 32 33 5 eQ))&&(c6 km ik 0x238638638a2 8 eU))&&(c6 gi 32 32 8 fB))&&((((c6 gg 2080 2209 6 fD)&&(c6 gi 32 31 8 fF))&&(c6 gi gl 0x8e38e1922 8 fG))&&(c6 gi gl 0x8e38628a2 8 fH)))&&((((c6 gi gn 0x218a2862 8 fI)&&(c6 gx 32 34 10 Nt))&&(c6 gx 32 34 10 Nu))&&(c6 gh 32 32 8 Nw)))&&((((c6 gh 32 32 8 Nx)&&(c6 gh jy 0x228618e38e38e3 8 Nz))&&(c6 gx 32 32 10 Ob))&&(c6 gx 32 34 10 Oc)))&&(((((((c6 gh jb yy 7 Od)&&(c6 gx jy 0x24862925965961 10 Oe))&&(c6 ft jd zr 13 Ot))&&(c6 fs 32 33 12 Ox))&&((((c6 fs 32 33 12 Oy)&&(c6 fs 32 33 12 Oz))&&(c6 ga jp 0x9658a1925861924 10 Pf))&&(c6 fs 32 32 12 Ph)))&&((((c6 fs 32 33 12 Pl)&&(c6 fw 32 33 9 Pm))&&(c6 fw 32 32 9 Pn))&&(c6 fw 32 33 9 Po)))&&((((c6 fw mi 0x229249249249238e2 9 Pp)&&(c6 fw 32 32 9 Pq))&&(c6 jn ji 0x8e18e1 8 Pr))&&(c6 jn 32 32 8 Ps))))&&(((((((c6 jn 32 32 8 Pt)&&(c6 gg ji wh 7 Pu))&&(c6 jn 32 32 8 Pv))&&(c6 jn 2080 2145 8 Pw))&&((((c6 fw 32 32 9 Px)&&(c6 fw gm 0x8a3864924924 9 Qb))&&(c6 fw gl 0x8608a2924 9 Qc))&&(c6 fw ji 0x8218a2 9 Qf)))&&((((c6 fw mg 0x8a39248638e39238e1 9 Qg)&&(c6 gv gn 0x218e38e3 8 Qi))&&(c6 gv 32 32 8 Qj))&&(c6 gv 2080 2145 8 Qk)))&&((((c6 gv 32 32 8 Ql)&&(c6 gv gn 0x228e28a2 8 Qm))&&(c6 jm 32 33 10 Qn))&&(c6 ie 32 32 9 Qo))))&&(((((((c6 jm 2080 2080 10 Qq)&&(c6 jm 32 34 10 Qr))&&(c6 km 32 32 9 Qs))&&(c6 jm 32 32 10 Qt))&&((((c6 jm jp 0x965965924861863 10 Qu)&&(c6 ga 32 32 9 Qv))&&(c6 ga 32 32 9 Qx))&&(c6 ga 32 32 9 Qz)))&&((((c6 ga 32 32 9 Ra)&&(c6 ga ik 0x23924924924 9 Rb))&&(c6 ga 32 33 9 Rc))&&(c6 ga 32 32 9 Rf)))&&((((c6 ga ik 0x228a4924923 9 Rh)&&(c6 ib 32 32 9 Ri))&&(c6 ib 32 32 9 Rj))&&(c6 ib 32 32 9 Rk))))=AB:=by decide +kernel
abbrev wU:=J g7
abbrev wW:=H g7
abbrev wX:=I g7
abbrev xA:=G g7
lemma g8:((((((((((c6 ib gm 0x8e38e18a3924 9 Rm)&&(c6 fy 32 32 8 Rn))&&(c6 fy gl 0x9238e3921 8 Ro))&&(c6 ia jb vp 8 Rr))&&((((c6 ia jb 0x218e3 8 Rs)&&(c6 fz gl 0x8e1862921 10 Rt))&&(c6 ia gl 0x8618638e3 9 Rv))&&(c6 fz 32 32 10 Rw)))&&((((c6 fz gl 0x8e19218e1 10 Rx)&&(c6 fz 32 32 10 Rz))&&(c6 fz 32 32 10 Sb))&&(c6 fz mi 0x258e58e6961861925 10 Sd)))&&((((c6 fs ig su 12 Se)&&(c6 ft 32 32 13 Sf))&&(c6 ft 32 34 13 Si))&&(c6 ga ik 0x258628a2965 10 Sm)))&&(((((((c6 fs 32 33 12 Sn)&&(c6 gh gm 0x922924925921 9 So))&&(c6 fw 32 32 10 Sp))&&(c6 fs 32 33 12 Sq))&&((((c6 fs 32 33 12 Sr)&&(c6 fs 32 33 12 Ss))&&(c6 fs 32 34 12 Su))&&(c6 gu 32 32 9 Sw)))&&((((c6 gu 32 32 9 Sx)&&(c6 gu 32 32 9 Sy))&&(c6 gu ik 0x218638e3924 9 Ta))&&(c6 gp 32 32 9 Tb)))&&((((c6 gp 32 32 9 Tc)&&(c6 gp 32 33 9 Td))&&(c6 gp 32 33 9 Te))&&(c6 gp gm 0x8e49248638a4 9 Tf))))&&(((((((c6 mf 2080 2273 7 Tg)&&(c6 fy gl 0x8618e4921 9 Th))&&(c6 fy gn 0x24864921 9 Tj))&&(c6 fy gn 0x218e4924 9 Tk))&&((((c6 fy gn 0x21924921 9 Tl)&&(c6 fy ji 0x863924 9 Tm))&&(c6 fs ll vt 12 Tn))&&(c6 ft 32 32 13 To)))&&((((c6 ft 32 34 13 Tp)&&(c6 ft 32 32 13 Tq))&&(c6 gk 32 33 10 Tr))&&(c6 gk 32 32 10 Ts)))&&((((c6 gk 32 33 10 Tv)&&(c6 gk 32 32 10 Tw))&&(c6 gk 2080 2080 10 Tx))&&(c6 gk 2080 2081 10 Tz))))&&(((((((c6 gk jp 0x8a39249248a4921 10 Uc)&&(c6 gk 32 32 10 Ud))&&(c6 fu 32 33 10 Ue))&&(c6 fu 32 32 10 Uf))&&((((c6 fu gl 0x9628a38e5 10 Uh)&&(c6 fu 32 32 10 Ui))&&(c6 gc gn 0x228e2962 9 Uj))&&(c6 fu 32 32 10 Uk)))&&((((c6 fu 32 32 10 Ul)&&(c6 fu gn 0x228e3962 10 Um))&&(c6 fu 32 32 10 Un))&&(c6 fu 32 33 10 Uo)))&&((((c6 fu 32 32 10 Up)&&(c6 fu 32 33 10 Uq))&&(c6 fu 32 33 10 Ur))&&(c6 gc jb 0x238e1 8 Us))))=AB:=by decide +kernel
abbrev xB:=J g8
abbrev xC:=H g8
abbrev xD:=I g8
abbrev xF:=G g8
lemma g9:((((((((c6 gc 2080 2145 8 Ut)&&((c6 gc jp 0x8618628a48a28a3 8 Ux)&&(c6 fu iv yo 10 Vd)))&&((((c6 km jp 0x8618a4924922924 9 Vf)&&(c6 fs jd zt 12 Vj))&&(c6 ft gm 0x8229249248a2 13 Vk))&&(c6 ij 32 33 12 Vl)))&&((((c6 ij 32 33 12 Vm)&&(c6 ij 32 33 12 Vn))&&(c6 gc gn 0x22863963 10 Vp))&&(c6 gc ik 0x259628638e5 10 Vs)))&&((((c6 gc gm 0x9618e38a5965 10 Vu)&&(c6 gc gm 0x9639629658e3 10 Vv))&&(c6 gc iv ym 10 Vw))&&(c6 ij 32 32 12 Vy)))&&(((((c6 ij iv yn 12 Vz)&&((c6 ft 32 32 13 Wa)&&(c6 io 32 32 11 Wb)))&&((((c6 io 32 32 11 Wc)&&(c6 gp ji 0x862862 10 Wd))&&(c6 io 32 32 11 We))&&(c6 ga ji 0x8a18a2 10 Wf)))&&((((c6 io 32 32 11 Wg)&&(c6 js 32 32 9 Wh))&&(c6 js gn 0x248618a4 9 Wi))&&(c6 js 32 32 9 Wj)))&&((((c6 js ik 0x21922924924 9 Wk)&&(c6 io ir yg 11 Wl))&&(c6 ft 32 33 13 Wm))&&(c6 ft 32 33 13 Wn))))&&(((((c6 fs 32 33 12 Wo)&&((c6 fs jg L0 12 Wp)&&(c6 ft 32 32 13 Wq)))&&((((c6 fs 32 33 12 Wr)&&(c6 ie 32 32 9 Ws))&&(c6 ie 32 32 9 Wt))&&(c6 ie ik 0x249249238e2 9 Wu)))&&((((c6 fs jg L6 12 Wv)&&(c6 ft 32 32 13 Ww))&&(c6 ft gm 0x8a38e2925965 13 Wy))&&(c6 ft 32 33 13 Wz)))&&((((c6 fz 32 33 10 Xa)&&(c6 fz 32 32 10 Xb))&&(c6 fz 2080 2081 10 Xc))&&(c6 fz gm 0x9659648638e1 10 Xe))))&&(((((((c6 fz gm 0x8e48659658e1 10 Xf)&&(c6 fz 32 32 10 Xg))&&(c6 fz 32 32 10 Xh))&&(c6 mf 32 32 5 Xi))&&((((c6 ia 2080 2080 7 Xj)&&(c6 ia 0 0 7 Xk))&&(c6 fy gn 0x238a38e3 8 Xl))&&(c6 fz iv yp 10 Xm)))&&((((c6 ft fj ku 13 Xo)&&(c6 fu mi 0x228e59218629e79e7 12 Xs))&&(c6 gx jy 0x218619248639e7 12 Mq))&&(c6 ja jg L3 11 Mt)))&&((((c6 ja jg zz 11 Mu)&&(c6 ja 32 32 11 Mv))&&(c6 ja 32 32 11 Mx))&&(c6 ja wk wj 11 My))))=AB:=by decide +kernel
abbrev xI:=G g9
abbrev xL:=J g9
abbrev xM:=H g9
abbrev xN:=I g9
set_option maxHeartbeats 0 in
lemma t1:(((((((b6 kg 2658432 270912 ic 0 0 5 [] gE a8)&&(b6 va 1048612 8653121 jz 0 0 3 [] gF a8))&&(b6 tq 1572996 262467 ic 0 0 4 [] gG a8))&&(b6 nv 1073778700 15032410115 gb jb 0x218a0 6 [] gH a8))&&((((b6 mf 2134056 8784449 gb jb yy 6 [] eN dm)&&(b6 xn tv 47915879232 tg 32 31 6 [] eO dm))&&(b6 910 140 770 511 0 0 3 [] eP a8))&&(b6 gg zo ye ic 32 33 5 [] eQ a8)))&&((((b6 11717420 3178540 8538880 gj 32 32 4 [] eR a8)&&(b6 lc 1572996 258 255 0 0 4 [] eS di))&&(b6 pa 67141676 704798722 gb jb yy 6 [] eT dl))&&(b6 km vj 8547074 fq ik 0x238638638a2 8 [] eU dn)))&&((((b6 kl 1076887552 12885164032 511 0 0 4 [] eW dh)&&(b6 ii 83890180 16385 255 0 0 4 [] eX dh))&&(b6 ov 1573028 8390914 ic jb vp 6 [] eY di))&&(b6 rj 1573028 8653123 gb 32 32 7 [] eZ di)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((b6 gi ty so gf 32 32 8 [] fB dh)&&(b6 mw 4100 24579 255 0 0 4 [] fC dh))&&(b6 gg zo ye ic 2080 2209 6 [] fD dh))&&(b6 ma 83890308 33579331 gb gl 0x8618e38e3 8 [] fE dm))&&((((b6 gi ty so gf 32 31 8 [fk] fF dl)&&(b6 gi ty so gf gl 0x8e38e1922 8 [fk,fe] fG dk))&&(b6 gi ty so gf gl 0x8e38628a2 8 [fk,fe,fc] fH du))&&(b6 gi ty so gf gn 0x218a2862 8 [fk,fe,fc,fb] fI a8)))&&((((b6 oj 4256 141379 jz 0 0 7 [] fJ dv)&&(b6 mt zq xl jf 32 33 9 [] fK ec))&&(b6 mt zq xl jf 32 32 9 [fc] fL dp))&&(b6 gx sg rg fx 32 34 10 [] Nt eb)))&&((((b6 gx sg rg fx 32 34 10 [fb] Nu ec)&&(b6 jj uf ad3 jz jb yx 7 [] Nv dq))&&(b6 gh tu sr gb 32 32 8 [] Nw dq))&&(b6 gh tu sr gb 32 32 8 [fm] Nx ek)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((b6 rh tv 13019136000 ic 0 0 5 [] Ny dh)&&(b6 gh tu sr gb jy 0x228618e38e38e3 8 [fm,fd] Nz dh))&&(b6 aa4 83922988 671238977 fl 32 32 9 [] Oa di))&&(b6 gx sg rg fx 32 32 10 [fc,fb] Ob el))&&((((b6 gx sg rg fx 32 34 10 [fk,fc,fb] Oc eo)&&(b6 gh tu sr gb jb yy 7 [] Od dp))&&(b6 95703 69764 25939 ks jb vp 6 [] Of di))&&(b6 uq 1074266144 36515872771 jz 32 34 7 [] Oh ea)))&&((((b6 xv 1074266272 36515874883 ks 32 32 8 [] Oi ea)&&(b6 xh 1161298048 50105420608 jf jb yx 9 [] Oj ea))&&(b6 mu 1076363304 45105807363 gb jb 0x248e1 8 [] Ok ea))&&(b6 rb 1159200804 41381265411 fl 32 33 9 [] Ol ea)))&&((((b6 xu zp 40810842432 ks 0 0 6 [] On ea)&&(b6 xj tw 49400933184 jf ji wh 9 [] Oo ea))&&(b6 os 1074790436 38663356417 ic 32 34 6 [] Op ea))&&(b6 wz 37032 141891 gb 32 32 8 [] Ou dv)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t6:(((((((b6 s6 36876 17217 ic 32 32 5 [] Ov di)&&(b6 fs ka jq fp 32 33 12 [] Ox ew))&&(b6 fs ka jq fp 32 33 12 [fd] Oy dw))&&(b6 fs ka jq fp 32 33 12 [fh,fd] Oz dv))&&((((b6 37449 36872 577 511 0 0 3 [] Pa dq)&&(b6 rq 2658440 270915 gj gl 0x8e3863923 8 [] Pb dq))&&(b6 11714604 3178540 8536064 jz 0 0 4 [] Pc dz))&&(b6 rr 67141676 671236096 ic 0 0 5 [] Pd di)))&&((((b6 aa3 ud 679889729 fo 32 32 11 [] Pg dz)&&(b6 fs ka jq fp 32 32 12 [fm,fh,fd] Ph dz))&&(b6 10385856 1577088 8808768 ks 32 32 7 [] Pi dh))&&(b6 tj 4128 8783937 4095 32 32 5 [] Pj di)))&&((((b6 fs ka jq fp 32 33 12 [63,fm,fh,fd] Pl eu)&&(b6 fw nf nj fq 32 33 9 [] Pm eh))&&(b6 fw nf nj fq 32 32 9 [fb] Pn en))&&(b6 fw nf nj fq 32 33 9 [fe,fb] Po dq)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t7:(((((((b6 fw nf nj fq 32 32 9 [] Pq dr)&&(b6 jn yv ad7 gb ji 0x8e18e1 8 [] Pr ej))&&(b6 jn yv ad7 gb 32 32 8 [fh] Ps dy))&&(b6 jn yv ad7 gb 32 32 8 [4032,fh] Pt dt))&&((((b6 gg zo ye ic ji wh 7 [] Pu el)&&(b6 jn yv ad7 gb 32 32 8 [63,4032,fh] Pv dq))&&(b6 jn yv ad7 gb 2080 2145 8 [63,4032,fm,fh] Pw dh))&&(b6 fw nf nj fq 32 32 9 [] Px dm)))&&((((b6 lj zn yd gj ji 0x861861 7 [] Py a8)&&(b6 jj uf ad3 jz 0 0 5 [] Pz a8))&&(b6 tb 87068672 134497088 gj 32 32 6 [] Qa a8))&&(b6 fw nf nj fq gl 0x8608a2924 9 [] Qc dl)))&&((((b6 kq 67141772 167797506 gb ji 0x8a2862 7 [] Qd di)&&(b6 kp 87592960 168058880 gb gm 0x8618e38e38e3 8 [] Qe dh))&&(b6 fw nf nj fq ji 0x8218a2 9 [] Qf dh))&&(b6 aa1 nf 713452352 fx 32 31 9 [] Qh a8)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t8:(((((((b6 gv tx sj fl gn 0x218e38e3 8 [] Qi dj)&&(b6 gv tx sj fl 32 32 8 [fm] Qj di))&&(b6 gv tx sj fl 2080 2145 8 [63,fm] Qk dp))&&(b6 gv tx sj fl 32 32 8 [63,fm,fi] Ql dr))&&((((b6 gv tx sj fl gn 0x228e28a2 8 [63,fm,fh,fi] Qm a8)&&(b6 jm yu yr fo 32 33 10 [] Qn dw))&&(b6 ie ad8 ad5 fl 32 32 9 [] Qo dm))&&(b6 tk 3707020 287555 fq 32 32 9 [] Qp dm)))&&((((b6 jm yu yr fo 2080 2080 10 [] Qq dm)&&(b6 jm yu yr fo 32 34 10 [4032,fh] Qr dv))&&(b6 km vj 8547074 fq 32 32 9 [] Qs dz))&&(b6 jm yu yr fo 32 32 10 [4032,fm,fh] Qt dz)))&&((((b6 ga og nk fl 32 32 9 [] Qv dr)&&(b6 ln uf 134234945 gj 32 32 8 [] Qw dq))&&(b6 ga og nk fl 32 32 9 [fh] Qx ef))&&(b6 ad6 3707008 287552 gj gn zv 8 [] Qy ej)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t9:(((((((b6 ga og nk fl 32 32 9 [fh,fd] Qz ee)&&(b6 ga og nk fl 32 32 9 [fm,fh,fd] Ra ed))&&(b6 ga og nk fl 32 33 9 [fc,fb] Rc dq))&&(b6 s3 18911232 679870464 ic 0 0 5 [] Rd dv))&&((((b6 ga og nk fl 32 32 9 [fk,fc,fb] Rf en)&&(b6 wv 335609860 16400 255 0 0 4 [] Rg di))&&(b6 ib ud wq fl 32 32 9 [fd] Ri dw))&&(b6 ib ud wq fl 32 32 9 [fh,fd] Rj dv)))&&((((b6 ib ud wq fl 32 32 9 [] Rk di)&&(b6 mm 70287404 ab0 gb 32 32 5 [] Rl a8))&&(b6 fy ow pc fq 32 32 8 [] Rn ep))&&(b6 12516288 3707008 8809280 th 2080 2081 7 [] Rp a8)))&&((((b6 ot 67141760 15200183040 0x7ffffff 2080 2145 6 [] Rq du)&&(b6 ia pp vd gf jb vp 8 [] Rr dv))&&(b6 ia pp vd gf jb 0x218e3 8 [ff] Rs dj))&&(b6 nz 3702912 8547072 gb 32 33 7 [] Ru dw)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u4:(((((((b6 ia pp vd gf gl 0x8618638e3 9 [] Rv dw)&&(b6 fz mn lm fo 32 32 10 [fd] Rw dw))&&(b6 ns zl xz gf gl 0x8a28a4920 9 [] Ry dl))&&(b6 fz mn lm fo 32 32 10 [] Rz dm))&&((((b6 ab2 68681892 578971906 th 32 32 9 [] Sa dz)&&(b6 fz mn lm fo 32 32 10 [4032,fm,fh,fd] Sb dz))&&(b6 uu 3702796 15032410114 gj 32 32 4 [] Sc a8))&&(b6 ft ip il fg 32 32 13 [fi] Sf dn)))&&((((b6 lj zn yd gj ji 0x8638a3 8 [] Sg eb)&&(b6 li 1076400264 10737689155 ms gl 0x865862965 10 [] Sh eb))&&(b6 ft ip il fg 32 34 13 [ff] Si eb))&&(b6 kg 2658432 270912 ic 32 33 6 [] Sj eg)))&&((((b6 rq 2658440 270915 gj 32 32 7 [] Sk eg)&&(b6 tm 3706892 286723 gb jb 0x238e3 8 [] Sl eh))&&(b6 ga og nk fl ik 0x258628a2965 10 [] Sm eh))&&(b6 fs ka jq fp 32 33 12 [] Sn ef)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u5:(((((((b6 fw nf nj fq 32 32 10 [] Sp eg)&&(b6 fs ka jq fp 32 33 12 [fd] Sq em))&&(b6 fs ka jq fp 32 33 12 [fh,fd] Sr ee))&&(b6 fs ka jq fp 32 33 12 [fm,fh,fd] Ss er))&&((((b6 fs ka jq fp 32 34 12 [4032,fm,fh,fd] Su ed)&&(b6 ni pp ad0 gj jb 0x238e2 8 [] Sv eg))&&(b6 gu zb wu fl 32 32 9 [] Sw ef))&&(b6 gu zb wu fl 32 32 9 [fd] Sx em)))&&((((b6 gu zb wu fl 32 32 9 [4032,fh,fd] Sy ed)&&(b6 ni pp ad0 gj jb vp 7 [] Sz dr))&&(b6 gp ue te fl 32 32 9 [] Tb et))&&(b6 gp ue te fl 32 32 9 [fb] Tc ed)))&&((((b6 gp ue te fl 32 33 9 [fc,fb] Td ex)&&(b6 gp ue te fl 32 33 9 [fe,fc,fb] Te dt))&&(b6 mf 2134056 8784449 gb 2080 2273 7 [] Tg dq))&&(b6 fy ow pc fq gl 0x8618e4921 9 [] Th ef)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u6:(((((((b6 vi 3702796 24578 jz 0 0 4 [] Ti eg)&&(b6 ft ip il fg 32 32 13 [fi,ff] To du))&&(b6 ft ip il fg 32 34 13 [fb,ff] Tp ec))&&(b6 ft ip il fg 32 32 13 [fi,fb,ff] Tq dk))&&((((b6 gk ol nx fo 32 33 10 [] Tr eb)&&(b6 gk ol nx fo 32 32 10 [fi] Ts du))&&(b6 mh zp 6442713408 ic 32 33 6 [] Tt ec))&&(b6 oi 1159200896 6476267840 gj ji 0x8638a3 8 [] Tu ec)))&&((((b6 gk ol nx fo 32 33 10 [fb] Tv ec)&&(b6 gk ol nx fo 32 32 10 [fi,fb] Tw dk))&&(b6 gk ol nx fo 2080 2080 10 [fc,fb] Tx dl))&&(b6 nt tw ya fl gm 0x8628a28a4924 9 [] Ty dh)))&&((((b6 gk ol nx fo 2080 2081 10 [fe,fc,fb] Tz dh)&&(b6 zd 1075318788 6442737667 gb gn 0x228a2820 6 [] Ua a8))&&(b6 nt tw ya fl ik 0x218629208a2 8 [] Ub a8))&&(b6 gk ol nx fo 32 32 10 [fi,fk,fe,fc,fb] Ud a8)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((b6 fu kj jx fv 32 33 10 [] Ue eb)&&(b6 fu kj jx fv 32 32 10 [fi] Uf du))&&(b6 zk 3182592 8801088 ks 32 33 6 [] Ug dj))&&(b6 fu kj jx fv gl 0x9628a38e5 10 [fb] Uh ec))&&((((b6 fu kj jx fv 32 32 10 [fi,fb] Ui dk)&&(b6 fu kj jx fv 32 32 10 [fc,fb] Uk eo))&&(b6 fu kj jx fv 32 32 10 [fi,fc,fb] Ul dl))&&(b6 fu kj jx fv gn 0x228e3962 10 [fe,fc,fb] Um dp)))&&((((b6 fu kj jx fv 32 32 10 [fi,fe,fc,fb] Un dx)&&(b6 fu kj jx fv 32 33 10 [fd,fi,fe,fc,fb] Uo dr))&&(b6 fu kj jx fv 32 32 10 [fh,fd,fi,fe,fc,fb] Up dj))&&(b6 fu kj jx fv 32 33 10 [fm,fh,fd,fi,fe,fc,fb] Uq di)))&&((((b6 fu kj jx fv 32 33 10 [63,fm,fh,fd,fi,fe,fc,fb] Ur dh)&&(b6 gc ob mx fq jb 0x238e1 8 [] Us dj))&&(b6 gc ob mx fq 2080 2145 8 [fm] Ut dp))&&(b6 tm 3706892 286723 gb 32 32 6 [] Uu a8)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma B4:(((((b6 3461133 3182604 278529 jz 32 32 4 [] Uv a8)&&(b6 sp 1076924428 12885180417 gb gn 0x22822860 6 [] Uw a8))&&((b6 gc ob mx fq jp 0x8618628a48a28a3 8 [fm,fi] Ux a8)&&((b6 sy 335609892 537018384 ic 0 0 5 [] Uy a8)&&(b6 s8 ac0 134234128 jz 0 0 5 [] Uz a8))))&&((b6 oc ab9 aa9 fl gn 0x208628a2 8 [] Va di)&&((b6 ab8 ac0 167796754 gj 32 32 6 [] Vb a8)&&(b6 oc ab9 aa9 fl jy 0x218a28a28638a2 8 [63] Vc a8))))&&((b6 tn 3702924 25346 gb jb 0x208a2 7 [] Ve dl)&&((b6 km vj 8547074 fq jp 0x8618a4924922924 9 [] Vf dl)&&(b6 tk 3707020 287555 fq gm 0x8249218a48e3 9 [] Vh dl))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((b6 jr 85463076 ab7 fl jy 0x228a4924924920 9 [] Vi dh)&&(b6 ft ip il fg gm 0x8229249248a2 13 [fc,fb,ff] Vk dl))&&(b6 ij ts sl iz 32 33 12 [] Vl eb))&&(b6 ij ts sl iz 32 33 12 [fb] Vm ec))&&((((b6 ij ts sl iz 32 33 12 [fc,fb] Vn eo)&&(b6 kd 1076400136 10737688579 gj 32 32 8 [] Vo el))&&(b6 gc ob mx fq gn 0x22863963 10 [] Vp el))&&(b6 jv 83890212 537018369 ic ji wh 7 [] Vq dt)))&&((((b6 ab3 84938788 545669121 gj 32 32 8 [] Vr dt)&&(b6 gc ob mx fq ik 0x259628638e5 10 [fi] Vs ej))&&(b6 lz 19435528 168042499 gj gn zv 8 [] Vt dq))&&(b6 gc ob mx fq gm 0x9618e38a5965 10 [fh,fi] Vu dq)))&&((((b6 sk 1077448844 15032673091 fo ik 0x208a38a19a6 11 [] Vx dh)&&(b6 ij ts sl iz 32 32 12 [fe,fc,fb] Vy el))&&(b6 ft ip il fg 32 32 13 [fe,fc,fb,ff] Wa dp))&&(b6 io we vl fv 32 32 11 [] Wb eh)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((b6 io we vl fv 32 32 11 [fb] Wc ee)&&(b6 gp ue te fl ji 0x862862 10 [] Wd dy))&&(b6 io we vl fv 32 32 11 [fc,fb] We en))&&(b6 ga og nk fl ji 0x8a18a2 10 [] Wf dq))&&((((b6 io we vl fv 32 32 11 [fe,fc,fb] Wg dq)&&(b6 js zi xa ms 32 32 9 [] Wh dq))&&(b6 js zi xa ms gn 0x248618a4 9 [fk] Wi eh))&&(b6 js zi xa ms 32 32 9 [fk,fb] Wj en)))&&((((b6 ft ip il fg 32 33 13 [fi,fe,fc,fb,ff] Wm dx)&&(b6 ft ip il fg 32 33 13 [fd,fi,fe,fc,fb,ff] Wn dj))&&(b6 fs ka jq fp 32 33 12 [fe,fc,fb,ff] Wo dy))&&(b6 ft ip il fg 32 32 13 [fm,fd,fi,fe,fc,fb,ff] Wq dm)))&&((((b6 fs ka jq fp 32 33 12 [fe,fb,ff] Wr dt)&&(b6 ie ad8 ad5 fl 32 32 9 [] Ws dz))&&(b6 ie ad8 ad5 fl 32 32 9 [fe,ff] Wt et))&&(b6 ft ip il fg 32 32 13 [4032,fm,fd,fi,fe,fc,fb,ff] Ww di)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((b6 pt ow 50105311234 fx 32 32 10 [] Wx di)&&(b6 ft ip il fg gm 0x8a38e2925965 13 [63,4032,fm,fd,fi,fe,fc,fb,ff] Wy dr))&&(b6 ft ip il fg 32 33 13 [63,4032,fm,fh,fd,fi,fe,fc,fb,ff] Wz dh))&&(b6 fz mn lm fo 32 33 10 [] Xa er))&&((((b6 fz mn lm fo 32 32 10 [4032] Xb dk)&&(b6 fz mn lm fo 2080 2081 10 [] Xc dl))&&(b6 wn 32936 704784898 ks 32 32 6 [] Xd dj))&&(b6 fz mn lm fo 32 32 10 [4032,fm,fd,fe,fc,fb,ff] Xg dr)))&&((((b6 fz mn lm fo 32 32 10 [4032,fm,fh,fd,fe,fc,fb,ff] Xh di)&&(b6 mf 2134056 8784449 gb 32 32 5 [] Xi a8))&&(b6 ia pp vd gf 2080 2080 7 [] Xj dn))&&(b6 ia pp vd gf 0 0 7 [ff] Xk a8)))&&((((b6 my tv 13019136832 gb 32 32 5 [] Xn a8)&&(b6 xw 18257383436 15036866579 fv 32 31 10 [] Xp ei))&&(b6 xe 18609180716 47928725329 po 32 32 13 [] Xr ev))&&(b6 wc 1052708 8800577 ks 32 32 7 [] Mn dt)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L1:((((b6 kb 1577124 8808771 gf gl 0x8a28a5922 10 [] Mo dt)&&((b6 ad2 16814088 134218305 ox 32 32 5 [] Mr dq)&&(b6 ma 83890308 33579331 gb jb 0x22862 7 [] Ms ek)))&&((b6 ja wf ve fx 32 32 11 [fm,fd] Mv dy)&&(b6 rs 83890340 570583363 gf jb yx 10 [] Mw dt)))&&((b6 ja wf ve fx 32 32 11 [4032,fm,fd] Mx dt)&&(b6 ps 1077448748 49400930307 fo 32 32 11 [] Mz dh)))=AB:=by decide +kernel
lemma s0:d6 kg 5:=n5 (U (J qc)) a9 (J (J t1))
lemma s1:d6 im 5:=f3 (a6 (U (J qd)) (b7 s0))
lemma i7:d6 jc 5:=f3 (a6 (O (J qd)) (b7 s1))
lemma z4:d6 va 3:=n5 (O (J qc)) a9 (H (J t1))
lemma Y2:d6 s5 3:=f3 (a6 (U (H qd)) (b7 z4))
lemma Cw:d6 sn 3:=f3 (a6 (O (H qd)) (b7 Y2))
lemma R8:d6 tq 4:=n5 (U (H qc)) a9 (I (J t1))
lemma R9:d6 nv 6:=n5 (O (H qc)) (F i7 (F Cw (F (f3 (a6 (U (I qd)) (b7 R8))) a9))) (G (J t1))
lemma q1:d6 jl 6:=f3 (a6 (O (I qd)) (b7 R9))
lemma fM:d6 rc 6:=f3 (a6 (U (G qd)) (b7 q1))
lemma Cn:d6 nn 6:=f3 (a6 (O (G qd)) (b7 q1))
lemma fN:d6 pw 6:=f3 (a6 (U (J qe)) (b7 q1))
lemma It:d6 uo 6:=f3 (a6 (O (J qe)) (b7 q1))
lemma fP:d6 xo 3:=f3 (a6 (U (H qe)) (b7 Cw))
lemma F7:d6 s6 4:=f3 (a6 (O (H qe)) (b7 R8))
lemma fQ:d6 170601 4:=f3 (a6 (U (I qe)) (b7 F7))
lemma fR:d6 10918464 3:=f3 (a6 (U (G qe)) (b7 z4))
lemma fS:V mf dm 6:=f8 (c9 (J vY) (J (J wU))) (F (d7 4093 fQ) (F (d7 4093 (f3 (a6 (O (I qe)) (b7 z4)))) (F (d7 4093 fR) a9))) (J (H t1))
lemma fT:d6 oz 5:=f3 (a6 (O (J qf)) (b7 s0))
lemma R6:d6 910 3:=n5 (O (I qc)) a9 (I (H t1))
lemma Iu:d6 ug 3:=f3 (a6 (U (H qf)) (b7 R6))
lemma B9:d6 jh 3:=f3 (a6 (O (H qf)) (b7 Iu))
lemma C0:d6 gg 5:=n5 (c9 (U q1O) (H (J wU))) (F B9 a9) (G (H t1))
lemma y8:d6 np 5:=f3 (a6 (U (I qf)) (b7 C0))
lemma I7:d6 oo 5:=f3 (a6 (O (I qf)) (b7 y8))
lemma I8:d6 ro 5:=f3 (a6 (U (G qf)) (b7 I7))
lemma fU:d6 11717376 3:=f3 (a6 (O (G qf)) (b7 z4))
lemma D7:V lc di 4:=f8 (O (G qc)) a9 (H (I t1))
lemma y9:V kf dh 4:=a6 (U (J qg)) D7
lemma Co:V oa dn 4:=a6 (O (J qg)) y9
lemma M2:d6 ph 4:=f3 (a6 (U (H qg)) (b7 F7))
lemma Iv:d6 wo 3:=f3 (a6 (O (H qg)) (b7 Y2))
lemma Iw:V pa dl 6:=f8 (U (J qh)) (F (d7 3967 M2) (F (d7 3967 Y2) (F (d7 3967 Iv) a9))) (I (I t1))
lemma Cp:V nz dn 6:=a6 (U (I qg)) Iw
lemma Ix:d6 sh 4:=f3 (a6 (O (I qg)) (b7 F7))
lemma X8:V km dn 8:=f8 (c9 (O q1O) (I (J wU))) (F (d7 2047 fT) (F (d7 2047 I8) (F (d7 2047 (n5 (U (G qc)) (F fU a9) (J (I t1)))) (F (d7 2047 q1) (F Co (F Cp (F (d7 2047 Ix) a9))))))) (G (I t1))
set_option maxHeartbeats 0 in
lemma q8e:b6 nm vj xk fx gn 0x208a58a2 9 [] eV dn=AB:=by decide +kernel
lemma fV:V nm dn 9:=f8 (O (J qh)) (F (d7 2047 fM) (F (d7 2047 fN) (F (d7 2047 fP) (F (a6 (U (J qf)) (f8 (U (I qc)) (F (a6 (O (G qe)) fS) a9) (H (H t1)))) (F X8 a9))))) q8e
lemma D8:V kl dh 4:=f8 (U (H qh)) a9 (J (G t1))
lemma C1:V oy dh 4:=a6 (U (G qg)) D8
lemma F8:V rp di 4:=a6 (O (G qg)) C1
lemma o2:V ii dh 4:=f8 (O (H qh)) a9 (H (G t1))
lemma w4:V lh di 4:=a6 (U (J qi)) o2
lemma fW:V oh di 4:=a6 (O (J qi)) w4
lemma M3:V ov di 6:=f8 (U (I qh)) (F F8 (F D7 (F fW a9))) (I (G t1))
lemma M4:V rj di 7:=f8 (O (I qh)) (F M3 a9) (G (G t1))
lemma Iy:V me dh 7:=a6 (U (H qi)) M4
lemma o8:V mw dh 4:=f8 (U (G qh)) a9 (H (J t4))
lemma m7:V lu di 4:=a6 (U (I qi)) o8
lemma fX:V s7 dm 4:=a6 (O (I qi)) m7
lemma fY:V yb dm 4:=a6 (O (G qi)) m7
lemma u7:V ix dh 4:=a6 (U (J qj)) o8
lemma z3:V gg dh 6:=f8 (c9 (U q1O) (J (H wU))) (F u7 (F (d7 4031 B9) a9)) (I (J t4))
lemma F9:V iw dh 6:=a6 (O (J qj)) z3
lemma I9:V np dm 6:=a6 (U (H qj)) F9
lemma fZ:V mb dm 6:=a6 (U (I qj)) I9
lemma Cq:V ma dm 8:=f8 (O (G qh)) (F (a6 (O (H qi)) o8) (F fX (F (a6 (U (G qi)) m7) (F fY (F (a6 (O (H qj)) I9) (F fZ a9)))))) (G (J t4))
lemma Cr:V mu dh 8:=a6 (O (I qj)) Cq
lemma gA:V ui dl 8:=a6 (U (G qj)) Cr
lemma J0:d6 ua 5:=f3 (a6 (O (G qj)) (b7 y8))
lemma Iz:d6 ny 6:=f3 (a6 (U (J qk)) (b7 R9))
lemma Cs:d6 me 6:=f3 (a6 (O (J qk)) (b7 Iz))
lemma Ja:V mw dk 4:=a6 (U (H qk)) o8
lemma Jb:V lh dk 4:=a6 (O (H qk)) D7
lemma R7:d6 ke 5:=f3 (a6 (O (I qk)) (b7 y8))
lemma G0:V jt dh 4:=a6 (U (G qk)) o2
lemma M5:d6 gi 8:=f3 (j6 (e5 fk yX (e6 (c9 (I vY) (G (J wU))) (F Iy a9) (J (J t4))) (d9 (U (J yK)) (e5 fe xS (e6 (c9 (I vY) (H (H wU))) (F gA a9) (J (H t4))) (d9 (U (G q8i)) (e5 fc xT (e6 (c9 (I vY) (I (H wU))) (F (d7 3839 J0) (F (d7 3839 R6) (F (d7 3839 Cs) (F Ja (F Jb (F (a6 (U (I qk)) u7) a9)))))) (H (H t4))) (d9 (U (I q8i)) (e5 fb yA (e6 (c9 (I vY) (G (H wU))) (F (d7 3583 y8) (F (d7 3583 J0) (F (d7 3583 R7) (F (d7 3583 Cs) (F (a6 (O (G qk)) G0) (F (a6 (U (J q8i)) u7) a9)))))) (I (H t4))) (d9 (U (H q8i)) (e6 (c9 (I vY) (J (I wU))) (F (b7 y8) (F (b7 R9) (F (b7 J0) (F (b7 R7) (F (b7 Cs) a9))))) (G (H t4))))))))))))
lemma Jc:d6 um 8:=f3 (a6 (O (J yK)) (b7 M5))
lemma Jd:V ur dn 4:=a6 (U (H yK)) m7
lemma Je:d6 oq 5:=f3 (a6 (O (H yK)) (b7 s0))
lemma Ct:d6 nq 5:=f3 (a6 (U (I yK)) (b7 s1))
lemma gB:d6 xr 8:=f3 (a6 (O (I yK)) (b7 M5))
lemma w8:V oj dv 7:=f8 (U (J ql)) a9 (J (I t4))
lemma gC:V ze ec 7:=a6 (U (G yK)) w8
lemma gD:V mt dp 9:=j6 (e5 fc (O (G yK)) (e6 (O (J ql)) (F gC a9) (H (I t4))) (d9 (U (J q1P)) (e6 (U (H ql)) (F (d7 4063 Jc) a9) (I (I t4)))))
lemma Xu:V yc eb 7:=a6 (O (H q1P)) w8
lemma Ay:V pk dj 4:=a6 (U (I q1P)) G0
lemma P6:V lh dh 4:=a6 (O (I q1P)) y9
lemma D5:V jj dq 7:=f8 (O (H ql)) (F (b8 wB Ay) (F (b8 vQ P6) (F (b8 vQ o2) a9))) (H (G t4))
lemma Xv:V jj ek 7:=a6 (U (J qm)) D5
lemma V8:V ju dh 4:=a6 (O (J qm)) G0
lemma F4:V lp dh 4:=a6 (U (H qm)) o2
lemma Xw:V rt dh 4:=a6 (O (H qm)) y9
lemma Xx:V pf dh 4:=a6 (U (I qm)) o2
lemma F5:V ki dh 6:=a6 (O (I qm)) M3
lemma L2:V im dh 6:=a6 (U (G qm)) F5
lemma P7:V jc dh 6:=a6 (O (G qm)) L2
lemma Xy:V mz dh 6:=a6 (U (J q8u)) F5
lemma Az:V rh dh 5:=f8 (U (I ql)) a9 (J (J t5))
lemma Gm:V gh dh 8:=j6 (e5 fm q10 (e6 (c9 (O yL) (G (I wU))) (F D5 a9) (I (G t4))) (d9 q1N (e5 fd (O (J q8u)) (e6 (c9 (O yL) (J (G wU))) (F Xv a9) (G (G t4))) (d9 (U (H q8u)) (e6 (c9 (O yL) (H (G wU))) (F o2 (F V8 (F F4 (F Xw (F P6 (F Xx (F P7 (F Xy (F Az a9))))))))) (H (J t5)))))))
lemma Ba:V ko di 8:=a6 (O (I q8u)) Gm
lemma Xz:V ju dp 4:=a6 (U (H qn)) y9
lemma Gn:V vx dp 4:=a6 (O (H qn)) m7
lemma B5:V kr dh 4:=a6 (U (I qn)) y9
lemma Ya:V pf dp 4:=a6 (O (I qn)) B5
lemma L4:V gh dp 7:=f8 (c9 (O yL) (J (J wW))) (F (d7 4063 i7) (F Ya (F Xz a9))) (H (H t5))
lemma Yb:d6 rf 8:=f3 (a6 (U (G qn)) (b7 M5))
lemma Yc:d6 nl 5:=f3 (a6 (O (G qn)) (b7 y8))
set_option maxHeartbeats 0 in
lemma tJ:b6 gx sg rg fx jy 0x24862925965961 10 [fk,fe,fc,fb] Oe dp=AB:=by decide +kernel
lemma Yd:V gx dp 10:=j6 (e5 fb (O (I q8k)) (e6 (c9 q1Q (H (I wU))) (F Xu a9) (G (I t4))) (d9 wN (e5 fc (O (G yK)) (e6 (c9 q1Q (I (I wU))) (F gC a9) (J (G t4))) (d9 wT (e5 fk (U (H q8k)) (e6 (c9 q1Q (I (G wU))) (F (b8 xU (a6 (U (G q8u)) (f8 (O (I ql)) (F Ba a9) (I (J t5))))) a9) (G (J t5))) (d9 (O (H q8k)) (e5 fe (U (J q8k)) (e6 (c9 q1Q (G (G wU))) (F (a6 (U (J qn)) w8) a9) (J (H t5))) (d9 (O (J q8k)) (e6 (c9 q1Q (H (J wW))) (F (d7 4063 M5) (F (a6 (O (J qn)) m7) (F Xz (F Gn (F Ya (F (d7 4063 R7) (F L4 (F (d7 4063 Yb) (F (d7 4063 Yc) a9))))))))) tJ)))))))))
lemma Ye:V ja dn 10:=a6 (O (G q8k)) Yd
lemma P8:V xb di 4:=a6 (U (J qo)) m7
lemma Yf:V 24966 di 4:=a6 (O (J qo)) P8
lemma Yg:V 95703 di 6:=f8 (U (G ql)) (F Yf (F m7 (F (a6 (U (H qo)) P8) a9))) (I (H t5))
lemma Yh:d6 py 3:=f3 (a6 (O (I qo)) (b7 R6))
lemma Yi:d6 rd 3:=f3 (a6 (U (G qo)) (b7 R6))
set_option maxHeartbeats 0 in
lemma tK:b6 xi 1157664940 50096925507 uw mg 0x9e79248218629659a2 11 [] Og dn=AB:=by decide +kernel
lemma V9:V kn dp 6:=a6 (U (J q8B)) z3
lemma Yj:V uq ea 7:=f8 (U (J qp)) (F (b8 yB Jd) a9) (G (H t5))
lemma Go:d6 uj 6:=f3 (a6 (U (H q8B)) (b7 q1))
lemma Bb:V mv dp 6:=a6 (U (I q8B)) z3
lemma Gp:d6 ul 6:=f3 (a6 (O (I q8B)) (b7 q1))
lemma Bc:V mj dn 6:=a6 (U (G q8B)) Iw
set_option maxHeartbeats 0 in
lemma tL:b6 xg 1161334784 50105573376 fx gn 0x228a28a2 9 [] Om ea=AB:=by decide +kernel
lemma Yk:V os ea 6:=f8 (U (J qq)) (F (d7 2015 Yi) a9) (I (G t5))
set_option maxHeartbeats 0 in
lemma tM:b6 pv 1076924460 47253438465 fq gn 0x258e28a2 9 [] Oq ea=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tN:b6 pu 1160773676 47924379649 fq ji 0x8a38a2 9 [] Os ea=AB:=by decide +kernel
abbrev tA:=m6 ft ip Ot ea
abbrev tD:=V0 ft ip il fg jd
abbrev Gh:=o4 fg jd zr 13 [] ft tA
abbrev Gf:=Gh.flatMap (fun s=>v4 ft fg jd 12 (AB,s))
abbrev Fs:=U6 ft ip il fg jd 12
set_option maxHeartbeats 0 in
lemma nC:(Gf.take 9).all (Fs)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nE:(Gf.drop 9).all (Fs)=AB:=by decide +kernel
lemma oL:Gf.all (Fs)=AB:=M6 nC nE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:Gh.all (tD 13)=AB:=Y6 ft ip il fg jd 10 Gh (by decide +kernel) oL
lemma W0:d6 si 5:=f3 (a6 (O (G q8B)) (b7 C0))
lemma Yl:V ri dw 8:=a6 (U (J yC)) (f8 (O (H qq)) (F w8 a9) (G (G t5)))
set_option maxHeartbeats 0 in
lemma tP:b6 jr 85463076 ab7 fl gl 0x9258a2864 10 [] Ow dw=AB:=by decide +kernel
lemma W1:V jr dw 10:=f8 (O (I qq)) (F (d7 2039 W0) (F Yl (F (a6 (O (J yC)) w8) (F (b8 (O (I yC)) (a6 (U (H yC)) M4)) (F (b8 (O (I yC)) (a6 (O (H yC)) m7)) (F (b8 (O (I yC)) (a6 (U (I yC)) (f8 (U (I qq)) (F w4 a9) (J (J t6))))) a9)))))) tP
lemma Ym:V gu ew 10:=a6 (U (G yC)) W1
lemma B6:d6 iw 5:=f3 (a6 (U (J zD)) (b7 C0))
lemma Gq:d6 wy 5:=f3 (a6 (O (J zD)) (b7 B6))
lemma I4:V md dj 4:=a6 (U (H zD)) w4
lemma Yn:V 37449 dq 3:=f8 (U (G qq)) a9 (J (H t6))
lemma W2:V uh dj 4:=a6 (O (H zD)) u7
lemma Bd:V kg dj 6:=a6 (U (I zD)) M3
lemma Be:V yb dj 4:=a6 (O (I zD)) o8
lemma Gr:V ug dj 4:=a6 (U (G zD)) C1
lemma Bf:V rq dq 8:=f8 (O (G qq)) (F (b8 wB I4) (F Yn (F (b8 wB W2) (F (b8 wB Bd) (F (b8 wB Be) (F (b8 wB Gr) a9)))))) (H (H t6))
lemma W3:V rr di 5:=f8 (O (J qr)) a9 (G (H t6))
lemma Yo:V ac1 dr 5:=a6 (U (H xW)) W3
lemma W4:V kp dr 8:=a6 (O (H xW)) Ba
set_option maxHeartbeats 0 in
lemma tQ:b6 mm 70287404 ab0 gb 32 33 7 [] Pe di=AB:=by decide +kernel
lemma Bg:V mm di 7:=f8 (U (H qr)) (F W3 a9) tQ
lemma Gs:V ww dr 7:=a6 (U (I xW)) Bg
lemma Yp:V md dl 4:=a6 (U (G xW)) y9
set_option maxHeartbeats 0 in
lemma tR:b6 ga og nk fl jp 0x9658a1925861924 10 [] Pf ep=AB:=by decide +kernel
lemma Yq:V ga ep 10:=f8 (c9 wE (I (H wW))) (F (d7 3959 B6) (F (d7 3959 Gq) (F (a6 (O (G zD)) Bf) (F (a6 (U (J xW)) Bf) (F (a6 (O (J xW)) (f8 (U (J qr)) a9 (I (H t6)))) (F (b8 q12 Yo) (F (b8 q12 W4) (F (b8 q12 Gs) (F (b8 (U (J yM)) (a6 (O (I xW)) B5)) (F (b8 (U (J yM)) Yp) a9)))))))))) tR
lemma Yr:V ib dz 10:=a6 (O (J yM)) Yq
lemma Gt:V la dj 6:=a6 (O (H yM)) I9
lemma P9:V la dh 6:=a6 (U (I yM)) F9
lemma Ys:V wd di 4:=a6 (U (G yM)) m7
lemma Yt:V tj di 5:=f8 (O (I qr)) (F Ys a9) (G (I t6))
lemma Yu:V tj dj 5:=a6 (O (G yM)) Yt
set_option maxHeartbeats 0 in
lemma tS:b6 kb 1577124 8808771 gf gl 0x9228e28e2 10 [] Pk dv=AB:=by decide +kernel
lemma Gu:V kb dv 10:=f8 (U (G qr)) (F w8 (F (d7 2043 q1) (F (a6 (U (H yM)) w8) (F (b8 wL Gt) (F (b8 wL (a6 (O (I yM)) (f8 (U (I qr)) (F P9 a9) (I (I t6))))) (F (b8 wL Yu) a9)))))) tS
lemma Yv:V ly dn 4:=a6 (O (H zY)) B5
lemma Yw:V 9175075 dn 4:=a6 (U (I zY)) o8
lemma Yx:V mq eh 7:=a6 (U (G zY)) D5
lemma Gv:V jw dl 8:=a6 (O (G zY)) Cq
lemma Yy:V mq dq 7:=a6 (O (J yN)) D5
lemma I5:d6 mb 5:=f3 (a6 (U (H yN)) (b7 B6))
lemma Gw:d6 rx 5:=f3 (a6 (O (H yN)) (b7 s0))
lemma Bh:d6 ki 5:=f3 (a6 (U (I yN)) (b7 Gw))
lemma L5:V kf dj 4:=a6 (O (I yN)) w4
lemma Q0:V kc dj 4:=a6 (U (G yN)) D7
lemma Q1:V na dj 4:=a6 (O (G yN)) D7
lemma Yz:V tc dj 4:=a6 (U (J wK)) m7
lemma Za:V vm dj 4:=a6 (O (J wK)) m7
lemma tT:b6 fw nf nj fq mi 0x229249249249238e2 9 [fk,fe,fb] Pp dj=AB:=by decide +kernel
lemma Bi:V fw dj 9:=j6 (e5 fb q13 (e6 (c9 wF (H (I wW))) (F Yx a9) (H (G t6))) (d9 wN (e5 fe q14 (e6 (c9 wF (I (I wW))) (F (b8 (U (J yN)) Gv) a9) (I (G t6))) (d9 (O (I wK)) (e5 fk q15 (e6 (c9 wF (G (I wW))) (F Yy a9) (G (G t6))) (d9 (O (H wK)) (e6 (c9 wF (J (G wW))) (F Gt (F (d7 4091 I5) (F (d7 4091 Bh) (F I4 (F L5 (F Ay (F Q0 (F Q1 (F Yz (F Za (F Bd a9))))))))))) tT)))))))
lemma Zb:V fw dr 9:=f8 (c9 wF (H (G wW))) (F W4 a9) (J (J t7))
lemma Zc:V vm dr 4:=a6 (O (H wQ)) m7
lemma Gx:V uc dy 7:=a6 (O (G wQ)) w8
lemma Bj:V uc dt 7:=a6 (U (J yJ)) w8
lemma Zd:V zh dp 4:=a6 (O (J yJ)) u7
lemma W5:V jh dp 4:=a6 (O (H yJ)) D8
lemma Ze:V gg el 7:=f8 (c9 (U q1O) (H (J wX))) (F (b8 (U (I yJ)) Zd) (F (b8 xU u7) (F (b8 xU (a6 (U (H yJ)) D8)) (F (b8 (U (I yJ)) W5) a9)))) (J (H t7))
lemma L7:V iw dq 7:=a6 (O (I yJ)) Ze
lemma Bk:V jn dh 8:=j6 (e5 fh (O (H wY)) (e6 (c9 yY (I (G wW))) (F (b8 q8z F9) (F (b8 q16 Zc) (F (b8 q8z P9) (F (b8 q16 (a6 (U (I wQ)) u7)) a9)))) (H (J t7))) (d9 q17 (e5 4032 (O (J wY)) (e6 (c9 yY (G (G wW))) (F Gx a9) (I (J t7))) (d9 (U (H wY)) (e5 63 (O (G yJ)) (e6 (c9 yY (J (J wX))) (F Bj a9) (G (J t7))) (d9 (U (J wY)) (e5 fm q10 (e6 (c9 yY (I (J wX))) (F L7 a9) (H (H t7))) (d9 (U (G yJ)) (e6 (c9 yY (G (J wX))) (F F9 (F P9 a9)) (I (H t7)))))))))))
lemma L9:V ui dm 8:=a6 (O (I wY)) Bk
lemma Bl:V jw dm 8:=a6 (U (G wY)) L9
lemma Zf:V fw dm 9:=f8 (c9 wF (J (H wX))) (F Bl a9) (G (H t7))
lemma W6:V kc dk 4:=a6 (U (J qs)) o2
lemma Zg:V ta dk 4:=a6 (O (J qs)) P8
lemma Zh:V ry dk 4:=a6 (O (H qs)) o2
lemma Gy:V od dk 4:=a6 (U (I qs)) o2
lemma W7:d6 lk 5:=f3 (a6 (O (I qs)) (b7 s1))
lemma Bm:d6 lj 7:=n5 (O (G qr)) (F s0 (F W7 (F R7 (F (f3 (a6 (U (G qs)) (b7 C0))) a9)))) (J (I t7))
lemma Q2:d6 rv 7:=f3 (a6 (O (G qs)) (b7 Bm))
lemma Gz:d6 jj 5:=n5 (U (J qt)) a9 (H (I t7))
lemma Ha:d6 mq 5:=f3 (a6 (U (J q8g)) (b7 Gz))
lemma Bn:d6 tb 6:=n5 (O (J qt)) (F Ha a9) (I (I t7))
set_option maxHeartbeats 0 in
lemma tU:b6 fw nf nj fq gm 0x8a3864924924 9 [4032,fm,fh,fd] Qb dk=AB:=by decide +kernel
lemma Bo:V fw dk 9:=j6 (e5 fd (O xO) (j4 [] (b8 (U (J wQ)) (a6 (O (G wK)) Bi))) (d9 q8A (e5 fh (O xP) (j4 [fd] (b8 q18 Zb)) (d9 q1J (e5 fm (O zZ) (j4 [fh,fd] (b8 (U (H wQ)) Bi)) (d9 q1K (e5 4032 q11 (j4 [fm,fh,fd] (b8 (O (G wY)) Zf)) (d9 (U zZ) (e6 (c9 wF (H (H wX))) (F W6 (F Zg (F (a6 (U (H qs)) B5) (F Zh (F Gy (F (d7 3839 Q2) (F (d7 3839 I5) (F (d7 3839 Bn) a9)))))))) tU)))))))))
lemma Zi:V fw du 9:=a6 (O (J q1L)) Bo
lemma Hb:V na dl 4:=a6 (U (H q1L)) o2
lemma Zj:V kg dl 6:=a6 (U (I q1L)) F5
lemma Hc:V fw dl 9:=f8 (c9 wF (I (H wX))) (F Hb (F (a6 (O (H q1L)) w4) (F Zj (F (a6 (O (I q1L)) F5) (F Gv (F (a6 (U (G q1L)) L4) a9)))))) (G (I t7))
lemma W8:V kq di 7:=f8 (U (H qt)) (F Yf (F (d7 4094 J0) (F (d7 4094 M2) (F (a6 (U (J qu)) P8) a9)))) (J (G t7))
lemma Q3:V jw dh 7:=a6 (O (J qu)) W8
lemma Zk:V ad1 dh 4:=a6 (U (H qu)) G0
lemma Hd:V ry dh 4:=a6 (U (I qu)) o2
lemma He:V md dh 4:=a6 (O (I qu)) B5
lemma Zl:V pl dh 6:=a6 (U (G qu)) F5
lemma Hf:V kp dh 8:=f8 (O (H qt)) (F Zk (F y9 (F (a6 (O (H qu)) B5) (F Hd (F B5 (F He (F Zl (F F5 a9)))))))) (H (G t7))
lemma Zm:d6 ac5 7:=f3 (a6 (O (G qu)) (b7 Q2))
lemma Q4:d6 la 5:=f3 (a6 (U (J yZ)) (b7 B6))
lemma Hg:d6 wx 4:=f3 (a6 (O (J yZ)) (b7 F7))
lemma Hh:d6 ru 5:=f3 (a6 (U (H yZ)) (b7 B6))
lemma Hi:d6 pl 5:=f3 (a6 (O (H yZ)) (b7 s0))
lemma Zn:d6 ac4 4:=f3 (a6 (U (I yZ)) (b7 F7))
lemma Zo:d6 3461952 4:=f3 (a6 (O (I yZ)) (b7 F7))
lemma Zp:d6 td 5:=f3 (a6 (U (G yZ)) (b7 y8))
set_option maxHeartbeats 0 in
lemma tV:b6 fw nf nj fq mg 0x8a39248638e39238e1 9 [4032,fm,fh,fk,fe,fc,fb] Qg a8=AB:=by decide +kernel
lemma Hj:d6 fw 9:=f3 (j6 (e5 fb yA (j4 [] Zi) (d9 wN (e5 fc xT (j4 [fb] Bo) (d9 wT (e5 fe xS (j4 [fc,fb] Hc) (d9 yD (e5 fk yX (j4 [fe,fc,fb] (f8 (c9 wF (G (H wX))) (F P9 (F (a6 (O (G q1L)) z3) (F Q3 (F Hf a9)))) (I (G t7)))) (d9 zA (e5 fh yE (j4 [fk,fe,fc,fb] Zb) (d9 (U (I q8l)) (e5 fm xV (j4 [fh,fk,fe,fc,fb] Bi) (d9 (U (H q8l)) (e5 4032 (O (G yZ)) (j4 [fm,fh,fk,fe,fc,fb] Zf) (d9 (U (J q8l)) (e6 (c9 wF (J (I wX))) (F (b7 Zm) (F (b7 Q4) (F (b7 Bh) (F (b7 Hg) (F (b7 Hh) (F (b7 Hi) (F (b7 Ha) (F (b7 Q2) (F (b7 Zn) (F (b7 Zo) (F (b7 Zp) (F (b7 Bn) a9)))))))))))) tV))))))))))))))))
lemma I6:d6 kb 8:=f3 (a6 (O (G q8l)) (b7 M5))
lemma W9:V gg dp 6:=a6 (O (H zE)) z3
lemma Zq:V ny dh 7:=a6 (U (I zE)) M4
lemma Zr:d6 mv 5:=f3 (a6 (U (G zE)) (b7 C0))
lemma Zs:d6 xq 4:=f3 (a6 (O (G zE)) (b7 R8))
lemma X0:d6 gv 8:=f3 (j6 (e5 fm xV (e6 (c9 (U yF) (H (I wX))) (F W2 (F I4 (F (a6 (U (J zE)) G0) (F (a6 (O (J zE)) o8) (F (d7 4091 Cn) a9))))) (J (J t8))) (d9 q1N (e5 63 yO (e6 (c9 (U yF) (I (I wX))) (F (a6 (U (H zE)) Iy) a9) (H (J t8))) (d9 (U (I wH)) (e5 fi zR (e6 (c9 (U yF) (G (I wX))) (F W9 (F Bb a9)) (I (J t8))) (d9 (U (H wH)) (e5 fh yE (e6 (c9 (U yF) (J (G wX))) (F (a6 (O (I zE)) Zq) a9) (G (J t8))) (d9 (U (J wH)) (e6 (c9 (U yF) (H (G wX))) (F (b7 C0) (F (b7 W7) (F (b7 Zr) (F (b7 Zs) (F (b7 Ct) a9))))) (J (H t8))))))))))))
lemma Bp:d6 ie 8:=f3 (a6 (O (I wH)) (b7 X0))
lemma Zt:V wz dm 8:=a6 (U (G wH)) L9
lemma Zu:V ie dm 9:=f8 (c9 (J vU) (G (G wX))) (F Zt a9) (I (H t8))
lemma Zv:V 11184810 dz 8:=a6 (U (J wR)) Bf
lemma Hk:d6 zm 6:=f3 (a6 (O (J wR)) (b7 q1))
set_option maxHeartbeats 0 in
lemma tW:b6 jm yu yr fo jp 0x965965924861863 10 [63,4032,fm,fh] Qu dn=AB:=by decide +kernel
lemma Zw:V jm dn 10:=j6 (e5 fh q19 (e6 (c9 (O yF) (I (G wX))) (F Yl a9) (H (H t8))) (d9 q17 (e5 4032 (U (J wZ)) (j4 [fh] (b8 (O (G wH)) (f8 (c9 (O yF) (J (J xA))) (F Zu (F (f8 (O (I qt)) (F L9 a9) (G (H t8))) a9)) (J (I t8))))) (d9 (U (H wY)) (e5 fm q1a (e6 (c9 (O yF) (H (J xA))) (F w8 a9) (H (I t8))) (d9 (O (G wR)) (e5 63 q1b (e6 (c9 (O yF) (G (J xA))) (F (f8 (c9 (O q1O) (I (J xA))) (F Zv a9) (I (I t8))) a9) (G (I t8))) (d9 (O (I wR)) (e6 (c9 (O yF) (J (H xA))) (F (d7 2047 Hk) (F (d7 2047 Bp) (F (d7 2047 I6) (F X8 (F (d7 2047 W0) (F (d7 2047 I8) (F Co (F Yw (F (a6 (U (H wR)) m7) (F (a6 (O (H wR)) o8) a9)))))))))) tW)))))))))
lemma Hl:V ln dq 8:=f8 (U (G qt)) (F D5 a9) (H (G t8))
lemma Zx:V ad6 ej 8:=f8 (O (G qt)) (F (b8 q8z P9) (F (b8 q8z y9) (F (b8 q8z He) (F (b8 q16 Zc) (F (b8 q8z C1) a9))))) (G (G t8))
lemma Zy:V mo ed 8:=a6 (U (I wZ)) Hl
lemma Zz:V ii dk 4:=a6 (O (I wZ)) o2
lemma X1:V mr dk 4:=a6 (U (G wZ)) o2
lemma Hm:V xc dk 5:=a6 (O (G wZ)) Az
set_option maxHeartbeats 0 in
lemma tX:b6 ga og nk fl ik 0x23924924924 9 [63,fm,fh,fd] Rb dk=AB:=by decide +kernel
lemma X2:V ga dk 9:=j6 (e5 fh (O xP) (j4 [] (b8 q18 (f8 (c9 wE (H (H xA))) (F W4 a9) (J (G t8))))) (d9 q17 (e5 fd (O xO) (e6 (c9 wE (I (H xA))) (F (a6 (U (H wZ)) Hl) a9) (I (G t8))) (d9 (U (H wI)) (e5 fm (O zZ) (e6 (c9 wE (G (H xA))) (F (a6 (O (H wZ)) Zx) a9) (J (J t9))) (d9 q1K (e5 63 (U qv) (e6 (c9 wE (J (I xA))) (F Zy a9) (H (J t9))) (d9 (O qv) (e6 (c9 wE (H (I xA))) (F Zh (F Ja (F Jb (F Zz (F X1 (F W6 (F Hm a9))))))) tX)))))))))
lemma aA:V ga du 9:=a6 (O (H wI)) X2
lemma Bq:V s3 dv 5:=f8 (U (J qw)) a9 (G (J t9))
lemma aB:V nh dw 5:=a6 (U (G wI)) Bq
set_option maxHeartbeats 0 in
lemma tY:b6 lw 87068672 679886848 gj 32 34 8 [] Re dw=AB:=by decide +kernel
lemma Hn:V lw dw 8:=f8 (O (J qw)) (F aB a9) tY
lemma aC:V lw dv 8:=a6 (O (G wI)) Hn
lemma aD:V wv di 4:=f8 (U (H qw)) a9 (H (H t9))
lemma Br:V ii dj 4:=a6 (O (J xX)) aD
lemma aE:V iw dj 6:=a6 (U (H xX)) F9
lemma Ho:d6 ln 6:=f3 (a6 (O (H xX)) (b7 Bn))
lemma Hp:d6 mo 6:=f3 (a6 (U (I xX)) (b7 Ho))
set_option maxHeartbeats 0 in
lemma tZ:b6 ga og nk fl ik 0x228a4924923 9 [fk,fe,fc,fb] Rh dj=AB:=by decide +kernel
lemma Bs:V ga dj 9:=j6 (e5 fb q13 (j4 [] (b8 (U q1R) aA)) (d9 wN (e5 fc (O (I xX)) (j4 [fb] (b8 (O q1R) X2)) (d9 wT (e5 fk q15 (e6 (c9 wE (I (I xA))) (F D5 a9) (I (J t9))) (d9 (O (H q8k)) (e5 fe q14 (e6 (c9 wE (G (I xA))) (F (a6 (U (J xX)) aC) a9) (J (H t9))) (d9 (O (J q8k)) (e6 (c9 wE (J (G xA))) (F (d7 4091 Bh) (F L5 (F Q0 (F Br (F I4 (F aE (F (d7 4091 Hp) a9))))))) tZ)))))))))
lemma Q5:d6 nh 4:=f3 (a6 (O (J yG)) (b7 F7))
lemma aG:d6 lw 6:=f3 (a6 (O (H yG)) (b7 Bn))
lemma Hq:d6 mm 5:=n5 (O (H qw)) (F Q5 a9) (H (I t9))
lemma Hr:d6 wp 5:=f3 (a6 (O (I yG)) (b7 C0))
set_option maxHeartbeats 0 in
lemma uA:b6 ib ud wq fl gm 0x8e38e18a3924 9 [63,fm,fh,fd] Rm dn=AB:=by decide +kernel
lemma aH:V ib dn 9:=j6 (e5 fd (U (G yG)) (j4 [] (b8 (O (G xX)) (a6 (U (G xX)) Bs))) (d9 q8A (e5 fh q19 (e6 (c9 q1c (H (G xA))) (F Hn a9) (I (H t9))) (d9 q1J (e5 fm q1a (e6 (c9 q1c (I (G xA))) (F aC a9) (G (H t9))) (d9 q1K (e5 63 q1b (j4 [fm,fh,fd] (b8 (U (J yG)) (f8 (c9 q1c (G (G xA))) (F Ba a9) (J (I t9))))) (d9 (O qv) (e6 (c9 q1c (J (J xB))) (F Yv (F (d7 2047 Q5) (F (d7 2047 (f3 (a6 (U (H yG)) (b7 s0)))) (F (d7 2047 aG) (F (a6 (U (I yG)) L4) (F (d7 2047 W0) (F (d7 2047 Hq) (F (d7 2047 Hr) a9)))))))) uA)))))))))
lemma aI:V oh dn 4:=a6 (O (J zF)) B5
lemma aJ:V oa dl 4:=a6 (U (I zF)) y9
set_option maxHeartbeats 0 in
lemma uB:b6 fy ow pc fq gl 0x9238e3921 8 [fh] Ro dl=AB:=by decide +kernel
lemma Hs:V fy dl 8:=j6 (e5 fh (O (I zF)) (e6 (c9 xJ (H (J xB))) (F (b8 q12 Gs) a9) (I (I t9))) (d9 q17 (e6 (c9 xJ (I (J xB))) (F Iw (F (d7 3967 Y2) (F (d7 3967 M2) (F (a6 (O (H zF)) B5) (F aJ (F (d7 3967 Iv) a9)))))) uB)))
lemma Bt:V fy dn 8:=a6 (U (G zF)) Hs
lemma aK:V aa2 dn 8:=a6 (U (J yP)) X8
lemma aL:V ot du 6:=f8 (O (I qw)) (F (a6 (O (J yP)) u7) (F (a6 (U (H yP)) u7) a9)) (J (G t9))
lemma Bu:V ml dj 6:=a6 (O (H yP)) aL
lemma Bv:V ia dj 8:=j6 (e5 ff (O (I yP)) (e6 (c9 zS (G (J xB))) (F (b8 wL Bu) (F (b8 (U (I yP)) Cp) (F (b8 (U (I yP)) Bc) a9))) (H (G t9))) (d9 wM (e6 (c9 zS (J (H xB))) (F Q1 (F Q0 (F Bu a9))) (I (G t9)))))
lemma aM:V ia dx 8:=a6 (O (G yP)) Bv
lemma aO:V ml dm 6:=a6 (U (J yQ)) Bu
set_option maxHeartbeats 0 in
lemma uC:b6 fz mn lm fo gl 0x8e1862921 10 [] Rt ew=AB:=by decide +kernel
lemma aP:V sh dw 5:=a6 (U (I yQ)) Bq
lemma Bw:V nz dw 7:=f8 (U (G qw)) (F aP a9) (G (G t9))
lemma aQ:V mj dw 7:=a6 (O (I yQ)) Bw
lemma Bx:V fy dj 8:=a6 (O (G yQ)) Hs
set_option maxHeartbeats 0 in
lemma uD:b6 fz mn lm fo gl 0x8e19218e1 10 [fh,fd] Rx dv=AB:=by decide +kernel
lemma aR:V ns dl 9:=f8 (O (G qw)) (F Gv (F (a6 (U (J zG)) u7) (F (a6 (O (J zG)) u7) (F (a6 (U (H zG)) z3) (F (a6 (O (H zG)) z3) (F (a6 (U (I zG)) aL) a9)))))) (I (J u4))
lemma aS:V fz dm 10:=f8 (c9 q8p (H (I xB))) (F (a6 (O (I zG)) aR) a9) (G (J u4))
lemma aT:d6 uu 4:=n5 (O (J qx)) (F Cw a9) (I (H u4))
set_option maxHeartbeats 0 in
lemma uE:b6 fz mn lm fo mi 0x258e58e6961861925 10 [63,4032,fm,fh,fd] Sd dn=AB:=by decide +kernel
lemma aU:a7 fz dn 10 []:=e5 fd (U (G yG)) (e6 (c9 q8p (H (H xB))) (F (b8 (U (H yQ)) Bt) (F (d7 2031 I7) (F (d7 2031 (f3 (a6 (O (G zF)) (b7 (n5 (U (I qw)) (F Q4 (F Hk a9)) (G (I t9))))))) (F (b8 (U (H yQ)) aK) (F (b8 (O (G xX)) aM) (F (b8 (O (G xX)) (a6 (O (J yQ)) aO)) a9)))))) uC) (d9 q8A (e5 fh q19 (e6 (c9 q8p (G (H xB))) (F (f8 (c9 zS (I (H xB))) (F aB (F (a6 (O (H yQ)) Bq) (F aP (F aQ (F Bw (F (a6 (U (G yQ)) Bw) a9)))))) (J (J u4))) a9) (H (J u4))) (d9 q1J (e5 fm q1a (e6 (c9 q8p (J (I xB))) (F (b8 wL Bx) (F (d7 2043 q1) (F (b8 (U (I yP)) X8) (F (d7 2043 I8) (F (b8 wL Bv) (F (b8 wL Bu) a9)))))) uD) (d9 q1K (e5 4032 (U (J wZ)) (j4 [fm,fh,fd] (b8 (O (G wH)) aS)) (d9 (U zZ) (e5 63 q1b (e6 (c9 q8p (I (I xB))) (F (f8 (U (J qx)) (F (a6 (U (G zG)) Bf) a9) (J (H u4))) a9) (H (H u4))) (d9 (O (J yR)) (e6 (c9 q8p (G (I xB))) (F (d7 2047 Q5) (F (d7 2047 Hq) (F Bt (F aK (F X8 (F Co (F (d7 2047 fU) (F Cp (F aI (F (a6 (O (G zG)) fS) (F (d7 2047 (f3 (a6 (U (J yR)) (b7 aT)))) a9))))))))))) uE))))))))))
lemma aV:d6 rs 8:=f3 (a6 (U (H yR)) (b7 I6))
lemma aW:d6 s2 8:=f3 (a6 (O (H yR)) (b7 M5))
lemma aX:d6 gu 8:=f3 (a6 (U (I yR)) (b7 Bp))
lemma Ht:d6 wm 8:=f3 (a6 (O (I yR)) (b7 I6))
lemma aY:d6 aa5 8:=f3 (a6 (U (G yR)) (b7 X0))
lemma aZ:d6 jr 8:=f3 (a6 (O (G yR)) (b7 X0))
abbrev tB:=m6 fs ka Se dn
abbrev tE:=V0 fs ka jq fp ig
abbrev Gi:=o4 fp ig su 12 [63,4032,fm,fh,fd] fs tB
abbrev Gg:=Gi.flatMap (fun s=>v4 fs fp ig 11 (AB,s))
abbrev Ft:=U6 fs ka jq fp ig 11
set_option maxHeartbeats 0 in
lemma nF:(Gg.take 17).all (Ft)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nG:(Gg.drop 17).all (Ft)=AB:=by decide +kernel
lemma oM:Gg.all (Ft)=AB:=M6 nF nG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:Gi.all (tE 12)=AB:=Y6 fs ka jq fp ig 9 Gi (by decide +kernel) oM
lemma X3:V fs dn 12:=j6 (e5 fd (U (G yG)) (e6 (c9 q8v (G (J wW))) (F Ym a9) (H (J t6))) (d9 q8A (e5 fh q19 (e6 (c9 q8v (J (H wW))) (F W1 a9) (I (J t6))) (d9 q1J (e5 fm q1a (e6 (c9 q8v (H (H wW))) (F (a6 (O (G yC)) W1) a9) (G (J t6))) (d9 q1K (e5 63 q1b (e6 (c9 q8v (G (H wW))) (F (f8 (O (H qr)) (F Yr a9) (J (I t6))) a9) (H (I t6))) (d9 (O qv) (e5 4032 (U (J wZ)) (e6 (c9 q8v (J (I wW))) (F (a6 (O (J zY)) Gu) a9) (J (G t6))) (d9 (O (J xY)) (e6 (c9 q8v (J (G xB))) (F (a6 (U (H zY)) D7) (F Yv (F Co (F Yw (F (d7 2047 (f3 (a6 (O (I zY)) (b7 q1)))) (F (d7 2047 (n5 (U (I qt)) (F Hj a9) (G (G t7)))) (F (d7 2047 I6) (F (d7 2047 Bp) (F Zw (F (d7 2047 W0) (F (d7 2047 I8) (F aH (F (d7 2047 (f3 (a6 (O (G yG)) (b7 q1)))) (F (d7 2047 (f3 (a6 (U (J zF)) (b7 q1)))) (F (d7 2047 Hk) (F Ye (F aI (F Bc (F (a6 (U (H zF)) Zw) (F (d7 2047 I7) (F (d7 2047 Hr) (F Bt (F (j6 aU) (F (d7 2047 aV) (F (d7 2047 aW) (F (d7 2047 aX) (F (d7 2047 Ht) (F (d7 2047 aY) (F (d7 2047 aZ) (F (d7 2047 (f3 (a6 (U (J xY)) (b7 z4)))) a9)))))))))))))))))))))))))))))) uF)))))))))))
lemma bA:V kd eb 8:=a6 (U (I xY)) Zx
lemma Hu:V vw dp 4:=a6 (O (I xY)) o8
lemma bB:V lj eb 8:=f8 (U (H qx)) (F (b8 (O (G xY)) (a6 (U (G xY)) G0)) (F (d7 3551 R7) (F (b8 zT Hu) (F (b8 zT V9) a9)))) (J (I u4))
lemma Q6:V li eb 10:=f8 (O (H qx)) (F (b8 zT W5) (F (b8 zT Gn) (F Xu (F bA (F (b8 zT Hu) (F bB a9)))))) (H (I u4))
lemma bC:V na du 4:=a6 (O (H vX)) w4
lemma bE:V lz eh 7:=a6 (O (I vX)) (f8 (O (I qx)) (F (f8 (U (I qx)) (F (b8 (U (I vX)) bC) a9) (G (I u4))) a9) (J (G u4)))
lemma bF:V lh dj 4:=a6 (U (G vX)) w4
lemma bG:V lp du 4:=a6 (U (J zH)) G0
lemma Hv:V ga eh 10:=f8 (c9 wE (G (G xB))) (F (b8 xK (a6 (O (J vX)) aD)) (F (b8 xK L5) (F (a6 (U (H vX)) D5) (F Yx (F bE (F (f8 (U (G qx)) (F (b8 xK L5) (F (b8 xK I4) (F (b8 xK bF) a9))) (H (G u4))) (F (b8 (U q1R) bG) a9))))))) (I (G u4))
lemma bH:V ga ef 10:=a6 (O (J zH)) Hv
lemma bI:d6 pg 3:=f3 (a6 (U (H zH)) (b7 Iu))
set_option maxHeartbeats 0 in
lemma uG:b6 gh tu sr gb gm 0x922924925921 9 [] So dq=AB:=by decide +kernel
lemma Q7:V gh dq 9:=f8 (c9 (O yL) (H (J xC))) (F D5 (F (b8 wB Br) (F (d7 4027 bI) (F (b8 vQ P6) (F (b8 wB Ay) (F (b8 vQ V8) (F (b8 vQ P7) (F (b8 vQ F4) a9)))))))) uG
lemma bJ:V kp eg 9:=a6 (O (H zH)) Q7
lemma bK:V fw em 10:=a6 (U (I zH)) (f8 (c9 wF (I (J xC))) (F bJ a9) (J (J u5)))
lemma Hw:V vn ee 10:=a6 (O (I zH)) Q6
lemma bM:V vn er 10:=a6 (U (G zH)) Q6
lemma bN:V ko ed 9:=a6 (O (G zH)) Q7
lemma bO:V ac2 dr 5:=a6 (U (J zI)) W3
lemma By:V ni eg 8:=f8 (O (G qx)) (F (b8 (U (H zI)) bO) (F (b8 (U (I vX)) (a6 (O (J zI)) w4)) (F (b8 (U (I vX)) bC) a9))) (H (H u5))
lemma bP:V gu dm 9:=a6 (O (I zI)) Zu
lemma bQ:V lc dk 4:=a6 (O (G zI)) w4
lemma Hx:V wr dk 5:=a6 (U (J zJ)) W3
lemma bS:V ab4 dk 5:=a6 (O (J zJ)) Az
lemma bT:V ab1 dk 7:=a6 (U (H zJ)) Q3
lemma bU:V ni dr 7:=f8 (U (J qy)) (F (a6 (O (H zJ)) W3) (F Yo (F bO a9))) (H (I u5))
set_option maxHeartbeats 0 in
lemma uH:b6 gu zb wu fl ik 0x218638e3924 9 [63,4032,fh,fd] Ta dk=AB:=by decide +kernel
lemma bV:V gu dk 9:=j6 (e5 fd (O xO) (e6 (c9 q1d (G (H xC))) (F (a6 (O (H zI)) By) a9) (I (H u5))) (d9 q8A (e5 fh (O xP) (e6 (c9 q1d (J (I xC))) (F (a6 (U (I zI)) By) a9) (G (H u5))) (d9 q1J (e5 4032 q11 (j4 [fh,fd] (b8 (O (G wY)) bP)) (d9 (U (G zJ)) (e5 63 (U qv) (e6 (c9 q1d (H (I xC))) (F (a6 (U (G zI)) By) a9) (J (I u5))) (d9 (O (I zJ)) (e6 (c9 q1d (I (I xC))) (F bQ (F Gy (F Hx (F bS (F Hm (F bT (F (a6 (U (I zJ)) bU) a9))))))) uH)))))))))
lemma bW:V rt di 4:=a6 (O (J wO)) o2
lemma bX:d6 tf 5:=f3 (a6 (O (H wO)) (b7 y8))
set_option maxHeartbeats 0 in
lemma uI:b6 gp ue te fl gm 0x8e49248638a4 9 [fk,fe,fc,fb] Tf di=AB:=by decide +kernel
lemma Hy:V gp di 9:=j6 (e5 fb (O (G wO)) (e6 (c9 yS (G (I xC))) (F (a6 (O (G zJ)) Hl) a9) (I (I u5))) (d9 wN (e5 fc (U (G wO)) (e6 (c9 yS (J (G xC))) (F Zy a9) (G (I u5))) (d9 wT (e5 fe (O q1S) (e6 (c9 yS (H (G xC))) (F (a6 (U (J wO)) w8) a9) (J (G u5))) (d9 yD (e5 fk (U q1S) (e6 (c9 yS (I (G xC))) (F Bj a9) (H (G u5))) (d9 zA (e6 (c9 yS (G (G xC))) (F bW (F (d7 4094 Hp) (F (d7 4094 y8) (F W8 (F m7 (F w4 (F (a6 (U (H wO)) m7) (F (d7 4094 bX) a9)))))))) uI)))))))))
lemma bY:V gp dh 9:=a6 (U (J zK)) Hy
lemma Bz:V vc dk 7:=a6 (U (J xQ)) Bg
lemma bZ:V mf dq 7:=f8 (c9 (J vY) (J (J xD))) (F (b8 wB Yu) (F (a6 (O (J xQ)) Yn) a9)) (I (G u5))
lemma cA:V vi eg 4:=f8 (O (J qy)) a9 (J (J u6))
set_option maxHeartbeats 0 in
lemma uJ:b6 fy ow pc fq gn 0x24864921 9 [fd] Tj em=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uK:b6 fy ow pc fq gn 0x218e4924 9 [fh,fd] Tk ee=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uL:b6 fy ow pc fq gn 0x21924921 9 [fm,fh,fd] Tl ed=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uM:b6 fy ow pc fq ji 0x863924 9 [63,fm,fh,fd] Tm dk=AB:=by decide +kernel
lemma Ca:V fy dk 9:=j6 (e5 fd (O xO) (e6 (c9 xJ (H (J xD))) (F (b8 q1e Bz) (F (b8 q1e W6) (F (b8 q1e X1) (F (b8 q1e Hx) (F (a6 (U (H xQ)) bZ) (F (a6 (O (H xQ)) bZ) a9)))))) (G (G u5))) (d9 q8A (e5 fh (O xP) (e6 (c9 xJ (I (J xD))) (F (b8 (O (G xQ)) Bz) (F (b8 (O (G xQ)) W6) (F (b8 q18 (a6 (O (I xQ)) o2)) (F (b8 q18 Gs) (F (a6 (U (G xQ)) cA) a9))))) uJ) (d9 q1J (e5 fm (O zZ) (e6 (c9 xJ (G (J xD))) (F (b8 (U (H wQ)) Q0) (F (b8 (O q1R) X1) (F (b8 (O q1R) Zg) (F (a6 (U (J xE)) Bq) (F (a6 (O (J xE)) Bw) a9))))) uK) (d9 q1K (e5 63 (U qv) (e6 (c9 xJ (J (H xD))) (F (b8 (O (H xE)) Bz) (F (b8 (O (H xE)) X1) (F (a6 (U (H xE)) cA) (F (b8 (U (I xE)) fW) (F (b8 (U (I xE)) Bg) a9))))) uL) (d9 (O qv) (e6 (c9 xJ (H (H xD))) (F W6 (F X1 (F Hx (F Bz a9)))) uM)))))))))
set_option maxHeartbeats 0 in
lemma uN:b6 fs ka jq fp ll vt 12 [63,4032,fm,fh,fd] Tn dk=AB:=by decide +kernel
lemma X4:V fs dk 12:=j6 (e5 fd (O xO) (e6 (c9 q8v (J (J xC))) (F bH a9) (G (G u4))) (d9 q8A (e5 fh (O xP) (e6 (c9 q8v (G (J xC))) (F bK a9) (H (J u5))) (d9 q1J (e5 fm (O zZ) (e6 (c9 q8v (J (H xC))) (F Hw a9) (I (J u5))) (d9 q1K (e5 4032 q11 (e6 (c9 q8v (H (H xC))) (F bM a9) (G (J u5))) (d9 (U zZ) (e5 63 (U qv) (e6 (c9 q8v (I (H xC))) (F bN a9) (J (H u5))) (d9 (O (J yR)) (e6 (c9 q8v (I (H xD))) (F bV (F Bo (F X2 (F (a6 (O (J zK)) bY) (F Gy (F Zz (F bQ (F Jb (F Ja (F (d7 3839 I5) (F bT (F (d7 3839 Q2) (F (a6 (U (H zK)) o8) (F (a6 (O (H zK)) m7) (F (a6 (U (I zK)) W8) (F (a6 (O (I zK)) Q3) (F (a6 (U (G zK)) X2) (F (a6 (O (G zK)) bV) (F Ca (F (d7 3839 J0) (F bS (F Hm a9)))))))))))))))))))))) uN)))))))))))
lemma Cb:V fs du 12:=a6 (O (I xE)) X4
lemma cB:V rz ec 10:=a6 (U (J wG)) Q6
lemma cC:V se dk 4:=a6 (O (H wG)) G0
lemma Hz:V vy dp 4:=a6 (U (I wG)) u7
lemma cD:V jo dh 8:=a6 (U (J zL)) Gm
lemma Ia:V pb dh 4:=a6 (O (J zL)) m7
lemma Ib:V 29120 dh 4:=a6 (U (H zL)) o8
lemma Ic:V lk dh 6:=a6 (O (H zL)) L2
lemma cE:V nt dh 9:=f8 (U (I qy)) (F C1 (F Ia (F Ib (F Ic (F P9 (F (a6 (U (I zL)) I9) (F (a6 (O (I zL)) z3) (F Zq a9)))))))) (G (I u6))
lemma Id:d6 mh 5:=f3 (a6 (O (G zL)) (b7 C0))
lemma cG:d6 jk 5:=f3 (a6 (U (J zM)) (b7 C0))
lemma Ie:d6 uv 5:=f3 (a6 (U (I zM)) (b7 s1))
lemma If:d6 oi 7:=f3 (a6 (O (I zM)) (b7 Q2))
lemma Cc:V jo dp 7:=a6 (O (G zM)) L4
set_option maxHeartbeats 0 in
lemma uO:b6 gk ol nx fo jp 0x8a39249248a4921 10 [fk,fe,fc,fb] Uc dp=AB:=by decide +kernel
lemma cH:d6 gk 10:=f3 (j6 (e5 fb yA (e5 fi (U (G xE)) (e6 (c9 qz (I (I xD))) (F bB a9) (J (H u6))) (d9 q1f (e6 (c9 qz (G (I xD))) (F Zi a9) (H (H u6))))) (d9 wN (e5 fc xT (e5 fi (O (J wG)) (e6 (c9 qz (J (G xD))) (F (f8 (O (H qy)) (F (b8 (U (G wG)) cC) (F (d7 3807 Yc) (F (b8 xZ Hz) (F (f8 (U (H qy)) (F (b8 xZ Hz) a9) (I (H u6))) a9)))) (G (H u6))) a9) (J (I u6))) (d9 (O (G wG)) (e6 (c9 qz (H (G xD))) (F Bo a9) (H (I u6))))) (d9 wT (e5 fe xS (e6 (c9 qz (I (G xD))) (F Hc (F aR a9)) (I (I u6))) (d9 yD (e5 fk yX (e6 (c9 qz (G (G xD))) (F cD (F cE a9)) (J (G u6))) (d9 zA (e5 fi zR (e6 (c9 qz (J (J xF))) (F (d7 4063 (n5 (U (G qy)) (F s1 (F Q4 (F Bm (F (f3 (a6 (U (G zL)) (b7 B9))) (F Id (F Iz (F (f3 (a6 (O (H zM)) (b7 (n5 (O (I qy)) (F cG (F B6 (F (f3 (a6 (O (J zM)) (b7 B9))) (F bI (F (f3 (a6 (U (H zM)) (b7 Iu))) a9))))) (H (G u6)))))) a9))))))) (I (G u6)))) (F (d7 4063 Ie) (F (d7 4063 s1) (F (d7 4063 If) (F (d7 4063 W7) (F (d7 4063 R7) (F (d7 4063 (f3 (a6 (U (G zM)) (b7 Gw)))) (F (d7 4063 Id) (F V9 (F Cc a9)))))))))) uO) (d9 (U (J zB)) (e6 (c9 qz (H (J xF))) (F (b7 Hj) a9) (G (G u6))))))))))))))
lemma cI:V zk dj 6:=f8 (O (G qy)) (F L5 a9) (I (J r6))
lemma X5:V jk dp 6:=a6 (U (H zB)) z3
lemma cJ:V sf dp 4:=a6 (O (H zB)) D8
set_option maxHeartbeats 0 in
lemma uQ:b6 gc ob mx fq gn 0x228e2962 9 [] Uj eo=AB:=by decide +kernel
lemma cK:V ga dl 9:=a6 (O (I zB)) aH
lemma cL:V gh di 8:=a6 (O (J q1g)) Hf
lemma cM:d6 tm 6:=n5 (U (J q1h)) (F B6 a9) (G (G r6))
lemma Ig:d6 sp 6:=n5 (U (H q1h)) (F s1 (F (n5 (O (J q1h)) (F (f3 (a6 (O (H q1g)) (b7 B9))) a9) (U (J B4))) (F B9 (F i7 (F (f3 (a6 (U (I q1g)) (b7 B9))) a9))))) (O (J B4))
lemma X6:d6 gc 8:=f3 (j6 (e5 fm xV (e6 (c9 yT (G (G xF))) (F aE (F I4 (F bF a9))) (H (G r6))) (d9 q1N (e5 fi zR (e6 (c9 yT (U (J xL))) (F W9 (F X5 a9)) (I (G r6))) (d9 (O (I q1g)) (e6 (c9 yT (U (O (J xL)))) (F (b7 aT) (F (b7 C0) (F (b7 s1) (F (b7 W7) (F (b7 (f3 (a6 (U (H q1g)) (b7 B9)))) (F (b7 cG) (F (b7 B6) (F (b7 R9) (F (b7 cM) (F (b7 Ig) a9)))))))))) (U (H B4))))))))
lemma cN:d6 xx 8:=f3 (a6 (U (G q1g)) (b7 X6))
lemma cO:d6 ac6 4:=f3 (a6 (O (G q1g)) (b7 F7))
lemma cP:d6 aa0 5:=f3 (a6 (U (H q1i)) (b7 I7))
lemma Cd:d6 sy 5:=n5 (O (H q1h)) a9 (U (O (H B4)))
lemma Ce:d6 s8 5:=n5 (U (I q1h)) a9 (O (O (H B4)))
lemma cQ:d6 tn 6:=f3 (a6 (O (H q1i)) (b7 cM))
lemma cR:d6 15974460 6:=f3 (a6 (U (I q1i)) (b7 cQ))
lemma cS:d6 oc 8:=f3 (j6 (e5 63 yO (e6 (O (I q1h)) (F (d7 4094 cP) (F (d7 4094 Cd) (F (d7 4094 Ce) (F (d7 4094 cR) (F Bg a9))))) (U (I B4))) (d9 (O (J yU)) (e6 (O (G q1h)) (F (b7 cP) (F (b7 (f3 (a6 (O (I q1i)) (b7 Ce)))) (F (b7 Q5) (F (b7 (f3 (a6 (U (G q1i)) (b7 (n5 (U (G q1h)) (F Ce a9) (U (O (I B4)))))))) (F (b7 Cd) (F (b7 Ce) (F (b7 (f3 (a6 (O (G q1i)) (b7 I7)))) (F (b7 (f3 (a6 (U (J yU)) (b7 Cd)))) (F (b7 cR) a9))))))))) (O (O (I B4)))))))
set_option maxHeartbeats 0 in
lemma uR:b6 fu kj jx fv iv yo 10 [63,fm,fh,fd,fi,fk,fe,fc,fb] Vd a8=AB:=by decide +kernel
lemma Cf:d6 fu 10:=f3 (j6 (e5 fb yA (e5 fi (U (G xE)) (e6 (c9 wS (I (J xF))) (F bA a9) (J (J r6))) (d9 q1f (e6 (c9 wS (G (J xF))) (F aA a9) (H (J r6))))) (d9 wN (e5 fc xT (e5 fi (O (J wG)) (e6 (c9 wS (J (H xF))) (F (b8 (U (G wG)) cC) (F (b8 (U (G wG)) (a6 (O (J zB)) cI)) (F (b8 xZ X5) (F (b8 xZ L4) (F (b8 xZ Cc) (F (b8 xZ cJ) a9)))))) (G (J r6))) (d9 (O (G wG)) (e6 (c9 wS (H (H xF))) (F X2 a9) (J (H r6))))) (d9 wT (e5 fe xS (e5 fi (U (G zB)) (e6 (c9 wS (G (H xF))) (F (f8 (c9 yT (I (H xF))) (F (b8 (U (I zB)) W9) (F (d7 3935 Cw) (F (d7 3935 R9) (F (d7 3935 W7) (F (b8 (U (I zB)) X5) a9))))) uQ) a9) (H (H r6))) (d9 (O (G zB)) (e6 (c9 wS (J (I xF))) (F cK a9) (I (H r6))))) (d9 yD (e5 fi zR (e6 (c9 wS (H (I xF))) (F L4 (F W5 (F W9 (F X5 (F Cc a9))))) (G (H r6))) (d9 (O (J q1j)) (e5 fd q1k (e6 (c9 wS (I (I xF))) (F (a6 (U (J q1g)) Bs) a9) (J (I r6))) (d9 (U (J q1j)) (e5 fh yE (e6 (c9 wS (G (I xF))) (F W4 a9) (H (I r6))) (d9 (U (G yU)) (e5 fm xV (e6 (c9 wS (J (G xF))) (F Bs a9) (I (I r6))) (d9 (O (I yU)) (e5 63 yO (e6 (c9 wS (H (G xF))) (F cL a9) (G (I r6))) (d9 (U (I yU)) (e5 fk yX (e6 (c9 wS (I (G xF))) (F Hf a9) (J (G r6))) (d9 (O (H yU)) (e6 (c9 wS (O (O (J xL)))) (F (b7 Hp) (F (b7 Gz) (F (b7 cN) (F (b7 M2) (F (b7 cO) (F (b7 B6) (F (b7 Bh) (F (b7 s1) (F (b7 i7) (F (b7 Ha) (F (b7 Hi) (F (b7 (f3 (a6 (U (J q1i)) (b7 R8)))) (F (b7 X6) (F (b7 Gq) (F (b7 (f3 (a6 (O (J q1i)) (b7 s1)))) (F (b7 Ie) (F (b7 (f3 (a6 (U (H yU)) (b7 cS)))) a9))))))))))))))))) uR))))))))))))))))))))
lemma cT:d6 xt 8:=f3 (a6 (U (H q1j)) (b7 I6))
lemma cU:d6 xp 8:=f3 (a6 (O (H q1j)) (b7 I6))
lemma cV:V ro dl 6:=a6 (U (G q1j)) I9
lemma cW:V ua dl 6:=a6 (O (G q1j)) z3
lemma cX:V 2622090 dl 4:=a6 (U (I q1l)) o2
lemma cY:V oz dl 6:=a6 (O (G q1l)) M3
lemma cZ:V jl dl 7:=a6 (U (J q1m)) M4
lemma dB:V lc dl 4:=a6 (O (J q1m)) o2
lemma dC:V tn dl 7:=f8 (U (J q1n)) (F Hb (F dB (F cW a9))) (U (G B4))
lemma Ih:V km dl 9:=f8 (c9 (O q1O) (J (H xL))) (F (a6 (O (H q1l)) m7) (F Hb (F cV (F aJ (F cX (F (a6 (O (I q1l)) F8) (F (a6 (U (G q1l)) F8) (F cY (F cZ (F dC a9)))))))))) (U (O (G B4)))
set_option maxHeartbeats 0 in
lemma uS:b6 nm vj xk fx gl 0x8228a38e3 10 [] Vg dl=AB:=by decide +kernel
lemma Ii:V ou dh 8:=a6 (O (I q1m)) Bk
lemma dD:V pm dl 8:=a6 (U (G q1m)) Ii
lemma dE:V kq dl 8:=a6 (O (G q1m)) Ii
lemma dF:V tk dl 9:=f8 (U (H q1n)) (F (d7 3967 B6) (F (d7 3967 Q4) (F Yp (F Zj (F dC (F dB (F cX (F gA a9)))))))) (O (O (G B4)))
lemma Ij:V wt dh 4:=a6 (U (H q1o)) o8
lemma Cg:V ly dh 4:=a6 (U (I q1o)) B5
lemma Ch:V jv dh 6:=a6 (O (I q1o)) F5
lemma dG:V jr dh 9:=f8 (O (H q1n)) (F (a6 (O (J q1o)) Cr) (F Ij (F o2 (F Hd (F B5 (F (a6 (O (H q1o)) o8) (F Cg (F Ch (F F5 a9))))))))) (J (J r7))
lemma dH:V ie dl 9:=a6 (U (J q1p)) (a6 (O (G q1o)) dG)
lemma uT:b6 fs ka jq fp jd zt 12 [] Vj dl=AB:=by decide +kernel
lemma Q8:V fs dl 12:=f8 (c9 q8v (H (H xL))) (F (a6 (U (H q1m)) P8) (F cK (F Ih (F Hc (F (d7 3967 Hh) (F (d7 3967 Q4) (F cY (F cZ (F (a6 (O (H q1m)) o8) (F (a6 (U (I q1m)) Bk) (F dD (F dE (F (a6 (U (J q1o)) dF) (F dF (F (a6 (U (G q1o)) dG) (F dH a9)))))))))))))))) uT
lemma Ik:V jk dh 6:=a6 (O (H q1p)) z3
lemma dI:V ly di 4:=a6 (U (I q1p)) w4
lemma dJ:V 151589 dh 4:=a6 (O (G q1p)) C1
lemma M0:V jv dt 7:=f8 (O (I q1n)) (F (b8 xG dI) (F (b8 xG (a6 (O (I q1p)) F8)) (F (b8 xG (a6 (U (G q1p)) D7)) (F (b8 wJ dJ) a9)))) (G (H r7))
lemma dK:V sc dh 4:=a6 (O (I q1T)) C1
lemma Ci:V lz dq 8:=f8 (O (G q1n)) (F (b8 vQ Zl) (F (b8 vQ Zk) (F (b8 vQ F4) (F (b8 wB I4) (F (b8 wB W2) a9))))) (I (I r7))
lemma Cj:V jc dt 7:=a6 (O (J q1q)) M0
lemma dL:V pg di 4:=a6 (U (H q1q)) F8
lemma dM:V sd dh 4:=a6 (O (H q1q)) u7
set_option maxHeartbeats 0 in
lemma uU:b6 gc ob mx fq gm 0x9639629658e3 10 [fm,fh,fi] Vv dt=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uV:b6 gc ob mx fq iv ym 10 [63,fm,fh,fi] Vw dh=AB:=by decide +kernel
lemma Q9:V gc dh 10:=j6 (e5 fi (U (J q1M)) (e6 (c9 yT (I (I xL))) (F (b8 xU P7) (F (b8 (U (I yJ)) W5) (F (b8 xU L2) (F (f8 (U (I q1n)) (F Ze a9) (H (H r7))) (F (a6 (U (H q1p)) L7) a9))))) (I (H r7))) (d9 q1f (e5 fh (O (H wY)) (e6 (c9 yT (G (I xL))) (F (b8 q8z C1) (F (b8 q8z F9) (F (b8 q8z Ik) (F (a6 (U (H q1T)) (f8 (U (G q1n)) (F M0 a9) (J (I r7)))) (F (a6 (O (H q1T)) M0) (F (b8 q16 (a6 (U (I q1T)) D8)) (F (b8 q8z dK) a9))))))) (H (I r7))) (d9 (O (G q1q)) (e5 fm q10 (e6 (c9 yT (J (G xL))) (F (b8 vQ P6) (F (b8 wB L5) (F (b8 vQ V8) (F L7 (F (b8 vQ P7) (F (b8 vQ L2) (F (a6 (U (G q1T)) Ci) (F (b8 wB (a6 (O (G q1T)) C1)) a9)))))))) (G (I r7))) (d9 (U (G q1q)) (e5 63 (O (G yJ)) (e6 (c9 yT (H (G xL))) (F (b8 wJ Ik) (F (b8 wJ F9) (F (b8 xG (a6 (U (J q1q)) D7)) (F (b8 xG w4) (F Cj (F (b8 xG dL) (F (b8 wJ z3) (F (b8 wJ dM) a9)))))))) uU) (d9 (O (I q1q)) (e6 (c9 yT (I (G xL))) (F y9 (F P7 (F Ic (F z3 (F Ik (F F9 (F L2 (F P6 (F C1 (F He (F V8 (F o8 (F dM (F dK (F (a6 (U (I q1q)) D8) (F D8 (F G0 a9))))))))))))))))) uV)))))))))
lemma dN:V sk dh 11:=j6 (e6 (U (J w3)) (F Ia (F Ib (F cE (F Ii (F Iy (F Bk (F Q9 a9))))))) (J (G r7)))
set_option maxHeartbeats 0 in
lemma uW:b6 ij ts sl iz iv yn 12 [fk,fe,fc,fb] Vz dp=AB:=by decide +kernel
lemma Ck:V ij dp 12:=j6 (e5 fb (O (I q8k)) (e6 (c9 (U zC) (G (H xL))) (F Q6 a9) (I (J r7))) (d9 wN (e5 fc (O (G yK)) (e6 (c9 (U zC) (J (I xL))) (F cB a9) (G (J r7))) (d9 wT (e5 fe (U (J q8k)) (e6 (c9 (U zC) (H (I xL))) (F (a6 (O (J q1p)) Gu) a9) (J (H r7))) (d9 yD (e5 fk (U (H q8k)) (e6 (c9 (U zC) (G (G xL))) (F (b8 xU dN) a9) (H (G r7))) (d9 zA (e6 (c9 (U zC) (U (J xM))) (F W5 (F L4 (F Cc (F X5 (F W9 (F Yd (F (d7 4063 Cf) (F (d7 4063 cH) (F Gn (F Hu (F Hz (F (a6 (O (J q1M)) y9) (F (a6 (U (H q1M)) D7) (F Zd (F cJ (F (a6 (O (H q1M)) Cr) (F (a6 (U (I q1M)) Cr) a9))))))))))))))))) uW)))))))))
lemma dP:V ac7 dy 7:=a6 (O (I q1M)) w8
lemma dQ:V ln dy 8:=a6 (U (G q1M)) Hn
lemma Cl:V gp dy 10:=f8 (c9 yS (H (H xM))) (F Gx (F (b8 q8t Bl) (F dP (F dQ a9)))) (H (J r8))
lemma dR:V ga dq 10:=f8 (c9 wE (G (H xM))) (F D5 (F L7 (F Ci (F Yy a9)))) (G (J r8))
lemma dS:V lu dj 4:=a6 (U (H zN)) m7
lemma Il:V pm dj 7:=a6 (O (H zN)) W8
set_option maxHeartbeats 0 in
lemma uX:b6 js zi xa ms ik 0x21922924924 9 [fk,fe,fb] Wk dj=AB:=by decide +kernel
lemma Im:V js dj 9:=j6 (e5 fk q15 (e6 (c9 (U zU) (H (I xM))) (F Ci a9) (H (H r8))) (d9 (U (J yK)) (e5 fb q13 (e6 (c9 (U zU) (I (I xM))) (F (b8 xK Q1) (F (b8 xK Bd) (F (b8 xK Il) (F bE (F (b8 (U q1R) bG) a9))))) (I (H r8))) (d9 (O (I zN)) (e5 fe q14 (e6 (c9 (U zU) (G (I xM))) (F (b8 (U (J yN)) dD) a9) (G (H r8))) (d9 (U (I zN)) (e6 (c9 (U zU) (J (G xM))) (F (d7 4091 cO) (F Be (F Q1 (F I4 (F Bd (F Gr (F Il a9))))))) uX)))))))
set_option maxHeartbeats 0 in
lemma uY:b6 io we vl fv ir yg 11 [fk,fe,fc,fb] Wl dj=AB:=by decide +kernel
lemma Cm:V io dj 11:=j6 (e5 fb q13 (e6 (c9 (O zC) (O (O (J xM)))) (F Hv a9) (G (G r7))) (d9 wN (e5 fc (O (I xX)) (e6 (c9 (O zC) (J (H xM))) (F Hw a9) (J (J r8))) (d9 wT (e5 fe q14 (e6 (c9 (O zC) (I (H xM))) (F (a6 (U (J zN)) Cl) a9) (I (J r8))) (d9 yD (e5 fk q15 (e6 (c9 (O zC) (J (I xM))) (F dR a9) (J (H r8))) (d9 zA (e6 (c9 (O zC) (H (G xM))) (F Gr (F Br (F L5 (F Q1 (F Q0 (F Gt (F Bs (F Bi (F (d7 4091 J0) (F (d7 4091 I5) (F (d7 4091 Hi) (F W2 (F (a6 (O (J zN)) Cq) (F Be (F Za (F dS (F Im (F (a6 (U (G zN)) Hy) a9)))))))))))))))))) uY)))))))))
lemma In:V io dx 11:=a6 (O (G zN)) Cm
lemma dT:V kq dm 8:=a6 (O (I yH)) Cq
set_option maxHeartbeats 0 in
lemma uZ:b6 fs ka jq fp jg L0 12 [fk,fe,fc,fb,ff] Wp dm=AB:=by decide +kernel
lemma Io:V fs dm 12:=j6 (e5 ff (O (J xH)) (j4 [] (b8 (U (J yH)) X3)) (d9 wM (e5 fb (O (G xR)) (j4 [ff] (b8 (O (J yH)) Cb)) (d9 q1r (e5 fc (O (I xR)) (j4 [fb,ff] (b8 (U (H yH)) X4)) (d9 (U (G xR)) (e5 fe (O (H xR)) (j4 [fc,fb,ff] (b8 (O (H yH)) Q8)) (d9 (U (I xR)) (e5 fk (O (J xR)) (e6 (c9 q8v (U (J xN))) (F Cl a9) (I (I r8))) (d9 (U (H xR)) (e6 (c9 q8v (U (O (J xN)))) (F aO (F (d7 4093 Q4) (F Bl (F (d7 4093 Hh) (F (a6 (U (I yH)) Bv) (F (d7 4093 I6) (F dT (F Zt (F L9 (F bP (F (d7 4093 Ho) (F (a6 (U (G yH)) L9) (F (d7 4093 Ht) (F (d7 4093 (f3 (a6 (O (G yH)) (b7 q1)))) (F (d7 4093 (f3 (a6 (U (J xR)) (b7 R9)))) a9))))))))))))))) uZ)))))))))))
lemma dU:V ie dt 10:=a6 (O (I xH)) W1
lemma dV:V pn di 4:=a6 (U (G xH)) w4
lemma X7:V fy di 9:=a6 (O (J zV)) Ca
set_option maxHeartbeats 0 in
lemma vA:b6 ie ad8 ad5 fl ik 0x249249238e2 9 [fk,fe,fb,ff] Wu di=AB:=by decide +kernel
lemma dW:V ie di 9:=j6 (e5 ff (O (J zW)) (e6 (c9 (J vU) (H (H xN))) (F Zv a9) (H (G r8))) (d9 wM (e5 fe (O q1S) (j4 [ff] (b8 (U (I xH)) dH)) (d9 (U (J zW)) (e5 fb (O (G wO)) (e6 (c9 (J vU) (I (H xN))) (F (a6 (O (H zV)) By) a9) (I (G r8))) (d9 (O (G zV)) (e5 fk (U q1S) (j4 [fe,fb,ff] (Cu (by decide) (dU))) (d9 (U (G zV)) (e6 (c9 (J vU) (G (H xN))) (F (a6 (U (I zV)) M3) (F (d7 4094 y8) (F (d7 4094 I8) (F dV (F F8 (F (a6 (O (I zV)) w4) (F P8 a9))))))) vA)))))))))
set_option maxHeartbeats 0 in
lemma vB:b6 fs ka jq fp jg L6 12 [fk,fe,fc,fb,ff] Wv di=AB:=by decide +kernel
lemma Ip:V fs di 12:=j6 (e5 ff (O (J zW)) (j4 [] (b8 (U (H xH)) X3)) (d9 wM (e5 fb (O (G wO)) (j4 [ff] (b8 (O (H xH)) Cb)) (d9 q1r (e5 fe (O q1S) (j4 [fb,ff] (b8 (U (I xH)) Q8)) (d9 (U (I zW)) (e5 fk (U q1S) (e6 (c9 q8v (J (H xN))) (F dU a9) (J (G r8))) (d9 (U (G zV)) (e5 fc (U (G wO)) (j4 [fk,fe,fb,ff] (b8 (O (H xE)) X4)) (d9 (O (H zW)) (e6 (c9 q8v (J (I xN))) (F dV (F Ys (F w4 (F bW (F dI (F Ba (F m7 (F (a6 (O (G xH)) M3) (F (a6 (U (J zV)) M3) (F W8 (F Hy (F X7 (F (a6 (U (H zV)) m7) (F dW (F (a6 (U (H zW)) dW) a9))))))))))))))) vB)))))))))))
lemma dX:d6 xm 10:=f3 (a6 (O (I zW)) (b7 Cf))
lemma dY:V fz dk 10:=j6 (e5 4032 q11 (e6 (c9 q8p (J (G xN))) (F (b8 (O (G wY)) dT) a9) (G (J r9))) (d9 (O (G q1s)) (e6 (c9 q8p (H (G xN))) (F Ca a9) (J (H r9)))))
lemma dZ:V fy dx 8:=a6 (O (J q1t)) Bx
lemma eA:d6 aa7 6:=f3 (a6 (U (H q1t)) (b7 q1))
lemma eB:V wn dj 6:=f8 (O (O (J w3))) (F (d7 4091 I8) a9) (I (H r9))
lemma eC:d6 ac3 5:=f3 (a6 (U (I q1t)) (b7 I7))
set_option maxHeartbeats 0 in
lemma vC:b6 fz mn lm fo gm 0x9659648638e1 10 [4032,fe,fc,fb,ff] Xe dx=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma vD:b6 fz mn lm fo gm 0x8e48659658e1 10 [4032,fd,fe,fc,fb,ff] Xf dj=AB:=by decide +kernel
lemma eD:V fy dr 9:=a6 (U (J yV)) X7
lemma eE:d6 mf 5:=n5 (c9 (J vY) (G (J xI))) (F fQ a9) (H (I r9))
lemma eF:d6 aa6 5:=f3 (a6 (U (H yV)) (b7 eE))
lemma eG:d6 s4 4:=f3 (a6 (O (H yV)) (b7 R8))
lemma eH:d6 ia 7:=f3 (j6 (e5 ff q1u (e6 (c9 zS (J (H xI))) (F Cp (F Bc a9)) (I (I r9))) (d9 wM (e6 (c9 zS (H (H xI))) a9 (G (I r9))))))
lemma eI:d6 rk 4:=f3 (a6 (U (G yV)) (b7 R8))
lemma eJ:d6 aa8 4:=f3 (a6 (O (G yV)) (b7 Zo))
set_option maxHeartbeats 0 in
lemma vE:b6 fy ow pc fq gn 0x238a38e3 8 [63,fm,fh,fd,fe,fc,ff] Xl a8=AB:=by decide +kernel
lemma eK:d6 fy 8:=f3 (j6 (e5 fd q1k (j4 [] dZ) (d9 q8A (e5 63 yO (j4 [fd] (Cu (by decide) (X7))) (d9 (O (I q1v)) (e5 fm xV (j4 [63,fd] Bx) (d9 (U (I q1v)) (e5 ff q1u (j4 [63,fm,fd] Bt) (d9 (O (H q1v)) (e5 fe xS (j4 [63,fm,fd,ff] Hs) (d9 (U (H q1v)) (e5 fc xT (j4 [63,fm,fd,fe,ff] (Cu (by decide) (Ca))) (d9 (O (J q1v)) (e5 fh yE (j4 [63,fm,fd,fe,fc,ff] (Cu (by decide) (eD))) (d9 (U (J q1v)) (e6 (c9 xJ (I (H xI))) (F (b7 Q5) (F (b7 eI) (F (b7 M2) (F (b7 eF) (F (b7 eJ) a9))))) vE))))))))))))))))
set_option maxHeartbeats 0 in
lemma vF:b6 fz mn lm fo iv yp 10 [63,4032,fm,fh,fd,fe,fc,fb,ff] Xm a8=AB:=by decide +kernel
def Nr:List N:=[⟨47,0x1fffffffff00000000000001ffff,0x2006002003001800801800802000000000020020002002020c63,0x1fffffffff00000000000001f39c,0x2006002003001800801800803fffffffff02002000200203f39c,0x2006002003001800801800802000000000020020002002020000,lf,0,lf,0x40041040000001041041040041041041041001041041001040001041040041040041041040000041001041041041001041041⟩,⟨3008,0x7fe000000000000000000001fe0000,0x1c03801c01c00e00f00e00700001c00e0070408410800843c1084,0x7fe000000000000000000001c20000,0x1c03801c01c00e00f00e0077fe01c00e007040841080085c21084,0x1c03801c01c00e00f00e00700001c00e007040841080084001084,ky,0,ky,0x1000001041041000000001040041040041040040001000001040041001001040041041041041000040040000001040000040⟩,⟨0x2f000,0x7fffff800000000000000000001ffe000000,0xe00c00e00e003003000000000c060070018001000104738402008,0x7fffff8000000000000000000018c6000000,0xe00c00e00e00300307fffff80c0600700180010001058c6402008,0xe00c00e00e003003000000000c060070018001000104000402008,lr,0,lr,0x41040040041001001001041041040041040001000001041001040040000041040040000041041041001041040001041000001⟩,⟨0xbc0000,0x1fffffffff80000000000000000000001fffe000000000,0x100300100000000000030008030080180060080086618040004000,0x1fffffffff8000000000000000000000199e6000000000,0x100300101fffffffff8300080300801800600800999e6040004000,0x100300100000000000030008030080180060080080000040004000,kz,0,kz,0x1001041001040041040041041001001000041041040040040041000041041041000040001041001041041041040041040041⟩,⟨0x2f000000,0x1fffffe00000000000000000000000000001ffe0000000000000,0xe000000003001c00c00c00700c030060038000e708020800808100,0x1fffffe0000000000000000000000000000118e0000000000000,0xe01fffffe3001c00c00c00700c03006003800118e8020800808100,0xe000000003001c00c00c00700c0300600380000008020800808100,ld,0,ld,0x40041001040040041001041041041041001041040000040001041041040000001001001001040041041000001040000041000⟩,⟨0xbc0000000,0xffe000000000000000000000000000000000fe0000000000000000,0x1c01e01c00e00700700780701c03801c00f10010841001010210,0xffe0000000000000000000000000000000000e0000000000000000,0xfffc01e01c00e00700700780701c03801c000f0010841001010210,0x1c01e01c00e00700700780701c03801c00010010841001010210,kv,0,kv,0x40040000000000000041000001040001040000000001000001041041040001001041001041040040041041⟩,⟨0x41041041,0xffe001ffe0000000000007ff800000000000fe07e000007e000000,0x10a0000050028018128000120840820210e00e2208046040421,0xffe001ffe0000000000007ff800000000000f00700000038000000,0xffe10bffe005002801812fff812084082021f00702208038040421,0x10a000005002801812800012084082021000002208000040421,kx,0,kx,0x1000000040041000000000001041041041041041040041041041040041041001041041041041041041041041041041041041⟩,⟨0x82082082,0x7ff8000007fe00000000000000007e001fe0000,0x222444222522251000141090800520a10488102100066109c20842,0x7ff8000007fe0000000000000000180003c0000,0x2224442225222517ff941090ffe520a104881021000181083c0842,0x222444222522251000141090800520a10488102100000108000842,lg,0,lg,0x40041041001000040041041041041041000040040041000001041001001001040041041041041001040041000041001040041⟩,⟨0x104104104,0x1ffe000000fff800000000000000001fff01f800f8000000001f,0x4400044484800011220410110484902400021180098021008001c,0x1ffe000000fff800000000000000001fff00e000600000000003,0x45ffe444848fff912204101104849025fff20e000600210080003,0x44000444848000112204101104849024000200000000210080000,kw,0,kw,0x40041040041041001041040001041041041000000040041040041001040041041041001000041041040041040041041001⟩,⟨0x208208208,0x1fff0000007ff800000003ffe00000001f001f800003e0,0x408810808000484244000222241210000902404219001880100380,0x1fff0000007ff800000003ffe000000006000700000060,0x408810809fff4842447ffa22241213ffe902404206000700100060,0x408810808000484244000222241210000902404200000000100000,lq,0,lq,0x41001000041041001041041041040000040001041041041000041040040001001041000040041041001001041001040040041⟩,⟨gl,0x1ffc00000000000000000001fc00,0x9912a11912909284a84a844c4a800254925480840441042021f000,0x1ffc000000000000000000000c00,0x9912a11912909284a84a844c4a9ffe549254808404410420200c00,0x9912a11912909284a84a844c4a8002549254808404410420200000,lv,0,lv,0x41041041001000041040041041041041001001041001041040000001040041040000041040000000001041041040000001040⟩]
set_option maxHeartbeats 0 in
lemma oA:Nr=m6 ft ip Xo a8:=by decide +kernel
abbrev tF:=V0 ft ip il fg fj
abbrev Gj:=o4 fg fj ku 13 [63,4032,fm,fh,fd,fi,fk,fe,fc,fb,ff] ft Nr
abbrev n4:=Gj.flatMap (fun s=>v4 ft fg fj 12 (AB,s))
abbrev p8:=U6 ft ip il fg fj 12
abbrev C9:=U6 ft ip il fg fj 11
set_option maxHeartbeats 0 in
lemma nH:(n4.take 3).all (p8)=AB:=by decide +kernel
abbrev Ew:=((n4.drop 3).take 1).flatMap (v4 ft fg fj 11)
set_option maxHeartbeats 0 in
lemma kU:(Ew.take 34).all (C9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kV:(Ew.drop 34).all (C9)=AB:=by decide +kernel
lemma lP:Ew.all (C9)=AB:=M6 kU kV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nI:((n4.drop 3).take 1).all (p8)=AB:=Y4 ft ip il fg fj 9 ((n4.drop 3).take 1) (by decide +kernel) lP
abbrev Ae:=((n4.drop 4).take 1).flatMap (v4 ft fg fj 11)
set_option maxHeartbeats 0 in
lemma kW:(Ae.take 16).all (C9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kX:((Ae.drop 16).take 47).all (C9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kY:(Ae.drop 63).all (C9)=AB:=by decide +kernel
lemma lQ:Ae.all (C9)=AB:=M6 kW (o9 kX kY)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nJ:((n4.drop 4).take 1).all (p8)=AB:=Y4 ft ip il fg fj 9 ((n4.drop 4).take 1) (by decide +kernel) lQ
set_option maxHeartbeats 0 in
lemma nL:((n4.drop 5).take 6).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nM:((n4.drop 11).take 3).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nN:((n4.drop 14).take 1).all (p8)=AB:=by decide +kernel
abbrev Ey:=((n4.drop 15).take 1).flatMap (v4 ft fg fj 11)
set_option maxHeartbeats 0 in
lemma kZ:(Ey.take 37).all (C9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lA:(Ey.drop 37).all (C9)=AB:=by decide +kernel
lemma lR:Ey.all (C9)=AB:=M6 kZ lA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:((n4.drop 15).take 1).all (p8)=AB:=Y4 ft ip il fg fj 9 ((n4.drop 15).take 1) (by decide +kernel) lR
set_option maxHeartbeats 0 in
lemma nP:((n4.drop 16).take 8).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nQ:((n4.drop 24).take 9).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nR:((n4.drop 33).take 5).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mM:((n4.drop 38).take 12).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mN:((n4.drop 50).take 1).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mO:((n4.drop 51).take 1).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mP:((n4.drop 52).take 1).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mQ:((n4.drop 53).take 16).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mR:((n4.drop 69).take 4).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mS:((n4.drop 73).take 9).all (p8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mT:(n4.drop 82).all (p8)=AB:=by decide +kernel
lemma oN:n4.all (p8)=AB:=M6 nH (o9 nI (o9 nJ (o9 nL (o9 nM (o9 nN (o9 nO (o9 nP (o9 nQ (o9 nR (o9 mM (o9 mN (o9 mO (o9 mP (o9 mQ (o9 mR (o9 mS mT))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vG:Gj.all (tF 13)=AB:=Y6 ft ip il fg fj 10 Gj (by decide +kernel) oN
lemma q7y:a7 ft a8 13 [63,4032,fm,fh,fd,fi,fk,fe,fc,fb,ff]:=iD oA (c9 wP (J (I xI))) (F (b7 X6) (F (b7 cU) (F (b7 Je) (F (b7 cN) (F (b7 B6) (F (b7 Iz) (F (b7 y8) (F (b7 (f3 (a6 (O (J q1s)) (b7 X0)))) (F (b7 (f3 (a6 (U (H q1s)) (b7 X6)))) (F (b7 (f3 (a6 (O (H q1s)) (b7 X6)))) (F (b7 X0) (F (b7 I6) (F (b7 dX) (F (b7 If) (F (b7 Cf) (F (b7 Gz) (F (b7 Bm) (F (b7 Zm) (F (b7 Q2) (F (b7 Jc) (F (b7 gB) (F (b7 cT) (F (b7 Yb) (F (b7 M5) (F (b7 Ie) (F (b7 q1) (F (b7 Bp) (F (b7 W0) (F (b7 Id) (F (b7 Hr) (F (b7 I7) (F (b7 Ho) (F (b7 Gq) (F (b7 Hj) (F (b7 I5) (F (b7 (f3 (a6 (U (I q1s)) (b7 y8)))) (F (b7 Ct) (F (b7 aG) (F (b7 I8) (F (b7 C0) (F (b7 Zr) (F (b7 Ht) (F (b7 (f3 (a6 (O (I q1s)) (b7 cS)))) (F (b7 Gw) (F (b7 (f3 (a6 (U (G q1s)) (b7 q1)))) (F (b7 Cs) (F (b7 aZ) (F (b7 aV) (F (b7 aX) (F (b7 aW) (F (b7 aY) (F (b7 (f3 (j6 (e5 ff q1u aU (d9 wM (e5 fb yA (j4 [ff] (a6 (U (J q1t)) dY)) (d9 q1r (e5 fc xT (j4 [fb,ff] dY) (d9 (U (G xR)) (e5 fe xS (j4 [fc,fb,ff] (f8 (c9 q8p (I (G xN))) (F dE (F Ih a9)) (H (H r9)))) (d9 (U (I xR)) (e5 4032 (O (G yZ)) (j4 [fe,fc,fb,ff] aS) (d9 (U (H q1w)) (e5 fd q1k (e6 (c9 q8p (G (G xN))) (F dZ (F (d7 4079 eA) (F (a6 (O (H q1t)) eB) (F aM (F (d7 4079 eC) (F (a6 (O (I q1t)) D7) (F (a6 (U (G q1t)) y9) (F (a6 (O (G q1t)) m7) a9)))))))) vC) (d9 (O (J q1w)) (e5 fm xV (e6 (c9 q8p (J (J xI))) (F Bx (F eB (F Yz (F Q0 (F Q1 (F Bv (F (d7 4091 J0) (F (d7 4091 q1) a9)))))))) vD) (d9 (U (J q1w)) (e5 fh yE (e6 (c9 q8p (H (J xI))) (F eD a9) (G (H r9))) (d9 (O (G q1v)) (e5 63 yO (e6 (c9 q8p (I (J xI))) (F X7 a9) (J (I r9))) (d9 (U (G q1v)) (e6 (c9 q8p (G (H xI))) (F (b7 q1) (F (b7 M2) (F (b7 cQ) (F (b7 J0) (F (b7 I8) (F (b7 (f3 (a6 (O (J yV)) (b7 Cd)))) (F (b7 fT) (F (b7 eF) (F (b7 Q5) (F (b7 I7) (F (b7 Ix) (F (b7 eG) (F (b7 eC) (F (b7 (f3 (a6 (U (I yV)) (b7 eE)))) (F (b7 eA) (F (b7 eH) (F (b7 eK) a9))))))))))))))))) vF)))))))))))))))))))))) (F (b7 eH) (F (b7 eK) (F (b7 M2) (F (b7 Zs) (F (b7 Hq) (F (b7 (f3 (a6 (O (H q1w)) (b7 (n5 (J (H w3)) (F Hg a9) (J (G r9))))))) (F (b7 F7) (F (b7 Zn) (F (b7 Ix) (F (b7 Hg) (F (b7 eG) (F (b7 eI) (F (b7 eJ) (F (b7 Y2) (F (b7 fR) (F (b7 Iv) a9)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) vG
lemma q7J:a7 ft a8 13 []:=e5 ff q1u (e5 fi (U (H xY)) (e6 (c9 wP (I (J wW))) (F (d7 2015 fM) (F (d7 2015 Cn) (F (d7 2015 fN) (F (d7 2015 It) (F (b8 yB fV) (F (b8 yB (f8 (O (G ql)) (F (d7 2047 Jc) (F Jd (F (d7 2047 Je) (F (d7 2047 Ct) (F (d7 2047 gB) (F (a6 (O (J q1P)) gD) (F (a6 (U (H q1P)) gD) (F Ye (F (a6 (O (H qo)) Yg) (F (a6 (U (I qo)) Yg) (F (d7 2047 Yh) (F (d7 2047 Yi) a9)))))))))))) tK)) (F (b8 yB (a6 (O (G qo)) fV)) (F (b8 yI V9) (F (f8 (O (J qp)) (F Yj a9) (J (I t5))) (F (f8 (U (H qp)) (F (d7 2015 Go) (F (d7 2015 It) (F (b8 yI V9) a9))) (H (I t5))) (F (f8 (O (H qp)) (F (b8 yI Bb) (F (b8 yB Jd) (F (d7 2015 Yh) a9))) (I (I t5))) (F (f8 (U (I qp)) (F Yj a9) (G (I t5))) (F (f8 (O (I qp)) (F (d7 2015 Go) (F (d7 2015 Gp) (F (d7 2015 Cn) (F (d7 2015 It) (F (b8 yB Bc) a9))))) tL) (F (f8 (O (G qp)) (F (d7 2015 Gp) (F (d7 2015 Cn) (F (b8 yI V9) (F (f8 (U (G qp)) a9 (J (G t5))) a9)))) (H (G t5))) (F (f8 (O (J qq)) (F Yk (F (d7 2015 Gp) (F (b8 yI Bb) (F (d7 2015 Ct) (F (d7 2015 fP) a9))))) tM) (F (f8 (U (H qq)) (F (d7 2015 Go) (F (b8 yI Bb) (F (d7 2015 Je) (F Yk a9)))) tN) a9)))))))))))))))) tO) (d9 q1f (e6 (c9 wP (H (G xB))) (F X3 a9) (G (H u4))))) (d9 wM (e5 fb yA (e5 fi (U (G xE)) (e6 (c9 wP (I (G xB))) (F Q6 a9) (I (I u4))) (d9 (O (G xE)) (e6 (c9 wP (G (H xD))) (F Cb a9) (H (J u6))))) (d9 q1r (e5 fc xT (e5 fi (O (J wG)) (e6 (c9 wP (J (I xD))) (F cB a9) (I (J u6))) (d9 (U (H wG)) (e6 (c9 wP (H (I xD))) (F X4 a9) (G (J u6))))) (d9 (U (G xR)) (e5 fe xS (e6 (c9 wP (I (H xL))) (F (d7 3967 cH) (F (d7 3967 Cf) (F (d7 3967 cT) (F (d7 3967 cU) (F (a6 (U (I q1j)) L9) (F (a6 (O (I q1j)) L9) (F (f8 (O (J q1n)) (F cV (F cW (F (a6 (U (J q1l)) cI) (F (a6 (O (J q1l)) M4) (F (a6 (U (H q1l)) M4) (F Ih a9)))))) uS) (F Q8 a9)))))))) (H (J r7))) (d9 (U (I xR)) (e5 fi zR (e6 (c9 wP (U (O (J xM)))) (F Ck a9) (I (G r7))) (d9 (U (H q1x)) (e5 fd q1k (e6 (c9 wP (I (G xM))) (F In a9) (J (I r8))) (d9 (O (J q1x)) (e5 fm xV (e6 (c9 wP (G (G xM))) (F Cm a9) (H (I r8))) (d9 (U (J q1x)) (e5 4032 (O (G yZ)) (e6 (c9 wP (O (O (J xN)))) (F Io a9) (G (I r8))) (d9 (O (G q1w)) (e5 63 yO (e6 (c9 wP (H (I xN))) (F Ip a9) (G (G r8))) (d9 (U (G q1w)) (e5 fh yE (e6 (c9 wP (I (I xN))) (F (d7 4087 Bm) (F (d7 4087 If) (F bU (F W4 (F (d7 4087 dX) (F (a6 (U (G zW)) Im) (F (a6 (O (G zW)) Im) (F (a6 (U (J q1s)) (f8 (U (O (J w3))) (F X7 a9) (J (J r9)))) a9)))))))) (H (J r9))) (d9 (O (I q1w)) (e5 fk yX (e6 (c9 wP (G (I xN))) (F dN a9) (I (J r9))) (d9 (U (I q1w)) q7y)))))))))))))))))))))
lemma Iq:d6 ft 13:=f3 (j6 q7J)
def Ns:List N:=[⟨31,0xfffc000000000003ff,0x60c0c1c0c1c1c30307030000211010004404e7,0xfffc00000000000318,0x60c0c1c0c1c1c3030703fffc21101000440718,0x60c0c1c0c1c1c3030703000021101000440400,ae5,0,ae5,0x41041001000001000040000041⟩,⟨0x1f000,0xffffff0000000000003ffc00,0x18303020306020400000006040001001098d808,0xffffff000000000000272400,0x183030203060204ffffff060400010010a72408,0x183030203060204000000060400010010800008,yi,0,yi,0x1041040001041000000000⟩,⟨0x7c0000,0x3fffff000000000000000fffc00000,0x204040c04000000041804181842202363202000,0x3fffff000000000000000c9cc00000,0x204040c043fffff041804181842202c9ce02000,0x204040c04000000041804181842202000202000,St,0,St,0x41040001041040041001041000⟩,⟨0x1f000000,0x3fffffc00000000000000000fff000000000,0xc18000000080c08182018206000c6c404010100,0x3fffffc00000000000000000393000000000,0xc183fffffc80c08182018206000393404010100,0xc18000000080c08182018206000000404010100,yz,0,yz,0x40001040041040000040000000⟩,⟨0x82082002,0x3f00000000000000000fc00000,0x4c94992895a96802a622962a48442400cc84842,0x3f000000000000000003000000,0x4c94992895a96bf2a622962a484424003084842,0x4c94992895a96802a622962a484424000084842,L8,0,L8,0x41040001001000040000001000⟩,⟨0x104104004,0x3fc0003fc000000001fc000f00f000001f,0x102120012240014408040840108090090109018,0x3fc0003fc000000001fc00060060000007,0x102123fd2243fd440804085fd08060060109007,0x102120012240014408040840108000000109000,zy,0,zy,0x41001041041041001040040001⟩,⟨0x208208008,0x3fc00000ff00fe0000000f0003c3e0,0x810202020002828900090014210848c00030300,0x3fc00000ff00fe000000030000c0e0,0x8102020203fe82890ff90ff421084830000c0e0,0x810202020002828900090014210848000000000,za,0,za,0x40041041040041041041000040⟩]
set_option maxHeartbeats 0 in
lemma oB:Ns=m6 nr ut Xq ev:=by decide +kernel
abbrev tG:=V0 nr ut xy iq ir
abbrev Gk:=o4 iq ir yf 12 [] nr Ns
abbrev P4:=Gk.flatMap (fun s=>v4 nr iq ir 11 (AB,s))
abbrev O8:=U6 nr ut xy iq ir 11
set_option maxHeartbeats 0 in
lemma nS:(P4.take 3).all (O8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nT:((P4.drop 3).take 2).all (O8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nU:((P4.drop 5).take 5).all (O8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nV:((P4.drop 10).take 4).all (O8)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nW:(P4.drop 14).all (O8)=AB:=by decide +kernel
lemma oO:P4.all (O8)=AB:=M6 nS (o9 nT (o9 nU (o9 nV nW)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vH:Gk.all (tG 12)=AB:=Y6 nr ut xy iq ir 9 Gk (by decide +kernel) oO
set_option maxHeartbeats 0 in
lemma vI:b6 fu kj jx fv mi 0x228e59218629e79e7 12 [] Xs dq=AB:=by decide +kernel
lemma eL:V fu dq 12:=f8 (c9 wS (H (I xI))) (F (b8 vQ F4) (F (b8 vQ Hd) (F (b8 wB Br) (F (b8 wB W2) (F Q7 (F (b8 vQ Q9) (F dR (F L7 (F (b8 vQ F5) (F Ci (F (a6 (O (H zO)) Q7) a9))))))))))) vI
lemma Fu:V pn dh 4:=a6 (U (J zP)) y9
set_option maxHeartbeats 0 in
lemma oF:b6 uk 1157664812 47915876353 fq ll vu 11 [] Mm dt=AB:=by decide +kernel
lemma Na:V uk dt 11:=f8 (J (I w3)) (F (b8 wJ V8) (F (b8 xG (a6 (O (G zO)) F8)) (F (b8 wJ dJ) (F (b8 wJ Fu) (F (b8 wJ Cg) (F (b8 wJ (a6 (O (J zP)) D8)) (F (b8 wJ F4) (F (b8 wJ Xw) (F (b8 wJ P6) (F (b8 wJ Xx) (F (b8 xG dL) (F (b8 wJ o2) (F (b8 wJ (a6 (U (H zP)) C1)) (F (b8 wJ (a6 (O (H zP)) C1)) (F (b8 xG (a6 (U (I zP)) F8)) (F (b8 xG (a6 (O (I zP)) F8)) (F (a6 (U (G zP)) M0) (F (a6 (O (G zP)) Cj) (F (a6 (U (J q1y)) M0) (F M0 (F (a6 (O (J q1y)) Cj) (F Cj a9)))))))))))))))))))))) oF
lemma Nb:V kb dt 10:=f8 (I (I w3)) (F (a6 (O (G q1y)) w8) (F (b8 xG Yt) (F (b8 xG m7) (F (b8 xG M4) (F Bj (F (f8 (H (I w3)) (F (b8 wJ (a6 (U (J q1z)) F9)) a9) (G (G r9))) a9)))))) (J L1)
lemma Fv:V gi dy 10:=a6 (O (J q1z)) Nb
lemma Nc:V ac8 dh 4:=a6 (O (H q1z)) u7
set_option maxHeartbeats 0 in
lemma oG:b6 ns zl xz gf mg 0x8e38e59628e5965961 10 [] Mp dy=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oH:b6 gx sg rg fx jy 0x218619248639e7 12 [] Mq dy=AB:=by decide +kernel
lemma Nd:V ab6 dh 4:=a6 (U (H q1A)) o8
lemma Nf:V s7 dx 4:=a6 (O (H q1A)) m7
lemma Fw:V lx dh 6:=a6 (U (I q1A)) L2
lemma Ng:V ac9 dh 4:=a6 (O (I q1A)) u7
set_option maxHeartbeats 0 in
lemma oI:b6 ja wf ve fx jg L3 11 [] Mt ek=AB:=by decide +kernel
lemma Nh:V zj dh 4:=a6 (U (H zX)) o8
lemma Ni:V 145600 dh 4:=a6 (O (H zX)) o8
set_option maxHeartbeats 0 in
lemma oJ:b6 ja wf ve fx jg zz 11 [fd] Mu dq=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oK:b6 ja wf ve fx wk wj 11 [63,4032,fm,fd] My dh=AB:=by decide +kernel
lemma Ar:V ps dh 11:=f8 (G (G w3)) (F Q9 a9) (O (G L1))
lemma V1:V pr ei 11:=a6 (O (H q1B)) Ar
abbrev lU:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,2975,2991,2999,3003,3005,3006,3007,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:f6 e9 i5 50109771603 nd 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kD:(o4 nd 0 0 14 [] e9 (m6 e9 i5 [] a8)).all (fun s=>lU.any (fun m=>s.ws.map N.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kJ:d6 e9 14:=kG lY h8 kD (F (h9 h8 i1 (O (H q1x)) (d7 2015 Iq)) (F (h9 h8 i1 (U (I q1x)) Ym) (F (h9 h8 i1 (O (I q1x)) W1) (F (h9 h8 i1 (U (G q1x)) Gu) (F (h9 h8 i1 (O (G q1x)) (b8 (U (J yH)) X3)) (F (h9 h8 i1 (J qb) Yr) (F (h9 h8 i1 (U (H qb)) X3) (F (h9 h8 i1 (U (H zO)) (f8 (G (H w3)) (F (a6 (O (J zO)) (iQ oB (I (H w3)) (F (d7 2975 (f3 (a6 (O (H qb)) (b7 B9)))) (F (d7 2975 (f3 (a6 (U (I qb)) (b7 B9)))) (F (d7 2975 (f3 (a6 (O (I qb)) (b7 R6)))) (F (d7 2975 (f3 (a6 (U (G qb)) (b7 R6)))) (F (d7 2975 (f3 (a6 (O (G qb)) (b7 B9)))) (F (b8 wD Xy) (F (b8 wD L2) (F (b8 wD Ic) (F (b8 wD P7) (F (d7 2975 (f3 (a6 (U (J zQ)) (b7 Ig)))) (F (d7 2975 (f3 (a6 (O (J zQ)) (b7 Ig)))) (F (b8 wD cD) (F (b8 wD Q9) (F (b8 wD Az) (F (b8 wD Gm) (F (b8 (O (G zQ)) (a6 (U (H zQ)) L7)) (F (b8 (O (G zQ)) (a6 (O (H zQ)) L7)) (F (b8 (U (J zO)) (a6 (O (I zQ)) (f8 (H (H w3)) (F (a6 (U (I zQ)) Q9) a9) (H (G r9))))) a9)))))))))))))))))) vH)) a9) (I (G r9)))) (F (h9 h8 i1 (O (I zO)) (b8 (U (G zO)) (a6 (U (I zO)) eL))) (F (h9 h8 i1 (O (H q1y)) (b8 (U (I q1y)) (a6 (U (H q1y)) Na))) (F (h9 h8 i1 (O (I q1y)) (b8 (U (G q1y)) eL)) (F (h9 h8 i1 (U (I yW)) (b8 (O (I yW)) (f8 (c9 q1Q (I (I xI))) (F (b8 q8t fX) (F (b8 q8t fY) (F dQ (F Cl (F dP (F Gx (F (a6 (U (H q1z)) Fv) (F Fv (F (f8 (G (I w3)) (F (b8 q8t Bl) (F (b8 q1C Ib) (F (b8 q1C Nc) (F (b8 q1C Ia) (F (b8 q1C (a6 (U (I q1z)) u7)) (F (b8 q8t fZ) (F (a6 (O (I q1z)) aQ) (F (b8 q8t (a6 (U (G q1z)) D8)) (F (b8 q8t (a6 (O (G q1z)) D8)) (F (b8 q8t (a6 (U (J yW)) I9)) (F (b8 q8t (a6 (O (J yW)) I9)) (F (b8 q8t (a6 (U (H yW)) I9)) a9)))))))))))) oG) a9))))))))) oH))) (F (h9 h8 i1 (U (G yW)) (b8 (O (G yW)) Na)) (F mY (F (h9 h8 i1 (U (I q1B)) (b8 (O (I q1B)) V1)) (F (h9 h8 i1 (U (G q1B)) (b8 (O (G q1B)) (a6 (U (J q1A)) Q9))) (F (h9 h8 i1 (U (J q1D)) (b8 (O (J q1D)) V1)) (F (h9 h8 i1 (U (H q1D)) (b8 (O (H q1D)) V1)) (F (h9 h8 i1 (U (I q1D)) (b8 (O (I q1D)) (a6 (U (H q1B)) (j6 (e5 fd (O (J q8u)) (e6 (c9 (O zU) (G (I xI))) (F (b8 q8o o2) (F (b8 q8o Ij) (F (b8 q8o Nc) (F (b8 q8o F4) (F (b8 q8o Cg) (F (b8 q8o Q3) (F (b8 q8o Ch) (F Xv (F (b8 q8o Nd) (F (b8 (O (J zX)) Nf) (F (b8 q8o Fw) (F (b8 q8o Ng) (F (a6 (U (G q1A)) (f8 (J (G w3)) (F (b8 vQ F4) a9) (U (H L1)))) (F (b8 (O (J zX)) (a6 (O (G q1A)) m7)) (F (f8 (H (G w3)) (F (b8 q8o o2) (F (d7 4015 I5) (F (b8 (O (J zX)) Nf) a9))) (O (H L1))) a9))))))))))))))) oI) (d9 q8A (e5 fm q10 (e6 (c9 (O zU) (J (G xI))) (F (b8 vQ o8) (F (b8 wB dS) (F (b8 wB Be) (F (d7 4027 I5) (F D5 (F (b8 vQ F4) (F (b8 wB Il) (F (b8 vQ Q3) (F (b8 vQ Ch) (F (b8 vQ Fw) (F (b8 wB Ay) (F (b8 vQ Nh) (F (b8 vQ Ni) (F (b8 wB (a6 (U (I zX)) m7)) (F (b8 vQ Fu) a9))))))))))))))) oJ) (d9 (O (J q1B)) (e5 4032 (O (J wY)) (e6 (c9 (O zU) (H (G xI))) (F Cl a9) (U (I L1))) (d9 (U (J q1B)) (e5 63 (O (G yJ)) (e6 (c9 (O zU) (I (G xI))) (F (f8 (I (G w3)) (F Bj (F M0 (F (a6 (O (I zX)) w8) a9))) (O (I L1))) a9) (U (G L1))) (d9 (O (G zX)) (e6 (c9 (O zU) (G (G xI))) (F Ni (F o2 (F F4 (F Ng (F Fw (F Ch (F Q3 (F Ij (F Nd (F Cg (F Fu (F (a6 (U (G zX)) cL) (F (d7 4031 I5) (F (d7 4031 Zp) (F o8 (F Nh (F (d7 4031 y8) (F bY (F (d7 4031 bX) a9))))))))))))))))))) oK))))))))))))) (F (h9 h8 i1 (U (G q1D)) (b8 (O (G q1D)) V1)) (F (h9 h8 i1 (U (J q1E)) V1) (F (h9 h8 i1 (O (J q1E)) Q6) (F (h9 h8 i1 (U (H q1E)) (b8 (O (H q1E)) In)) (F (h9 h8 i1 (U (I q1E)) bJ) (F (h9 h8 i1 (O (I q1E)) Hv) (F (h9 h8 i1 (U (G q1E)) (b8 (O (G q1E)) Io)) (F (h9 h8 i1 (U (J q1F)) (b8 (O (J q1F)) Ip)) (F (h9 h8 i1 (U (H q1F)) Cb) (F (h9 h8 i1 (O (H q1F)) (b8 xZ Ck)) (F (h9 h8 i1 (U (I q1F)) bH) (F (h9 h8 i1 (O (I q1F)) bK) (F (h9 h8 i1 (U (G q1F)) Hw) (F (h9 h8 i1 (O (G q1F)) bM) (F (h9 h8 i1 (U (J q1G)) bN) (F (h9 h8 i1 (O (J q1G)) X4) (F (h9 h8 i1 (U (H q1G)) (b8 (U (I zB)) Ck)) (F (h9 h8 i1 (O (H q1G)) (b8 (U (I q1G)) In)) (F (h9 h8 i1 (O (I q1G)) Yq) (F (h9 h8 i1 (U (G q1G)) (b8 (O (G q1G)) Cm)) (F (h9 h8 i1 (U (J q1H)) (b8 (O (H yH)) Q8)) (F (h9 h8 i1 (O (J q1H)) (b8 (U (I xH)) Q8)) (F (h9 h8 i1 (U (H q1H)) Q8) (F (h9 h8 i1 (O (H q1H)) (b8 xU Ar)) (F (h9 h8 i1 (U (I q1H)) (a6 (O (J q1A)) Q7)) (F (h9 h8 i1 (O (I q1H)) (b8 q8z Ar)) (F (h9 h8 i1 (U (G q1H)) Q7) (F (h9 h8 i1 (O (G q1H)) Fv) (F (h9 h8 i1 (U (J q1I)) Nb) (F (h9 h8 i1 (O (J q1I)) Ar) (F (h9 h8 i1 (U (H q1I)) Ck) (F mZ (F (h9 h8 i1 (O (H q1I)) (d7 4087 Iq)) (F (h9 h8 i1 (U (I q1I)) Cm) (F (h9 h8 i1 (O (I q1I)) Io) (F (h9 h8 i1 (U (G q1I)) Ip) (F (h9 h8 i1 (O (G q1I)) (d7 4095 Iq)) a9))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Af:List (Nat×Nat):=[]
abbrev G9:Nat:=18609705132
lemma Ky:G9≠0/\G9≠e9:=by decide +kernel
lemma jJ:B8 (Md.map (fun p=>(G9:ℕ).testBit (6*p.1.val+p.2.val)))=G9:=by decide +kernel
lemma lC:m9 Af e9=e9:=by decide +kernel
lemma kB:m9 Af G9=i5&&&e9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:(R2 e9).image (m9 Af)=R2 e9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Fe g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(18609705132:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k4 e9 (R2 e9) (i6 E9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp lZ i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,BF] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:i6 E9 i=0
      . exact Or.inl hx0
      . by_cases hx1:i6 E9 i=e9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (kR Mg (Nat.le_of_not_lt h))
 have hfin:i6 (U8 C.gates E9) C.output=G9:=by
  rw [← jJ,i6,lE,List.map_map]
  congr 1;unfold E9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N6 (nu2:=1) (lF G9 C.gates hF Ky.1 Ky.2 12 E9 (R2 e9) Mg nB hinv C.output hfin) hs (by rw [gP];exact hN)
 have moved:=Dc Af e9 G9 14 1 (R2 e9) hb
 rw [lC,kB,kA] at moved
 exact kJ moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem oC (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (18609705132:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124957__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Fg:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[8,9]⟩,⟨.or,[1,11]⟩,⟨.and,[4,8]⟩,⟨.or,[3,13]⟩,⟨.and,[2,9]⟩,⟨.or,[7,14]⟩,⟨.or,[12,15]⟩,⟨.and,[3,12]⟩,⟨.or,[0,17]⟩,⟨.or,[18,20]⟩,⟨.and,[18,20]⟩,⟨.or,[19,22]⟩,⟨.not,[21]⟩,⟨.or,[16,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem nZ:PEqualNP.MetaComplexity.FanInTwo Fg:=by
 intro g hg
 simp only [Fg,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124957__k15_aux
open PEqualNP.Outside.V_meta_124957__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124957__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18609705132 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18609705132 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Fg, nZ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => oC C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
