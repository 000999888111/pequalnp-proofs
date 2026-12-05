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
namespace PEqualNP.Outside.V_meta_124962__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, false_and → BD, and_eq_true → BJ, or_eq_false_iff → BN, toNat_true → BO, or_false → CD, and_true → CE, and_self → CF
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BC, and_zero → BT, le_succ_of_le → BZ, zero_or → CA, xor_assoc → CC, mul → CG, beq_refl → CH, pow → CI
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, getD_cons_zero → AZ, getD_cons_succ → BA, append_of_mem → BB, any_eq_false → BE, contains_iff_mem → BF, getElem?_eq_none → BG, mem_append_right → BH, mem_flatMap → BK, reverse_nil → BL, perm_middle → BM, toFinset_cons → BV, mem_singleton → BW, mem_toFinset → BX, getElem?_map → CB
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BP, notMem_empty → BQ, empty_subset → BR, image_insert → BS, insert_comm → BU, mem_filter → BY
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
lemma ac:(AB=AC)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=AC)=(a=AC\/b=AC):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=AC)↔(a=AC/\b=AC):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=AC)=(a=AC/\b=AC):=BJ a b
lemma ag:(!AC)=AB:=rfl
lemma ah:(!AB)=AC:=rfl
lemma ai(b:Bool):(AC&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(AC||b)=AC:=Bool.true_or b
lemma ak(b:Bool):(AB||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aq(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ar{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma au{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=BX
lemma aw{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aF{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma ba{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bb{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=BY
lemma bc{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bd(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma be(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bf(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bg(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bh{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bj(b:Bool):(b&&AB)=AB:=Bool.and_false b
lemma bk{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bl{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AC)↔∀x∈l,p x=AC:=List.all_eq_true
lemma bm{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AC↔a∈l:=BF
lemma bn{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bo{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bp{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bq{α:Type*}{l:List α}{p:α->Bool}:l.any p=AC↔∃x∈l,p x=AC:=List.any_eq_true
lemma br{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bs{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bt{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AC:=List.mem_filter
lemma bu{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bv{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bw{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bx{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma bz{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma bL{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma bR{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ca{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cb(b:Bool):((!b)=AC)=(b=AB):=Bool.not_eq_true' b
lemma cc{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cd(x:ℕ):x&&&x=x:=Nat.and_self x
lemma ce(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cf(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cg(i:ℕ):(0:ℕ).testBit i=AB:=Nat.zero_testBit i
lemma ch{α:Type*}(l:List α):[]++l=l:=rfl
lemma ci{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cj{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma ck(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cl{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cm{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cn{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma co{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cp{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cq{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cr{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma cs{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma ct{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cu{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cv{b:Bool}:b=AB↔b≠AC:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ab α) (uop:α->ab α) (goal:α)
def l7:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l7 k (nu - 1) (insert z av))
def n9:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n9 u (un - 1) (insert z d) av)
def X1 (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q1 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,X1 bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q1 bop uop AB s z s'/\i9 nu zs s') \/
   (0 < nu/\q1 bop uop AC s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma I2 {k e d:ℕ} {o:ab α} (h:l7 bop uop goal k e o) (g:e<=d):l7 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma L6 {k n c nu2:ℕ} {f:ab α} (h:l7 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l7 bop uop goal n nu2 f:=by
 have i:l7 bop uop goal k nu2 f:=I2 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I3 {k nu:ℕ} {f e:ab α} (h:l7 bop uop goal k nu f) (c:f ⊆ e):l7 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bx z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bx z c)⟩)
lemma At {u un:ℕ} {d j i:ab α} (h:n9 bop uop u un d j) (f:i ⊆ j):n9 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Hh {u un m f:ℕ} {d r:ab α} (p:n9 bop uop u un d r) (s:l7 bop uop goal m f r):l7 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using I2 (I3 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Gr {u un:ℕ} {c d:ab α} (h:n9 bop uop u un c d):n9 bop uop (u+1) un c d:=inl h
lemma Gu {u un:ℕ} {d g:ab α} (h:n9 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n9 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bx z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Gv {u un:ℕ} {d m:ab α} (h:n9 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n9 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bx z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Gk {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:n9 bop uop u un h s) (p:q1 bop uop e s z m):n9 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ ci;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bp _ (by simp);have q:b ∈ s:=c ▸ bp _ (by simp);simpa using At (Gu o l q j i) (bx z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bp _ (by simp);simpa using At (Gv o l i) (bx z d)
lemma Gl {d c:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal d g s) (i:d<=c):i9 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Hd {k nu:ℕ} {l:ab α} (h:l7 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,i9 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BZ d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BZ d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases ba.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (ba.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:=({a,b}:ab α) ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BZ d,t,sub,Gl g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases ba.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (ba.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:={a} ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
lemma Gc {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):l7 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact ct goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bp _ (by simp),
     b,c ▸ bp _ (by simp),o,z,l,I3 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bp _ (by simp),z,l,I3 m e⟩)
lemma q6 {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bo _ j);have i:=l f;rw[bn e] at i;have m:=bz ({a,b}:ab α) c;have o:=cl a {b};simp only[bw] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bo _ j);have i:=l f;rw[bn e] at i;have m:=bz ({a}:ab α) c;simp only[bw,aF] at m ⊢;omega
lemma Wr (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bp _ (by simp),q⟩
      . exact ⟨b,bp _ (by simp),p⟩
    . exact ⟨w,bo _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . exact ⟨a,bp _ (by simp),f a w l i⟩
    . exact ⟨w,bo _ c,i⟩
lemma Ws (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:i9 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases ba.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bp _ (by simp),q⟩
      . exact ⟨b,bp _ (by simp),p⟩
    . exact ⟨w,bo _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Az (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bo _ m);have l:=q6 f;rw[bn e] at l;have o:=bz ({a,b}:ab α) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bn e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases ba.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bp _ (by simp),ha⟩
      . exact ⟨b,bp _ (by simp),y⟩
    . exact ⟨w,bo _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bo _ m);have l:=q6 f;rw[bn e] at l;have o:=bz ({a}:ab α) c;simp only[bw,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def Q1 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,X1 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (Q1 bop uop AB ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\Q1 bop uop AC ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop goal}
lemma o7 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:n4 bop uop goal nu p j s):i9 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma Wy {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:n4 bop uop goal nu m i s) (l:s.card=i.length+1):n4 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bo _ q);have o:=q6 (o7 f);rw[bn e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bz ({a,b}:ab ℕ) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bn e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bo _ q);have o:=q6 (o7 f);rw[bn e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bz ({a}:ab ℕ) c;rw[j] at l;simp only[bw,aF] at t l;omega
lemma Yc {o m:aa} {s0 s1 i4:ab ℕ} {c j:ℕ} (h1:q1 bop uop o s0 c s1) (h2:q1 bop uop m s1 j i4) (b2:¬ Q1 bop uop m c s1 j i4):(∃ d2 ⊆ s0,q1 bop uop o d2 c i4)\/(j < c/\∃ sm,q1 bop uop m s0 j sm/\q1 bop uop o sm c i4):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bL _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=co (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bL _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BP z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bo _ t)
 have d:r1=A2 ∪ Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2 ∪ Q):=by
   have:insert c r1=A2 ∪ insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[ba,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AM t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1 ∪ Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AN ci
   . intro t;exact i (l ▸ (AN (d ▸ ci)) t)
   . ext x;simp only[AX,ba];constructor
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
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases ba.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ ci)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BU]
def M6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\M6 xs ys)
 | _,_=>False
lemma Wx (c:W ℕ) {e d:W ℕ} (h:M6 e d):M6 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma Yq:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ M6 m h:=by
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
def u9 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q1 bop uop AB s0 z sm/\u9 bop uop un zs sm s) \/
   (0 < un/\q1 bop uop AC s0 z sm/\u9 bop uop (un - 1) zs sm s)
lemma Xk {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:u9 bop uop d p f l) (s:u9 bop uop e q l j):u9 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma Yd {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:u9 bop uop un p f e) (g:q1 bop uop c e z d):u9 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply Xk h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma Wj {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:u9 bop uop d p f j) (r:i9 bop uop goal e q j):i9 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma Wu {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:u9 bop uop un p r s):n9 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   n9 bop uop u d f o->u9 bop uop c p o l ->
   n9 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Gk q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Gk q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma Wn:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),u9 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\u9 bop uop c L e d/\q1 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ch] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BO];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma Xi {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ i9 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,i9 bop uop goal o ys l3)->¬ M6 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->u9 bop uop h m s0 s->i9 bop uop goal f l s->n4 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    q1 bop uop p s z2 c ->
    i9 bop uop goal i l c ->
    Q1 bop uop p (m.getLastD 0) s z2 c /\
    n4 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:Q1 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,i4,hz,hs,s1⟩;exact ⟨A,m0,i4,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      Wn d.reverse h z1 s0 s (hp ▸ b0)
     rcases Yc o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n9 bop uop d.reverse.length e1 d3 l3 :=
        At (Wu p0 a0) e4
       have a2:i9 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BO];omega,q,by simpa using e⟩⟩
       have l1:l7 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Gc a2
       have h0:l7 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        I2 (Hh k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Hd h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:i9 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:i9 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BO];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BO];omega,d1,by simpa using h1⟩⟩
       have e3:i9 bop uop goal o ys s0 :=
        Gl (Wj a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:M6 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact Wx d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u9 bop uop (h+p.toNat) (m++[z2]) s0 c:=Yd b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma He {k nu:ℕ} {g:ab ℕ} (h:l7 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n4 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Hd h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  Yq t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=Xi y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma aL {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma We {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 aL L f c e d
lemma b7 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aN {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma U8 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bs g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma aT {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma j5 (a b:ℕ):land a b=a&&&b:=rfl
lemma j2 (a b:ℕ):lor a b=a|||b:=rfl
lemma x7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma o3 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma W1 (x l:ℕ):d9 x l=(x/64^l) % 64:=by
 unfold d9;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma q8 (x:ℕ):d9 x 0=x % 64:=by rw[W1];simp
lemma q7 (x l:ℕ):d9 x (l+1)=d9 (x/64) l:=by rw[W1,W1,Nat.div_div_eq_div_mul,ce,cf]
lemma B6 (x y l:ℕ):d9 (x&&&y) l=d9 x l&&&d9 y l:=by unfold d9;apply ao;intro r;simp only[al,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma A4 (x y l:ℕ):d9 (x|||y) l=d9 x l|||d9 y l:=by unfold d9;apply ao;intro r;simp only[al,an,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Aw:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 x l+d9 y l < 64)->x+y < 64^L/\∀ l < L,d9 (x+y) l=d9 x l+d9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using o);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using j);have h0:x % 64+y % 64 < 64:=by simpa[q8] using c 0 (AH L)
  have d:∀ l < L,d9 (x/64) l+d9 (y/64) l < 64:=fun l h=>by
   simpa[q7] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ce,cf]
    omega
  . cases l with
    | zero=>rw[q8,q8,q8,f]
    | succ l=>rw[q7,q7,q7,g];exact e l (cs h)
lemma p6:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 y l<=d9 x l)->x - y < 64^L/\∀ l < L,d9 (x - y) l=d9 x l - d9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using m);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using q);have h0:y % 64<=x % 64:=by simpa[q8] using g 0 (AH L)
  have c:∀ l < L,d9 (y/64) l<=d9 (x/64) l:=fun l e=>by
   simpa[q7] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d9 b l<=d9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cc (by simpa[ce,cf] using v);have hb':b/64 < 64^k:=cc (by simpa[ce,cf] using t);have hhd:b % 64<=a % 64:=by simpa[q8] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q7] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q8,q8,q8,f]
  | succ l=>rw[q7,q7,q7,j];exact d l (cs e)
def j7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j7 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma C9:∀ (L x:ℕ),x < 64^L->(x&&&j7 L=j7 L<->∀ l < L,32<=d9 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[j7]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using j)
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
  rw[d];unfold j7;have t:(32+64*j7 L) % 64=32:=by omega
  have y:(32+64*j7 L)/64=j7 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q8];exact z
    | succ l=>rw[q7];exact m l (cs p)
  . intro h;exact ⟨by simpa[q8] using h 0 (AH L),
     fun l p=>by simpa[q7] using h (l+1) (AY p)⟩
lemma V2 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d9 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m2],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (bR _ m));have i:32+K - p.2 < 64:=by omega
  unfold m2;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,ce,cf];omega
  . cases l with
    | zero=>rw[q8];simp only[AZ];omega
    | succ l =>
     rw[q7];have f:((32+K - p.2)+64*m2 K d)/64=m2 K d:=by omega
     rw[f];simpa[BA] using e l (cs h)
lemma y5 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Cl {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma W2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yy {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xr {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Ye {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Yz {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zc {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma w3 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def t6:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*t6 n
lemma Gb (L l:ℕ) (e:l < L):d9 (t6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold t6;cases l with
  | zero=>rw[q8];omega
  | succ l =>
   rw[q7];have c:(1+64*t6 L)/64=t6 L:=by omega
   rw[c];exact d l (cs e)
lemma Wm (L:ℕ):j7 L=32*t6 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold j7 t6;rw[c];omega
lemma Xx (L:ℕ):shiftRight (j7 L) 5=t6 L:=by
 change (j7 L)>>>5=t6 L;rw[Nat.shiftRight_eq_div_pow,Wm];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma If (x y l:ℕ):d9 (x^^^y) l=d9 x l^^^d9 y l:=by unfold d9;apply ao;intro r;simp only[al,aq,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Xs:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 x l=d9 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using e);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using d);have h0:x % 64=y % 64:=by simpa[q8] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q7] using c (l+1) (AY h))
  omega
lemma Zd {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Zo {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma V4 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cc (by simpa[ce,cf] using e);have hy':y/2 < 2^k:=cc (by simpa[ce,cf] using d);have hih:=g (x/2) (y/2) hx' hy'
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
lemma K5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V4 (a&&&b) a
lemma Ba (a b:ℕ):a&&&b<=b:=by rw[bg];exact K5 b a
lemma Cc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact V4 a b
end BitPacked
section MaskOps
def g1 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def j8 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma aP (M a b:ℕ):g1 M a b=g1 M b a:=by simp[g1,bg,be,Finset.pair_comm]
lemma D2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G3 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L5 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma Q2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Gw {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:j8 c o (a&&&c)) (p:j8 c o (b&&&c)) (q:z ∈ g1 M a b):j8 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ g1 c t s):=by
 simp only[g1,bb,ba,bc] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D2] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bg,D2];simpa[cd] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bf,cd];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cd];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
     . rw[G3] at l f ⊢;rcases r with j | i | e
       . left;rw[j,CA];exact p
       . rw[i,be,Q2 (by rw[bf,cd])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,ck];exact inr (inr e)
         . rw[g,Q2 (by rw[bf,cd])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
lemma Gx {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:j8 c h (a&&&c)) (i:z ∈ g7 M a):j8 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g7 c o):=by
 simp only[g7,bb,bc] at i;rcases i with ⟨rfl,_⟩;rw[L5 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,bb.mpr ⟨ct _,l,j⟩⟩
def i2 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma D1 (c w:ℕ):i2 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold i2;simp
lemma Bt {d x y:ℕ} {c:ab ℕ} (h:j8 d c y):j8 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma V0 {c a b z:ℕ} {h:ab ℕ} (d:i2 c a=AC) (e:j8 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j8 c h (z&&&c):=by
 rcases (D1 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D2,g];exact inl (by simp)
 . rw[G3,g,CA];exact e
 . rw[D2,f,bg,bf,cd];exact e
 . rw[G3,f,be,Q2 (by rw[bf,cd])];exact inr (inl rfl)
lemma Ar {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),i9 (g1 M) (g7 M) f nu zs s->(∀ w ∈ s,j8 d t (w&&&d))->∃ m,m+(s.filter (fun w=>i2 d w=AC)).card<=zs.length/\l7 (g1 d) (g7 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:i2 d f=AB:=by cases h:i2 d f;rfl;exact ((D1 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>i2 d w=AC)=∅:=by ext x;simp only[bb,bc,BQ,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (ct _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,j8 d t (w&&&d))->∀ w ∈ insert z c,j8 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (ba.mp hw).elim (fun he=>he ▸ inr (inr (bL _ _))) (fun k1=>Bt (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bo _ hm);have e:∀ w ∈ c,j8 d t (w&&&d):=fun w hw=>p w (hs ▸ bo _ hw);have o:=p a (hs ▸ bp _ (by simp));have a1:=p b (hs ▸ bp _ (by simp))
    have g:(s.filter (fun w=>i2 d w=AC)).card <= (c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0)+(if i2 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bz (({a,b}:ab ℕ).filter (fun w=>i2 d w=AC)) (c.filter (fun w=>i2 d w=AC))
     have k2:(({a,b}:ab ℕ).filter (fun w=>i2 d w=AC)).card <= (if i2 d a=AC then 1 else 0)+(if i2 d b=AC then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cl _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>i2 d w=AC)).card=(c.filter (fun w=>i2 d w=AC)).card+(if i2 d z=AC then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bn (fun hm=>d2 (bb.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[g1] using (bb.mp hz).1
    have v:i2 d a=AC->i2 d b=AC->i2 d z=AC:=fun j l=>by
     rw[D1] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D2];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[G3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:i2 d a=AC\/i2 d b=AC\/i2 d z=AC
    . have i:j8 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact V0 j a1 d3
       . exact V0 l o (d3.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be])))
       . exact ((D1 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:i2 d a<;>cases l:i2 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cv.mpr j,cv.mpr l,cv.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Gw t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bo _ hm);have e:∀ w ∈ c,j8 d t (w&&&d):=fun w hw=>p w (hs ▸ bo _ hw);have o:=p a (hs ▸ bp _ (by simp));have e3:z=M^^^a:=bc.mp (bb.mp hz).1
    have q:i2 d z=i2 d a:=by
     rw[e3,Bool.eq_iff_iff,D1,D1,L5 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CC] using congrArg (d^^^·) h0;left;simpa[<- CC] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>i2 d w=AC)).card <= (c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bz (if i2 d a=AC then {a} else ∅) (c.filter (fun w=>i2 d w=AC));split_ifs at hu ⊢<;>simp only[bw,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>i2 d w=AC)).card=(c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bn (fun hm=>d2 (bb.mp hm).1);simp
    by_cases j:i2 d a=AC
    . have i:j8 d t (z&&&d):=((D1 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,I2 r (by omega)⟩
    . rcases Gx c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,I2 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def B2:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*B2 l
lemma By (l:W aa) (i:ℕ):(B2 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[B2]
 | cons b l c =>
  cases i with
  | zero=>simp only[B2,Nat.testBit_zero,AZ];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BA,<- c i];congr 1;simp only[B2];cases b
   . simp
   . simp;omega
lemma Y9 (w p:ℕ):beq (land w (CI 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def u7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CG 2 ih)) (CG 2 ih) (beq (land w (CI 2 pq.1)) 0)) d
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CG 2 ih)) (CG 2 ih) (beq (land w (CI 2 pq.2)) 0)) d
lemma iC (c:W (ℕ×ℕ)) (w:ℕ):u7 c w=B2 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CG 2 (u7 e w))) (CG 2 (u7 e w)) (beq (land w (CI 2 d.1)) 0)=_;rw[Y9,f,br,B2];cases w.testBit d.1<;>simp
lemma iB (c:W (ℕ×ℕ)) (w:ℕ):u6 c w=B2 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CG 2 (u6 e w))) (CG 2 (u6 e w)) (beq (land w (CI 2 d.2)) 0)=_;rw[Y9,f,br,B2];cases w.testBit d.2<;>simp
lemma Ht {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cm,CB];by_cases h:r < l.length<;>simp[h]
lemma w5 (c:W (ℕ×ℕ)) (w r:ℕ):(u7 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[iC,By,Ht]
lemma w4 (c:W (ℕ×ℕ)) (w r:ℕ):(u6 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[iB,By,Ht]
lemma bB (c:W (ℕ×ℕ)) (a b:ℕ):u7 c (a&&&b)=u7 c a&&&u7 c b:=by apply ao;intro r;rw[al,w5,w5,w5];split_ifs<;>simp
lemma bS (c:W (ℕ×ℕ)) (a b:ℕ):u7 c (a|||b)=u7 c a|||u7 c b:=by apply ao;intro r;rw[an,w5,w5,w5];split_ifs<;>simp
lemma aZ (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a&&&b)=u6 c a&&&u6 c b:=by apply ao;intro r;rw[al,w4,w4,w4];split_ifs<;>simp
lemma bM (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a|||b)=u6 c a|||u6 c b:=by apply ao;intro r;rw[an,w4,w4,w4];split_ifs<;>simp
lemma bC {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):u7 c (M^^^a)=(2^c.length - 1)^^^u7 c a:=by
 apply ao;intro r;rw[aq,ap,w5,w5];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
lemma bA {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):u6 c (M^^^a)=(2^c.length - 1)^^^u6 c a:=by
 apply ao;intro r;rw[aq,ap,w4,w4];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
def Q8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ce (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v4 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ce (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ce (p,q)).map fun q=>(p,q))
lemma Be (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v4 M c d<->g ∈ Q8 M c d:=by
 simp only[v4,Q8,bh,BK,ar,bt];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Ce (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Bo (M c:ℕ) (e:W ℕ):∀ f ∈ v4 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Be] at d;simp only[Q8,BK,ar,bt,af,cb] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure j1 where
 ls:ℕ
 pz:ℕ
 ws:W N
 deriving DecidableEq
inductive b8 where
 | nil:b8
 | cons:N->ℕ->ℕ->ℕ->ℕ->b8->b8
section FastEval
lemma i7 {α}(a b:α):(if True then a else b)=a:=rfl
lemma k7 {α}(a b:α):(if AB=AC then a else b)=b:=rfl
def U3 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Df {α:Type}(n:ℕ)(f:ℕ->α):U3 n f=f n:=rfl
lemma i1 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma bK (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma Bp {c t:aa}(h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma Ze {c t:aa}(e:c=AC)(d:t=AC):AA AB t c=AC:=by rw[e];exact d
def m7 (a b c d:ℕ):aa:=AA (AA (AA (AA AC AB (ble d a)) AC (beq c a)) AC (beq b a)) AC (beq a 0)
def E1 (a b c:ℕ):aa:=AA (AA (AA AC AB (ble c a)) AC (beq b a)) AC (beq a 0)
lemma bE (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):m7 c a b s=AC:=by unfold m7;simp only[o3];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=AB:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma aS (c a s:ℕ)(h:c=0\/c=a\/c < s):E1 c a s=AC:=by unfold E1;simp only[o3];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=AB:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma W4 (c a b s:ℕ):m7 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by unfold m7;simp only[o3];by_cases i:beq c 0=AC;{simp[beq_eq.mp i]};{simp only[i,k7];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=AC;{simp[beq_eq.mp h]};{simp only[h,k7];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=AC;{simp[beq_eq.mp g]};{simp only[g,k7];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=AC:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def f9 (b:aa)(a:N):ℕ:=AA a.s0 a.s1 b
def c6 (c:aa)(b:W N):ℕ:=AG 0 (fun d _ a=>lor (f9 c d) a) b
lemma G5 (d:aa):c6 d []=0:=rfl
lemma v3 (d:aa)(w:N)(c:W N):c6 d (w::c)=(f9 d w)|||c6 d c:=rfl
lemma B7 (d:aa)(c e:W N):c6 d (c++e)=c6 d c|||c6 d e:=by induction c with | nil=>simp[G5] | cons x xs f=>simp[v3,f,bd]
lemma Q0 (d:aa)(l:W N):c6 d l.reverse=c6 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,B7,c,v3,v3,G5,ck,be]
lemma n6 (d:aa)(c:W N)(r:ℕ):(c6 d c).testBit r=c.any (fun w=>(f9 d w).testBit r):=by induction c with | nil=>simp[G5] | cons w c e=>simp[v3,e]
def c4 (b:W N):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def d7 (b:W N):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
def M8 (a:aa):W N->W ℕ | []=>[] | _::tl=>let d:=M8 a tl;match tl,d with | [],_=>[0] | w2::_,i4::_=>lor (f9 a w2) i4::d | _,[]=>[0]
lemma Zt (d:aa):∀ c:W N,M8 d c=match c with | []=>[] | _::e=>c6 d e::M8 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold M8};simp only[f];rfl}}
lemma m9 (c:W N):c4 c=c6 AB c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (c4 c)=lor w.s0 (c6 AB c);rw[d]
lemma M2 (c:W N):d7 c=c6 AC c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (d7 c)=lor w.s1 (c6 AC c);rw[d]
def j3:W N->ℕ | []=>0 | w::tl=>lor w.tt (j3 tl)
lemma P2 {w:N}{c:W N}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=AC):(j3 c).testBit r=AC:=by induction c with | nil=>cases e | cons x tl f =>{simp only[j3,j2,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Hl {w:N}{e:W N}(d:w ∈ e):w.tt<=j3 e :=
 Cc (fun _ c=>P2 d c)
lemma Yg {x:ℕ}{w:N}{f:W N}(e:w ∈ f):lor x w.tt<=lor x (j3 f) :=
 Cc fun r h=>by
  simp only[j2,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (P2 e d)
lemma Yh {a b:N}{g:W N}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=j3 g :=
 Cc fun r h=>by
  simp only[j2,an,ad] at h
  rcases h with f | e
  . exact P2 d f
  . exact P2 c e
def g5:W N->ℕ | []=>0 | w::tl=>w.s1|||g5 tl
def d6:W N->ℕ | []=>0 | w::tl=>(w.s1&&&g5 tl)|||d6 tl
lemma V8 (c d:W N):g5 (c++d)=g5 c|||g5 d:=by induction c with | nil=>simp[g5] | cons w tl e=>simp[g5,e,bd]
lemma Bx (d c:W N):d6 (d++c)=(g5 d&&&g5 c)|||d6 d|||d6 c:=by induction d with | nil=>simp[g5,d6] | cons w e f=>simp only[ca,d6,g5,V8,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>cases (d6 e).testBit r<;>cases (d6 c).testBit r<;>rfl
lemma Bs (l:W N):g5 l.reverse=g5 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,V8,c];simp[g5,be]
lemma B5 (c:W N):g5 c=d7 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||g5 d=lor w.s1 (d7 d);rw[e];rfl
lemma Hz (l:W N):d6 l.reverse=d6 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Bx,Bs,c];simp only[g5,d6,ck,BT];rw[bg,be]
lemma Bv (c:W N)(r:ℕ):(g5 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[g5] | cons w tl d=>simp[g5,d]
lemma K4 (i:W N)(r:ℕ):(d6 i).testBit r=AB->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AC->t.s1.testBit r=AC->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[d6,an,al,BN,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(g5 q).testBit r=AC:=by{rw[Bv,bq];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(g5 q).testBit r=AC:=by{rw[Bv,bq];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def z4 (d:W N)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma D3 (c:W N):∀ s d k,z4 c s d k=k (s|||g5 c) (d|||(s&&&g5 c)|||d6 c):=by induction c with | nil=>intro s d k;simp[z4,g5,d6] | cons w e f =>{intro s d k;change z4 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[g5,j2,bd]};{simp only[g5,d6,j2,j5];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>rfl}}
def k6 (a:ℕ)(b:N):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def C0 (a:ℕ)(b:N):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def n2 (d:ℕ):W N->ℕ | []=>0 | w::tl=>C0 d w|||n2 d tl
lemma Hk (c:ℕ)(d e:W N):n2 c (d++e)=n2 c d|||n2 c e:=by induction d with | nil=>simp[n2] | cons w tl f=>simp[n2,f,bd]
lemma Yf (c:ℕ)(l:W N):n2 c l.reverse=n2 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Hk,d];simp[n2,be]
lemma Yk (c:ℕ)(d:W N)(r:ℕ):(n2 c d).testBit r=d.any (fun w=>(C0 c w).testBit r):=by induction d with | nil=>simp[n2] | cons w tl e=>simp[n2,e]
def n1 (b:ℕ)(e:W N)(a:ℕ)(f:ℕ->aa):aa:=AG f (fun d _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Bw (c:ℕ)(e:W N):∀ d k,n1 c e d k=(e.all (k6 c)&&k (d|||n2 c e)):=by induction e with | nil=>intro d k;simp[n1,n2] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AB (n1 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n1 c f (lor d w.a0) k) (n1 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[o3,g,all_cons,k6,C0,n2,j2,bd];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def k9 (a:ℕ)(c:W N):aa:=z4 c 0 0 fun _ e=>let b:=xor a e;n1 b c 0 fun d=>beq d a
lemma L9 (c:ℕ)(d:W N):k9 c d=(d.all (k6 (c^^^d6 d))&&beq (n2 (c^^^d6 d) d) c):=by unfold k9;rw[D3,Bw];simp
def z5 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) AC (beq (lor f d) b)) AC (beq (lor e c) b)) AC (beq (lor e d) b)
def d4 (c b a:W N):W N:=c.reverse++(b.reverse++a)
def J7 (d:ℕ)(b:W N):aa:=AG AB (fun c _ a=>AA a AC (beq d c.tt)) b
lemma W9 (z:ℕ)(c:W N):J7 z c=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (J7 z d) AC (beq z x.tt)=_;rw[o3,e,br,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w8 (a b:ℕ)(c:W N):aa:=AA (AA (AA AC AB (J7 b c)) AB (beq b a)) AB (beq b 0)
def I6 (b:ℕ)(a:W N):aa:=AA (AA AC AB (J7 b a)) AB (beq b 0)
def J0 (a c:ℕ)(b:W N):aa:=AA (AA AC AB (J7 c b)) AB (beq c a)
lemma Hu {c z:ℕ}{d:W N}(g:z≠0)(f:z≠c)(e:z ∉ d.map N.tt):w8 c z d=AC:=by unfold w8;simp only[o3,W9];have l:beq z 0=AB:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=AB:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map N.tt).contains z=AB:=by{cases h:(d.map N.tt).contains z;{rfl};{exact absurd (bm.mp h) e}};simp only[l,j,i,k7]
lemma Wv {c z:ℕ}{d:W N}(h:w8 c z d=AC):I6 z d=AC:=by unfold w8 at h;unfold I6;simp only[o3] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J7 z d<;>simp_all
lemma Xe {c z:ℕ}{d:W N}(h:w8 c z d=AC):J0 c z d=AC:=by unfold w8 at h;unfold J0;simp only[o3] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J7 z d<;>simp_all
def Dx (c a:W N)(d:W N->aa):aa:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma bT (d:W N):∀ c k,Dx d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Dx d (x::c) k=_;rw[e];simp
def n7 (a:ℕ)(b:W N):aa:=AG AB (fun c d _=>AG (beq c.tt a) (fun _ _ _=>AB) d) b
lemma I8 (c:ℕ)(d:W N):n7 c d=(d.map N.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[n7];rfl | cons _ _=>simp[n7]}
def A6 (d:aa)(a b:ℕ)(f:W N):aa:=AG AB (fun c h _=>AG (AA (AA AB (beq c.tt b) d) AC (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) AC (beq (land c.tt g.tt) a)) (fun _ _ _=>AB) e) h) f
def x5 (k:aa)(g a b:ℕ)(n:W N):aa:=AG AB (fun d o _=>AG (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _=>AB) m) l) o) n
def Z0 (b:W N):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma C3 (c:W N):Z0 c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Z0 _+1=_+1;rw[d]
def t9 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AB (fun g _=>AD AB (fun d _=>AD AB (fun c _=>AD AB (fun e _=>AD AB (fun f _=>AD AB (fun b _=>AD AB (fun l _=>AD AB (fun m _=>AD AB (fun h _=>AD AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def u5 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AB (fun g _=>AD AB (fun d _=>AD AB (fun c _=>AD AB (fun e _=>AD AB (fun f _=>AD AB (fun b _=>AD AB (fun l _=>AD AB (fun m _=>AD AB (fun h _=>AD AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def a8:W N->b8 | []=>.nil | w::tl=>.cons w (d7 tl) (c4 tl) (d6 tl) (lor w.tt (j3 tl)) (a8 tl)
def Ci (b:b8):W N:=b8.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Hi (c:W N):Ci (a8 c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Ci (a8 d)=w::d;rw[e]
def W6 (h:W N)(b c a f:ℕ)(d:b8)(i:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Cw (b:W N)(c:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=Dx b [] fun a=>W6 a 0 0 0 0 .nil c
def D4 (j:ℕ)(h:W N)(b c a f:ℕ)(e:b8)(i:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) AB (beq j d.tt)) h b c a f e
def R8 (a:ℕ)(c:b8):aa:=b8.rec AB (fun e _ _ _ d _ b=>AA AB (AA b AC (beq a e.tt)) (beq (land a d) a)) c
def P6 (k:ℕ)(f e:W N)(c:b8)(m:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=b8.rec (D4 k e 0 0 0 0 .nil fun h g a j b=>D4 k f h g a j b m) (fun l d i a j _ _=>D4 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>D4 k f h g a' j' b m) c
def y6 (b:ℕ)(e f:N)(d c:W N)(a:b8)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (AA (AA (AA (P6 b d c a g) AB (R8 b a)) AB (beq b f.tt)) AB (beq b e.tt)) AB (beq b 0)
def y7 (b c:ℕ)(f g:N)(e d:W N)(a:b8)(h:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (AA (AA (AA (P6 c e d a h) AB (R8 c a)) AB (beq c g.tt)) AB (beq c f.tt)) AB (beq c b)
lemma Zx (d:W N):∀ c k,W6 d (d7 c) (c4 c) (d6 c) (j3 c) (a8 c) k=k (d7 (d.reverse++c)) (c4 (d.reverse++c)) (d6 (d.reverse++c)) (j3 (d.reverse++c)) (a8 (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by{rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _};change W6 e (d7 (w::c)) (c4 (w::c)) (lor (d6 c) (land w.s1 (d7 c))) (j3 (w::c)) (a8 (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma I9 (c:W N)(k:ℕ->ℕ->ℕ->ℕ->b8->aa):Cw c k=k (d7 c) (c4 c) (d6 c) (j3 c) (a8 c):=by unfold Cw;rw[bT];simp only[AE];change W6 c.reverse (d7 []) (c4 []) (d6 []) (j3 []) (a8 []) k=_;rw[Zx];simp only[List.reverse_reverse,AE]
lemma Hn (z:ℕ)(d:W N):∀ c k,D4 z d (d7 c) (c4 c) (d6 c) (j3 c) (a8 c) k=(!(d.map N.tt).contains z&&k (d7 (d.reverse++c)) (c4 (d.reverse++c)) (d6 (d.reverse++c)) (j3 (d.reverse++c)) (a8 (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[D4] | cons w e f =>{intro c k;have g:lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by{rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _};change AA (motive:=fun _=>aa) (D4 z e (d7 (w::c)) (c4 (w::c)) (lor (d6 c) (land w.s1 (d7 c))) (j3 (w::c)) (a8 (w::c)) k) AB (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,br,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Cf (z:ℕ)(c:W N):R8 z (a8 c)=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) AB (AA (R8 z (a8 d)) AC (beq z x.tt)) (beq (land z (lor x.tt (j3 d))) z)=_;rw[j,br,AK];cases h:beq (land z (lor x.tt (j3 d))) z;{dsimp only;cases f:(List.map N.tt (x::d)).contains z;{simp only[br,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bm.mp f);have m:land w.tt (lor x.tt (j3 d))=w.tt:=ao fun r=>by{rw[j5,al];cases e:w.tt.testBit r;{simp};{have i:=P2 (c:=x::d) l e;simp only[j3,j2] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Au (z:ℕ)(e f c:W N)(k:ℕ->ℕ->ℕ->ℕ->b8->aa):P6 z e f (a8 c) k=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (d7 (d4 e f c)) (c4 (d4 e f c)) (d6 (d4 e f c)) (j3 (d4 e f c)) (a8 (d4 e f c))):=by have p:∀ m o d q l,m=d7 c->o=c4 c->d=d6 c->q=j3 c->l=a8 c->(D4 z f m o d q l fun i j t r h=>D4 z e i j t r h k)=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (d7 (d4 e f c)) (c4 (d4 e f c)) (d6 (d4 e f c)) (j3 (d4 e f c)) (a8 (d4 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Hn];simp only[Hn,d4];cases (e.map N.tt).contains z<;>cases (f.map N.tt).contains z<;>simp};unfold P6;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[a8];have s:lor (d6 g) (land w.s1 (d7 g))=d6 (w::g):=by{rw[<- B5];change d6 g|||(w.s1&&&g5 g)=(w.s1&&&g5 g)|||d6 g;exact be _ _};exact p (lor w.s1 (d7 g)) (lor w.s0 (c4 g)) (lor (d6 g) (land w.s1 (d7 g))) (lor w.tt (j3 g)) (a8 (w::g)) rfl rfl s rfl rfl}
lemma Gi (z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map N.tt).contains z=(beq z a.tt||beq z b.tt||(d.map N.tt).contains z||(e.map N.tt).contains z||(c.map N.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>rfl
lemma P4 (z:ℕ){f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->b8->aa):y6 z a b d e (a8 c) k=(I6 z f&&k (d7 (d4 d e c)) (c4 (d4 d e c)) (d6 (d4 d e c)) (j3 (d4 d e c)) (a8 (d4 d e c))):=by unfold y6 I6;rw[Cf,Au,W9,Gi z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
lemma P5 (f z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->b8->aa):y7 f z a b d e (a8 c) k=(J0 f z g&&k (d7 (d4 d e c)) (c4 (d4 d e c)) (d6 (d4 d e c)) (j3 (d4 d e c)) (a8 (d4 d e c))):=by unfold y7 J0;rw[Cf,Au,W9,Gi z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
def t7 (b:ℕ)(e:b8)(a:ℕ)(f:ℕ->aa):aa:=b8.rec f (fun d _ _ _ _ _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Hr (c:ℕ)(e:b8):∀ d k,t7 c e d k=n1 c (Ci e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AB (t7 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (t7 c f (lor d w.a0) k) (t7 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def Q5 (a:ℕ)(c:b8):aa:=b8.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (t7 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Gj (c:ℕ)(d:W N)(h:d6 d=c):k9 c d=beq (d7 d) c:=by rw[L9,h,Nat.xor_self];have g:d.all (k6 0)=AC:=bl.mpr fun w _=>by{simp[k6]};have f:∀ l:W N,n2 0 l=d7 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[n2,C0,j5,Nat.zero_and,CH,↓reduceIte,e];rfl};rw[g,f d];simp
lemma Yp (c:ℕ)(e:W N):Q5 c (a8 e)=k9 c e:=by cases e with | nil=>unfold Q5 a8;rw[L9];simp[n2] | cons w d =>{unfold Q5;dsimp only[a8];have h:lor (d6 d) (land w.s1 (d7 d))=d6 (w::d):=by{rw[<- B5];change d6 d|||(w.s1&&&g5 d)=(w.s1&&&g5 d)|||d6 d;exact be _ _};rw[h];cases g:beq (d6 (w::d)) c;{change t7 (xor c (d6 (w::d))) (a8 (w::d)) 0 (fun f=>beq f c)=_;rw[Hr,Hi,Bw,L9];simp};{exact (Gj c (w::d) (beq_eq.mp g)).symm}}
def P3 (d j e h:ℕ)(g f:W N)(i:b8):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=n1 a g p fun t=>n1 a f t fun u=>t7 a i u fun v=>beq v d;AA (AA AB (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);b8.rec (z4 g e 0 fun n k=>z4 f n k fun o l=>b o l) (fun s c _ q _ _ _=>z4 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>z4 f n k fun o l=>b o l) i
lemma Im (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,j5];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma y9 (w:N)(c:W N):lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _
lemma Hy (h f:ℕ)(d e c:W N)(g:ℕ):(n1 h d g fun l=>n1 h e l fun j=>t7 h (a8 c) j fun i=>beq i f)=((d4 d e c).all (k6 h)&&beq (g|||n2 h (d4 d e c)) f):=by simp only[d4,Hr,Hi,Bw,all_append,all_reverse,Hk,Yf,bd,Bool.and_assoc]
lemma U9 (c f e:ℕ)(d:W N)(g:ℕ->aa)(i:f=d7 d)(m:e=d6 d)(l:∀ h,h=c^^^d6 d->g h=(d.all (k6 h)&&beq (n2 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=k9 c d:=by subst i m;cases j:beq (d6 d) c;{rw[L9,x7,l _ rfl]};{exact (Gj c d (beq_eq.mp j)).symm}
lemma Fx (g:ℕ)(f:N)(d e c:W N):P3 g f.s0 f.s1 f.a0 d e (a8 c)=k9 g (f::d4 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=n1 h d c0 fun c1=>n1 h e c1 fun z=>t7 h (a8 c) z fun y=>beq y g
  AA (AA AB (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^d6 (f::d4 d e c)->i h=((f::d4 d e c).all (k6 h)&&beq (n2 h (f::d4 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Hy,Im,k6,C0,all_cons,n2];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=g5 c->t=d6 c ->
   (((f.s1|||l)|||g5 d)|||g5 e)=d7 (f::d4 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&g5 d)|||d6 d)|||(((f.s1|||l)|||g5 d)&&&g5 e)|||d6 e)=d6 (f::d4 d e c):=by
  rintro _ _ rfl rfl;rw[<- B5];simp only[d4,d6,g5,Bx,V8,Hz,Bs];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (d6 d).testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>cases (g5 c).testBit r<;>cases (d6 c).testBit r<;>rfl
 unfold P3;cases c with
 | nil=>dsimp only[a8];rw[D3,D3];have ⟨a,b⟩:=m 0 0 rfl rfl;exact U9 g _ _ (f::d4 d e []) i (by simpa[ck] using a) (by simpa[ck,BT,CA] using b) o
 | cons w j=>dsimp only[a8];rw[D3,D3];have v:lor w.s1 (d7 j)=g5 (w::j):=(B5 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (y9 w j);exact U9 g _ _ (f::d4 d e (w::j)) i a b o
def U7 (c o d n:ℕ)(b:N)(g f:W N)(e:b8):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA AB (n1 a g (lor i b.s0) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (n1 a g (lor i b.a0) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (n1 a g (lor i b.s1) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA AB (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);b8.rec (z4 g (lor d b.s1) (land d b.s1) fun s p=>z4 f s p fun t q=>h t q) (fun w j _ u _ _ _=>z4 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>z4 f s p fun t q=>h t q) e
lemma Fy (i:ℕ)(f c:N)(e g d:W N):U7 i f.s0 f.s1 f.a0 c e g (a8 d)=k9 i (f::c::d4 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA AB (n1 h e (lor c0 c.s0) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (n1 h e (lor c0 c.a0) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i)
    (n1 h e (lor c0 c.s1) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA AB (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^d6 (f::c::d4 e g d)->j h=((f::c::d4 e g d).all (k6 h)&&beq (n2 h (f::c::d4 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Hy,Im,k6,C0,all_cons,n2];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bd]
 have o:∀ m pd,m=g5 d->pd=d6 d ->
   ((((f.s1|||c.s1)|||m)|||g5 e)|||g5 g)=d7 (f::c::d4 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&g5 e)|||d6 e)|||((((f.s1|||c.s1)|||m)|||g5 e)&&&g5 g)|||d6 g)=d6 (f::c::d4 e g d):=by
  rintro _ _ rfl rfl;rw[<- B5];simp only[d4,d6,g5,Bx,V8,Hz,Bs];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 g).testBit r<;>cases (g5 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>cases (g5 g).testBit r<;>cases (d6 g).testBit r<;>cases (g5 d).testBit r<;>cases (d6 d).testBit r<;>rfl
 unfold U7;cases d with
 | nil=>dsimp only[a8];rw[D3,D3];have ⟨a,b⟩:=o 0 0 rfl rfl;exact U9 i _ _ (f::c::d4 e g []) j (by simpa[j2,ck] using a) (by simpa[j2,j5,ck,BT,CA] using b) p
 | cons w l=>dsimp only[a8];rw[D3,D3];have hp:lor w.s1 (d7 l)=g5 (w::l):=(B5 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (y9 w l);exact U9 i _ _ (f::c::d4 e g (w::l)) j a b p
def U5 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:b8):aa:=b8.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def U4 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:b8):aa:=b8.rec (e c) (fun d _ _ _ _ i b=>AA (AA (U5 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Ao (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:b8):aa:=b8.rec d (fun c _ _ _ _ i b=>AA (AA (U4 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma bG (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W N):U5 c g d f e (a8 h)=match h.filter (fun w=>!k6 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (U5 c g d f e (a8 i)) (beq (land c w.a0) 0)) (U5 c g d f e (a8 i)) (beq (land c w.s0) 0)=_;have l:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma bF (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W N):U4 c i g f e (a8 j)=match j.filter (fun w=>!k6 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (U5 c g f e w.tt (a8 h)) (U4 c i g f e (a8 h)) (beq (land c w.a0) 0)) (U4 c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have m:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,bG,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k6 c w)<;>rfl}
lemma Ir (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W N):Ao c i g f e (a8 l)=match l.filter (fun w=>!k6 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (U4 c g f e w.tt (a8 h)) (Ao c i g f e (a8 h)) (beq (land c w.a0) 0)) (Ao c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have p:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,bF,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k6 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def I7 (a:ℕ)(b:b8):aa:=b8.rec AB (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma L2 (c:ℕ){d:W N}(h:d.length=1):I7 c (a8 d)=n7 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def G6 (k:aa)(g a b:ℕ)(l:b8):aa:=b8.rec AB (fun d _ _ _ _ o _=>b8.rec (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e _ _ _ _ m _=>b8.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h _ _ _ _ n _=>b8.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _ _ _ _ _=>AB) n) m) o) l
lemma Q4 (h:aa)(f d e:ℕ)(g:W N):G6 h f d e (a8 g)=x5 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma Zl (f d e:ℕ){g:W N}(h:g.length=3):x5 AB f d e g=x5 AC f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def V9 (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->b8->aa)(b:N)(t:W N)(q r:ℕ)(n:b8):aa:=let a:=xor m b.tt;AA AB (let d:=sub y b.c;AA AB (AA AB (AA AB (AA AB (AA AB (P6 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD AB (fun a _=>AD AB (fun v _=>AD AB (fun u _=>let s:N:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA AB (let j:=sub d b.c;AA AB (AA AB (AD AB (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) AC (AA AB (AD AB (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA AC AB (R8 a n))) (AA AC AB (beq a b.tt))) (AA AC AB (beq a m))) (AA AC AB (beq a 0))) (beq (land d c) c)) (E1 x b.tt a)
def M0 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->b8->aa)(q:b8)(a:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) AC (V9 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def w9 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=M0 f g e d h i a b c j [] 0
abbrev h9:=N->N->ℕ->ℕ->W N->W N->b8->ℕ->aa
abbrev q4:=N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->b8->ℕ->aa
abbrev H1:=N->N->W N->W N->b8->ℕ->aa
def F2 (i:ℕ)(m n:h9)(q:N)(h g f:ℕ)(j:W N)(l:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) AC (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) AC (AA AB (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def N6 (k h:ℕ)(n:h9)(q:N)(d j i:ℕ)(l:W N)(m:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) AC (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) AB (ble (lor d r) h)) m o p
def W8 (j:ℕ)(m:h9)(p:N)(i h g:ℕ)(k:W N)(l:b8)(n:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) AC (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def N5 (i l:ℕ)(p k:h9)(m:N)(f h g:ℕ)(j:W N)(o:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) AC (AA (AA (AA AB (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) AB (ble (land f e.tt) l)) AB (ble e.tt l))) (AA (W8 i k m f h g j d (e::c) (lor a e.s1)) (AA (W8 i k m f h g j d (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def qd (i l:ℕ)(o k:h9)(n:N)(e h g:ℕ)(j:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) AC (AA (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AB (ble (lor e c.tt) l)) (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AC (AA AB (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def qc (i k:ℕ)(l o:h9)(n:N)(e h g:ℕ)(j:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) AC (AA AB (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) AC (AA (AA (AA (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) AB (ble (land e c.tt) k)) AB (ble c.tt k)) (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Du (f:ℕ)(g h:h9)(k:b8)(c:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) AC (F2 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Dv (e f:ℕ)(g h:h9)(l:b8)(i:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) AC (AA (AA (qc e f g h b b.tt b.lo b.hi d c [] a) (qd e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (F2 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Dw (f e:ℕ)(i h:h9)(l:b8)(g:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) AC (AA (N5 f e i h a a.tt a.lo a.hi d c [] b) (N6 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble m e)) l g k
def X3 (a e:ℕ)(c d:h9)(g:b8):aa:=AA (b8.rec AB (fun f _ _ _ _ b _=>AA (Dv a e c d g [] 0) (AA (Dw a e c d b [f] f.s1) AC (F2 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Du a c d g [] 0) (beq e 0)
def n5 (e g:h9)(i:N)(f:W N)(m:b8)(k:W N)(l:ℕ):aa:=b8.rec (fun _ _=>AB) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) AC (g i h b d f a c (lor i.tt h.tt))) AC (e i h b d f a c (land i.tt h.tt))) m k l
def Fi (j:ℕ)(h f:h9)(i:N)(e:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) AC (AA (AA (f i g d b e c a (lor i.tt g.tt)) AB (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) AC (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Fh (i:ℕ)(e j:h9)(h:N)(g:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) AC (j h f d b g c a (lor h.tt f.tt))) AC (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) AB (ble (land h.tt f.tt) i)) AB (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def p5 (g:ℕ)(c:h9)(i:N)(h:W N)(m:b8)(k:W N)(l:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) AC (AA (c i f b e h a d (lor i.tt f.tt)) AB (ble (lor i.tt f.tt) g))) AB (ble (lor i.tt n) g)) m k l
def G9 (c:h9)(k:N)(f:W N)(l:b8)(i:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) AC (c k g b e f a d (lor k.tt g.tt))) l i j
def o4 (j:ℕ)(h d:h9)(i:N)(f:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) AC (AA (AA (h i g c e f b a (land i.tt g.tt)) AB (ble (land i.tt g.tt) j)) AB (ble g.tt j))) (AA (G9 d i f a (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def E3 (b d:h9)(j:b8)(e:W N)(i:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) AC (n5 b d g c f [] a)) j e i
def S7 (f:ℕ)(b c:h9)(k:b8)(h:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) AC (AA (AA (Fh f b c g e d [] a) (Fi f b c g e d [] a) (ble g.tt f)) (n5 b c g e d [] a) (beq g.tt f))) k h j
def E4 (f:ℕ)(g e:h9)(k:b8)(h:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) AC (AA (o4 f g e c d b [] a) (p5 f e c d b [] a) (ble c.tt f))) AB (ble l f)) k h j
def w6 (d:ℕ)(a b:h9)(f:b8):aa:=AA (b8.rec AB (fun e _ _ _ _ c _=>AA (S7 d a b f [] 0) (AA (E4 d a b c [e] e.s1) AC (n5 a b e [] c [] 0)) (beq e.tt d)) f) (E3 a b f [] 0) (beq d 0)
def C8 (g j:q4)(k:N)(h:W N)(p:b8)(m:W N)(o n:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) AC (j k i c f b e h a d (lor k.tt i.tt))) AC (g k i c f b e h a d (land k.tt i.tt))) p m o n
def O3 (l:ℕ)(j i:q4)(k:N)(h:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) AC (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) AB (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) AC (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def O2 (k:ℕ)(g l:q4)(j:N)(i:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) AC (l j h f c e b i d a (lor j.tt h.tt))) AC (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) AB (ble (land j.tt h.tt) k)) AB (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def H3 (i:ℕ)(d:q4)(k:N)(j:W N)(p:b8)(m:W N)(o n:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) AC (AA (d k h c g b f j a e (lor k.tt h.tt)) AB (ble (lor k.tt h.tt) i))) AB (ble (lor k.tt q) i)) p m o n
def H0 (d:q4)(n:N)(i:W N)(o:b8)(k:W N)(m l:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) AC (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def H2 (l:ℕ)(j e:q4)(k:N)(i:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) AC (AA (AA (j k h d g c f i b a (land k.tt h.tt)) AB (ble (land k.tt h.tt) l)) AB (ble h.tt l))) (AA (H0 e k i a (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def H4 (c e:q4)(i:b8)(a:W N)(k j:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) AC (C8 c e g d f [] b a)) i a k j
def N7 (g:ℕ)(c d:q4)(j:b8)(a:W N)(l k:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) AC (AA (AA (O2 g c d h f e [] b a) (O3 g c d h f e [] b a) (ble h.tt g)) (C8 c d h f e [] b a) (beq h.tt g))) j a l k
def H5 (g:ℕ)(h f:q4)(j:b8)(a:W N)(l k:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) AC (AA (H2 g h f d e c [] b a) (H3 g f d e c [] b a) (ble d.tt g))) AB (ble m g)) j a l k
def w7 (d:ℕ)(a b:q4)(e:b8):aa:=AA (b8.rec AB (fun f _ _ _ _ c _=>AA (N7 d a b e [] 0 0) (AA (H5 d a b c [f] f.s1 f.s0) AC (C8 a b f [] c [] 0 0)) (beq f.tt d)) e) (H4 a b e [] 0 0) (beq d 0)
def z6 (j t:ℕ)(m n p q:h9)(l:N)(f i h:ℕ)(g:W N)(k:b8)(r:W N)(s:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) AC (AA (AA (AA AB (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA AB (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) AC (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def J6 (k h r:ℕ)(m o:h9)(s:N)(b j i:ℕ)(g:W N)(l:b8)(p:W N)(q:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) AC (AA (AA (AA AB (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) AB (ble (lor b f.tt) h))) AB (ble (lor b t) h)) l p q
def aQ (j q:ℕ)(l n:h9)(r:N)(f i h:ℕ)(g:W N)(k:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) AC (AA (AA AB (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def E0 (j k o:ℕ)(q m s n:h9)(l:N)(d i h:ℕ)(g:W N)(p:b8)(t:W N)(u:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) AC (AA (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA (AA (AA AB (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) AC (AA (AA (s l e b a g f c (land d e.tt)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (beq e.tt o))) (AA (aQ j o m n l d i h g c (e::f) (lor b e.s1)) AC (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Db (f e j k:ℕ)(i g m h:h9)(p:b8)(l:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) AC (AA (AA (AA (N5 f e i g a a.tt a.lo a.hi d b [] c) (N6 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (E0 f e j i g m h a a.tt a.lo a.hi d b [] c) (J6 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (E0 f e k i g m h a a.tt a.lo a.hi d b [] c) (J6 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) AB (ble q e)) p l o
def Da (e k l:ℕ)(f g i j:h9)(o:b8)(h:W N)(n:ℕ):aa:=b8.rec (fun _ _=>AB) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) AC (AA (AA (F2 e f g b b.tt b.lo b.hi d c [] a) (z6 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (z6 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Co (e q m n:ℕ)(k l o p:h9)(r:b8):aa:=AA (b8.rec AB (fun d _ _ _ _ j _=>AA (w6 q (fun d h b a g f c i=>AA (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Db e q m n k l o p j [d] d.s1) AC (AA (AA (F2 e k l d d.tt d.lo d.hi [] j [] 0) (z6 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (z6 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Da e m n k l o p r [] 0) (beq q 0)
def Cz (g e h:ℕ)(l j k f:h9)(o:b8)(i:W N)(n:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) AC (AA (AA (E0 g e h l j k f a a.tt a.lo a.hi d b [] c) (J6 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (o4 e k f a d b [] c) (p5 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) AB (ble p e)) o i n
def Cy (i h:ℕ)(j k f g:h9)(n:b8)(e:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) AC (AA (z6 i h j k f g d d.tt d.lo d.hi b c [] a) (n5 f g d b c [] a) (beq d.tt h))) n e m
def Cn (h p g:ℕ)(n o l m:h9)(q:b8):aa:=AA (b8.rec AB (fun d _ _ _ _ j _=>AA (w6 p (fun d k c a f e b i=>AA (AA (AA AB (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA AB (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Cz h p g n o l m j [d] d.s1) AC (AA (z6 h g n o l m d d.tt d.lo d.hi [] j [] 0) (n5 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Cy h g n o l m q [] 0) (beq p 0)
def Y8 (g:ℕ)(l m:H1)(q:N)(j f i:ℕ)(h:W N)(k:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) AC (AA AB (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) AC (AA AB (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Dk (j h:ℕ)(m:H1)(q:N)(e i p:ℕ)(k:W N)(l:b8)(n:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) AC (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) AB (ble (lor e r) h)) l n o
def Cm (h:ℕ)(k:H1)(p:N)(o g n:ℕ)(i:W N)(j:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) AC (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Dj (g l:ℕ)(o k:H1)(n:N)(i e j:ℕ)(h:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) AC (AA (AA (AA AB (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) AB (ble (land i a.tt) l)) AB (ble a.tt l))) (AA (Cm g k n i e j h b (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Dm (f e:ℕ)(h g:H1)(j:b8)(b:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) AC (AA (Dj f e h g a a.tt a.lo a.hi d c [] b) (Dk f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble l e)) j b k
def Dl (e:ℕ)(f g:H1)(i:b8)(a:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) AC (Y8 e f g d d.tt d.lo d.hi b c [] a)) i a j
def Q6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->b8->aa):H1:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA AB (y6 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;t9 b m e g h f (xor f h) k l fun i=>AD AB (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def Q7 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->b8->aa):H1:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA AB (y7 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;u5 b n e g h f (xor f h) l m fun i=>AD AB (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Bf (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(p:b8):aa:=let m:=Q6 b g c s a;let n:=Q7 r b g c s a;AA (b8.rec AB (fun d _ _ _ _ k _=>AA (w7 o (fun d l _ _ i f j h e q=>AA AB (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA AB (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Dm b o m n k [d] d.s0) AC (Y8 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Dl b m n p [] 0) (beq o 0)
def R2 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA AB (y6 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;t9 a p e i j f (xor f j) l m fun d=>AD AB (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def R5 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA AB (y7 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;u5 a q e i j f (xor f j) m n fun d=>AD AB (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Bz (n f b:ℕ)(i:ℕ->ℕ->ℕ->b8->aa)(a0 b0 a:N)(j:ℕ)(p o:W N)(h:b8)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (y6 v a0 b0 p o h fun r u l c0 y=>t9 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (U7 n d e g a p o h)) (z5 n j d g a.s0 a.a0)) (beq (land c f) f)
def Cd (s n f b:ℕ)(i:ℕ->ℕ->ℕ->b8->aa)(b0 c0 a:N)(j:ℕ)(p o:W N)(h:b8)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (y7 s w b0 c0 p o h fun r v l d0 z=>u5 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (U7 n d e g a p o h)) (z5 n j d g a.s0 a.a0)) (beq (land c f) f)
def Hw (f d c:ℕ)(b:ℕ->ℕ->ℕ->b8->aa)(k l:N)(z y:W N)(u:b8)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA AB (let g:=land p h;AA AB (y6 x k l z y u fun r w o d0 b0=>t9 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Ib (u f d c:ℕ)(b:ℕ->ℕ->ℕ->b8->aa)(k l:N)(a0 z:W N)(v:b8)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA AB (let g:=land p h;AA AB (y7 u y k l a0 z v fun r x o e0 c0=>u5 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def L1 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->b8->aa)(k:ℕ->ℕ->ℕ->b8->aa)(t:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA AB (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA AB (Hw f b a l p q n m h s c g j d) o) AC (AA AB (Bz f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) AC (AA AB (Bz f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) AC (AA AB (y6 s p q n m h fun y x u c0 a0=>let v:=land g d;t9 a s g j v d (xor d v) p q fun r=>AD AB (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def L4 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->b8->aa)(l:ℕ->ℕ->ℕ->b8->aa)(u:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA AB (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA AB (Ib h f b a m q r o n i t c g k d) p) AC (AA AB (Cd h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) AC (AA AB (Cd h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) AC (AA AB (y7 h t q r o n i fun z y v d0 b0=>let w:=land g d;u5 a t g k w d (xor d w) q r fun s=>AD AB (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Cr (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(m:ℕ->ℕ->ℕ->ℕ->b8->aa)(f:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=let n:=R2 c b i d;let o:=R5 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=L1 e c b i AB a f d;let q:=L4 h e c b i AB a f d;AD AB (fun s _=>Ao s (AA (w9 h e c g k i AC l a j) AC (w6 k p q j)) (fun r=>AA (w9 h e c g k i AC l a j) AC (Cn e k r n o p q j)) (fun r v=>Co e k r v n o p q j) (X3 e k n o j) j) (add (xor e t) 1)) (AA (w9 h e c g k i AC l a j) AC (w6 k (L1 e c b i AC a f d) (L4 h e c b i AC a f d) j)) (beq g e)
def Cp (g f b x:ℕ)(k:ℕ->ℕ->ℕ->b8->aa):h9:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA AB (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA AB (AA AB (y6 t q r n m j fun y s u z w=>t9 b t i o d e h q r fun l=>AD AB (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (P3 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Cu (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->b8->aa):h9:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA AB (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA AB (AA AB (y7 p u r s n m j fun z t v a0 x=>u5 b u i o d e h r s fun l=>AD AB (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (P3 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def V6 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->b8->aa)(f0:ℕ->ℕ->ℕ->b8->aa)(t0:b8):aa:=let b0 (k0:aa) (m n:N) (x r w q:ℕ) (p o:W N) (e:b8) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (y6 v m n p o e fun g l b g0 f=>t9 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (y7 j0 v m n p o e fun g l b g0 f=>u5 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA AB (let z:=sub c n.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD AB (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) AC (AA AB (let y:=sub c m.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD AB (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) AC (let s:=lor x r;AA AB (let u:=xor j i;AA AB (AA AB (d0 u fun d g l b g0 f=>AD AB (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (P3 h i j u p o e)) (AA (beq (lor s u) h) AC (beq (lor s i) h))) (beq (lor s j) h));w7 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA AB (b0 AB m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA AB (b0 AC m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Cq (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=AA (w9 g e c f i h AB a a j) AC (AA (X3 e i (Cp e c b h d) (Cu g e c b h d) j) (V6 g e c b i h a d j) (beq f e))
def X2 (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->b8->aa)(l:ℕ->ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->ℕ->b8->aa)(u0:aa)(t u:N)(x0 v0:ℕ)(q0 p0:W N)(j0:b8)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (y6 m0 t u q0 p0 j0 fun c g b c0 d=>t9 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (y7 s0 m0 t u q0 p0 j0 fun c g b c0 d=>u5 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=b8.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD AB (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA AB (k0 a.tt i (lor a.s0 q) f) (Q5 y f)) s) (add i 1)) (beq (land i e) e)) AC (AA AB (let w:=sub p u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=b8.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD AB (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) AC (AA AB (let v:=sub p t.c;AA AB (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=b8.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD AB (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) AC (AA AB (z fun a c g b c0 d=>AD AB (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def R3 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->b8->aa)(f:ℕ->ℕ->ℕ->b8->aa)(g:ℕ->ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->ℕ->b8->aa)(o:b8):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (w9 j s a x n i AC (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) AC (w6 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA AB (X2 j s a b p m w f g h AB q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA AB (X2 j s a b p m w f g h AC q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def K9 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->ℕ->b8->aa)(b1:b8):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:N) (z q:ℕ) (t s:W N) (l:b8) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=let r0:=xor h0 g0;AA (y6 x i j t s l fun f k c k0 g=>t9 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (y7 u0 x i j t s l fun f k c k0 g=>u5 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA AB (let p:=sub (sub e i.c) j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=b8.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD AB (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) AC (AA AB (let b0:=sub e j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=b8.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD AB (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) AC (AA AB (let a0:=sub e i.c;AA AB (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=b8.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD AB (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) AC (AA AB (e0 fun b f k c k0 g=>AD AB (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));w7 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA AB (i0 AB i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA AB (i0 AC i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure hW where
 fTight:ℕ->ℕ->ℕ->b8->aa
 fMono :ℕ->ℕ->ℕ->ℕ->b8->aa
 fD0   :ℕ->ℕ->ℕ->b8->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->b8->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->b8->aa
def g8 (e b g i f:ℕ):ℕ->hW:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>G6 AB e b g d,fun _ _ _ _ d=>G6 AB e b g d,fun _ _ _ d=>G6 AC e b g d,fun _ _ _ _ d=>G6 AC e b g d,fun _ _ _ _ d=>G6 AC e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA AB (Bf e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA AB (K9 e i f c j m k l h.fTight h.fMono d) (beq a i)) AC (AA AB (I7 b d) (beq m 1)),fun k l a d=>Cq e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Cr e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (R3 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) AC (AA AB (I7 b d) (beq m 1))⟩)
def f7 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W N):aa:=AD (n7 j ws) (fun g _=>AD (A6 nb j l ws) (fun h _=>AD (x5 nb m j l ws) (fun i _=>let d:=g8 m j l o n (succ i);let c:=Z0 ws;let b:=succ (succ (succ i));AA (AA AB (Cw ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) AC (n7 j ws)) h) g) k
def C1 (a:ℕ)(e d:aa)(b c:ℕ)(f:W N):W j1:=if e then (if beq (c6 AB f) a then [⟨b,c,f⟩] else []) else if d then (if k9 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def p7 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W N)(g h:N)(f0 g0 t:ℕ)(d0 y:W N)(e:aa):W j1:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !m7 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then J0 x k a0 else I6 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:N:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (c6 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then C1 c AB (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||z5 c f i o g.s0 g.a0) then C1 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||z5 c f i o h.s0 h.a0) then C1 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then C1 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def G4 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(sa:ℕ)(j:W N) :
  W N->W N->ℕ->W j1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f9 d b
  let r:=d4 j k g
  p7 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  p7 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  G4 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def p4 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f9 d a
  G4 g i f d e sz ls pz ws a sa h rest [] preCut ++
  p4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J1 (i e a:ℕ)(b m p q:ℕ)(r:W N)(d:N)(f:ℕ)(s k:W N):W j1:=let g:=xor i d.tt;if !E1 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !w8 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:N:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (c6 AB k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def t8 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j1
 | [],_,_=>[]
 | a::post,i,e =>
  J1 h j g f sz ls pz ws a e (i.reverse++post) post ++
  t8 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def C2 (d e b g:ℕ)(c:aa×j1):W (aa×j1):=let f:=Z0 c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (c6 AB c.2.ws) e then (p4 d e b AB a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AB,s)) else [] else (p4 d e b AC a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AC,s))++(t8 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AB,s))
lemma Ie {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma Zq (d:ℕ)(e g:aa)(i h:ℕ)(c:W N)(f:j1->aa):(C1 d e g i h c).any f=if e then (beq (c6 AB c) d&&f ⟨i,h,c⟩) else if g then (k9 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold C1;cases e<;>cases g<;>cases beq (c6 AB c) d<;>cases k9 d c<;>simp
lemma Ax (f a b:N)(d e c:W N):c6 AB (f::a::b::d4 d e c)=lor (c4 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[d4,m9,v3,B7,Q0,f9,j2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
lemma V1 (f a:N)(d e c:W N):c6 AB (f::a::d4 d e c)=lor (lor (lor (lor (c4 d) (c4 e)) (c4 c)) f.s0) a.s0:=by
 simp only[d4,m9,v3,B7,Q0,f9,j2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
lemma F9 {x:N}{c m r:W N}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[ca,cj] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma v9 {c a b z:ℕ}(h:m7 c a b z=AC)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (W4 ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma M5 {c a b z:ℕ}(h:c < z):m7 c a b z=AC:=(W4 ..).mpr (inr (inr (inr h)))
lemma Io {c a b z:ℕ}(h:b=c):m7 c a b z=AC:=(W4 ..).mpr (inr (inr (inl h)))
lemma Wk (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(l:W N)(P:j1->aa):∀ j g,(G4 q v i d e sz ls pz ws a (f9 d a) l j g (lor (c6 d l) (c6 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(p7 q v i d e sz ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d l) (c6 d (o++g))) (d4 l (o++g) c) c t).any P=AC:=by have z:∀ (p m:W N) (b:N),lor (lor (c6 d p) (c6 d m)) (f9 d b)=lor (c6 d p) (c6 d (b::m)):=fun p m b=>by{change (c6 d p|||c6 d m)|||f9 d b=c6 d p|||(f9 d b|||c6 d m);rw[bd,be (c6 d m) (f9 d b)]};intro j;induction j with | nil=>intro _;simp only[G4,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[G4,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,AB,by simpa using h1⟩};{exact⟨[],b,c,rfl,AC,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases F9 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma F4 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W N)(P:j1->aa):∀ l f,(p4 p r j d i sz ls pz ws l f (c6 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(p7 p r j d i sz ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d (m++f)) (c6 d g)) (d4 (m++f) g c) c o).any P=AC:=by have q:∀ (x:N) (v:W N),lor (c6 d v) (f9 d x)=c6 d (x::v):=fun x v=>be _ _;have h0:∀ f:W N,c6 d f=lor (c6 d f) (c6 d []):=fun f=>by{change c6 d f=c6 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[p4,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[p4,any_append,ad,q,ih (a::f)];rw[h0 f,Wk];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases F9 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[cj] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma Y0 (x:N)(c:W N):lor (d7 c) x.s1=d7 (x::c):=be _ _
lemma N1 (x:N)(c:W N):lor (c4 c) x.s0=c4 (x::c):=be _ _
lemma C5 (p m:W N)(x:N):lor (lor (d7 p) (d7 m)) x.s1=lor (d7 p) (d7 (x::m)):=by change (d7 p|||d7 m)|||x.s1=d7 p|||(x.s1|||d7 m);rw[bd,be (d7 m) x.s1]
lemma C4 (p m:W N)(x:N):lor (lor (c4 p) (c4 m)) x.s0=lor (c4 p) (c4 (x::m)):=by change (c4 p|||c4 m)|||x.s0=c4 p|||(x.s0|||c4 m);rw[bd,be (c4 m) x.s0]
lemma X9 (p:W N):d7 p=lor (d7 p) (d7 []):=by change d7 p=d7 p|||0;simp
lemma X8 (p:W N):c4 p=lor (c4 p) (c4 []):=by change c4 p=c4 p|||0;simp
lemma cZ (a:N):a.s1=d7 [a]:=by change a.s1=a.s1|||0;simp
lemma cY (a:N):a.s0=c4 [a]:=by change a.s0=a.s0|||0;simp
lemma J2 {x y:ℕ}(h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (co d)] at h;cases h
lemma D7 {x y:ℕ}(h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma n8 {x y:ℕ}(h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma R1 {x y:ℕ}(h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev f8 (d:ℕ)(a:aa)(b c:N):N:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma F5 (e c d i f m l j:ℕ)(g:W N)(h:g.length=m+3):(g8 e c d i f m).fTight l j (c4 g) (a8 g)=f7 e c d i f (m+2) AB l j g/\(g8 e c d i f m).fTight l j (c4 g) (a8 g)=f7 e c d i f (m+2) AC l j g:=by cases m with | zero =>{change G6 AB e c d (a8 g)=x5 AB e c d g/\G6 AB e c d (a8 g)=x5 AC e c d g;rw[Q4];exact⟨rfl,Zl e c d h⟩} | succ m =>{have r:n7 c g=AB:=by{rw[I8];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=AC:=beq_eq.mpr (by omega);constructor<;>(unfold f7;dsimp only;rw[I9,C3,r,o,p])}
lemma F8 (g c e i f m r q:ℕ)(d:W N)(h:d.length<=m+2):(g8 g c e i f m).fMono r q d.length (c4 d) (a8 d)=f7 g c e i f (m+2) AB r q d:=by cases m with | zero=>exact Q4 AB g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);unfold f7;dsimp only;rw[I9,C3,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=AC:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))) AC (n7 c d);rw[j];dsimp only;rw[L2 c l];cases n7 c d<;>rfl};{have j:beq d.length 1=AB:=n8 l;have t:n7 c d=AB:=by{rw[I8];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma Q3 (f c d i e m q p:ℕ)(g:W N)(h:g.length=m+2):(g8 f c d i e m).fD0 q p (c4 g) (a8 g)=f7 f c d i e (m+2) AC q p g:=by cases m with | zero=>exact Q4 AC f c d g | succ m =>{have s:n7 c g=AB:=by{rw[I8];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have o:beq g.length (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[I9,C3,s,l,j,o]}
lemma Bu (g c d i f m r q:ℕ)(e:W N)(h:e.length=m+1):(g8 g c d i f m).fD1 r q (c4 e) (d6 e) (a8 e)=f7 g c d i f (m+2) AC r q e:=by cases m with | zero=>exact Q4 AC g c d e | succ m =>{have t:n7 c e=AB:=by{rw[I8];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have j:beq e.length (succ (succ (succ m)))=AB:=n8 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[I9,C3,t,o,l,j,p]}
lemma Ia (g c e i f m t s:ℕ)(d:W N)(h:d.length<=m):(g8 g c e i f m).fD2 t s d.length (c4 d) (a8 d)=f7 g c e i f (m+2) AC t s d:=by cases m with | zero=>exact Q4 AC g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have l:beq d.length (succ (succ (succ m)))=AB:=n8 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=AB:=n8 (by omega);unfold f7;dsimp only;rw[I9,C3,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=AC:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))) AC (n7 c d);rw[p];dsimp only;rw[L2 c q];cases n7 c d<;>rfl};{have p:beq d.length 1=AB:=n8 q;have y:n7 c d=AB:=by{rw[I8];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma B4 (o:ℕ)(k2:W N)(y v:q4):let S1 p m:=lor (d7 p) (d7 m);let S0 p m:=lor (c4 p) (c4 m);let Hit a b e c d:=(m7 o a.tt b.tt (land a.tt b.tt)=AC/\y a b (S1 e c) (d7 d) (S0 e c) (c4 d) e c (a8 d) (land a.tt b.tt)=AC)\/(m7 o a.tt b.tt (lor a.tt b.tt)=AC/\v a b (S1 e c) (d7 d) (S0 e c) (c4 d) e c (a8 d) (lor a.tt b.tt)=AC);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(w7 o y v (a8 k2)=AC->Ex)/\((k2.map N.tt).Nodup->Ex->w7 o y v (a8 k2)=AC):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(C8 y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[C8,a8,d2] | cons b d ih =>{intro c o0;unfold C8 at ih ⊢;dsimp only[a8];rw[i1,i1,ad,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) o0];have hp:∀ t,m7 o a.tt b.tt t=AC:=fun t=>(W4 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(O3 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[O3,a8,d2] | cons b d ih =>{intro c g l e1;unfold O3 at ih ⊢;dsimp only[a8];rw[i1,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e1];apply or_congr_left;simp only[o3,bK,Hit,S1,S0];by_cases e4:beq b.tt o=AC;{simp only[e4,i7,ad,Io (beq_eq.mp e4),true_and]};{simp only[e4,k7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[k7,M5 (J2 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1));exact h2}};{simp only[i7,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1))};{exact absurd (v9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(O2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[O2,a8,d2] | cons b d ih =>{intro c g l e3;unfold O2 at ih ⊢;dsimp only[a8];rw[i1,i1,ad,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:m7 o a.tt b.tt (lor a.tt b.tt)=AC:=M5 (lt_of_lt_of_le e3 (V4 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[o3];by_cases e4:beq b.tt o=AC;{simp only[e4,i7,Io (beq_eq.mp e4),true_and]};{simp only[e4,k7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[k7];cases l1:ble (land a.tt b.tt) o;{simp only[k7,M5 (J2 l1),true_and]};{simp only[i7,ac,false_iff];rintro⟨i,_⟩;exact absurd (v9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[i7,ac,false_iff];rintro⟨i,_⟩;exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (Ba a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(H3 o v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->H3 o v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold H3;simp only[a8];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (j3 d))) o;{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[o3] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,k7] at h1;exact inr ⟨M5 (J2 q),h1⟩};{simp only[q,i7,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;exact inr (ih1 h2)}};{simp only[c3,o3,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (v9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (K5 a.tt c2.tt) e1))};{exact v9 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (j3 d))) o=AB:=D7 (lt_of_lt_of_le m0 (Yg b2));simp only[c3,i1,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[o3];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (v9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1))};{simp only[D7 (v9 i g l (b1 b (by simp))),k7];exact h2}};{right;dsimp only[S1,S0];rw[C5,C4];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(H0 v a e (a8 f) c (S1 e c) (S0 e c)=AC<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (d7 d) (S0 e (m1++c)) (c4 d) e (m1++c) (a8 d) (lor a.tt b.tt)=AC):=by{intro a e f;induction f with | nil=>intro c _;simp only[H0,a8,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold H0 at ih ⊢;dsimp only[a8];rw[i1,ad];dsimp only[S1,S0];rw[C5,C4,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(H2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->H2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:N,m7 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>M5 (lt_of_lt_of_le e3 (V4 a.tt x.tt));unfold H2;simp only[a8];constructor;{intro h;cases c3:ble (lor b.tt (j3 d)) o;{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[o3] at h1;cases p2:ble b.tt o;{simp only[p2,k7] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,k7] at h1;exact inl ⟨M5 (J2 l1),h1⟩};{simp only[l1,i7,ac] at h1}};{simp only[p2,i7,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[C5,C4] at h3;exact inr (ih1 h3)}};{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (j3 d)) o;{simp only[i1,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[o3];have s1:=v9 i g l (b1 b (by simp));simp only[D7 (lt_of_lt_of_le s1 (Ba a.tt b.tt)),D7 s1,k7];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[C5,C4];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Hl b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (d7 j) (S0 e (m1++c)) (c4 j) e (m1++c) (a8 j) (lor a.tt c2.tt)=AC:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (v9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Ba a.tt c2.tt) hble_b'))};{exact h2}};simp only[i1,ad];rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[C5,C4];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(H4 y v (a8 f) r (d7 r) (c4 r)=AC<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[H4,a8,d1] | cons a a1 ih=>intro r o0;unfold H4 at ih ⊢;dsimp only[a8];rw[i1,ad,b0,Y0,N1,ih (a::r) o0,X9 r,X8 r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(N7 o y v (a8 f) r (d7 r) (c4 r)=AC<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[N7,a8,d1] | cons a a1 ih =>{intro r g;unfold N7 at ih ⊢;dsimp only[a8];rw[i1,ad,b0,Y0,N1,ih (a::r) g,X9 r,X8 r,o3];apply or_congr_left;by_cases h4:beq a.tt o=AC;{simp only[h4,i7];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,k7];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (J2 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(H5 o y v (a8 f) r (d7 r) (c4 r)=AC->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->H5 o y v (a8 f) r (d7 r) (c4 r)=AC):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold H5;simp only[a8];constructor;{intro h;cases c3:ble (lor a2.tt (j3 a0)) o;{simp only[c3,i1,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[X9 r,X8 r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (J2 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Y0,N1] at h2;exact inr (ih1 h2)}};{simp only[c3,o3,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (j3 a0)) o=AB:=by{apply D7;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (v9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (K5 r1.tt c2.tt) (Hl k0))};{exact lt_of_lt_of_le (v9 i g (b1 r1 k0) (b1 c2 k3)) (Yh k0 k3)}};simp only[c3,i1,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with i4 | s0;{left;rw[X9 r,X8 r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (J2 q)).2 (fun z hz=>b1 z (by simp[hz])) i4};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) i4}};{right;rw[Y0,N1];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold w7;rw[o3];by_cases h0:beq o 0=AC;{simp only[h0,i7];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,k7];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[a8];rw[o3];by_cases h4:beq a.tt o=AC;{simp only[h4,i7];rw[i1,ad,<- r0,b0,cZ,cY];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,k7];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma u8 (j:ℕ)(p o:h9)(z:W N):w6 j p o (a8 z)=w7 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (a8 z):=by let v:q4:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:q4:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,n5 p o a c (a8 d) m e=C8 v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[n5,C8,a8] at f ⊢;rw[f]};have hL:∀ a c d m e i,Fi j p o a c (a8 d) m e=O3 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Fi,O3,a8] at f ⊢;rw[f]};have hG:∀ a c d m e i,Fh j p o a c (a8 d) m e=O2 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Fh,O2,a8] at f ⊢;rw[f]};have a3:∀ a c d m e i,p5 j o a c (a8 d) m e=H3 j r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[p5,H3,a8] at f ⊢;rw[f]};have y:∀ a c d m e i,G9 o a c (a8 d) m e=H0 r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[G9,H0,a8] at f ⊢;rw[f]};have a4:∀ a c d m e i,o4 j p o a c (a8 d) m e=H2 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[o4,H2,a8] at f ⊢;rw[f,y]};have a2:∀ d c e i,E3 p o (a8 d) c e=H4 v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[E3,H4,a8] at f ⊢;rw[f,hF]};have a1:∀ d c e i,S7 j p o (a8 d) c e=N7 j v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[S7,N7,a8] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,E4 j p o (a8 d) c e=H5 j v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[E4,H5,a8] at f ⊢;rw[f,a4,a3]};unfold w6 w7;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma F6 (e c d:aa):AA (motive:=fun _=>aa) e (AA e AC d) c=AA (motive:=fun _=>aa) e AC (AA AB d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Gz (d b c:aa):AA (motive:=fun _=>aa) (AA d AC c) d b=AA (motive:=fun _=>aa) d AC (AA c AB b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev k5 (d:ℕ)(c:aa)(e:h9):h9:=fun a b p1 s1 pre mid post tt=>AA AB (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev A7 (e d:ℕ)(c:aa)(g f:h9):h9:=fun a b p1 s1 pre mid post tt=>AA (AA (k5 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev x6 (d e f:ℕ)(c:aa)(g h:h9):h9:=fun a b p1 s1 pre mid post tt=>AA (AA (k5 d c g a b p1 s1 pre mid post tt) (AA (k5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (k5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma R6 (v:ℕ)(a:N)(r j o i:h9)(f d m:W N)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(n5 r j a f (a8 d) m h=n5 o i a f (a8 d) m h)/\(p5 v j a f (a8 d) m h=p5 v i a f (a8 d) m h)/\(o4 v r j a f (a8 d) m h=o4 v o i a f (a8 d) m h):=by have cF:∀ d m h,n5 r j a f (a8 d) m h=n5 o i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[n5,a8] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,p5 v j a f (a8 d) m h=p5 v i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[p5,a8] at l ⊢;rw[l,z]};have y:∀ d m h,G9 j a f (a8 d) m h=G9 i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[G9,a8] at l ⊢;rw[l,z]};have a1:∀ d m h,o4 v r j a f (a8 d) m h=o4 v o i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[o4,a8] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma L7 (c j:ℕ)(l h:h9)(a:N)(e d m:W N)(f:ℕ):(F2 c l h a a.tt a.lo a.hi e (a8 d) m f=n5 (k5 c AB l) (k5 c AC h) a e (a8 d) m f)/\(N6 c j h a a.tt a.lo a.hi e (a8 d) m f=p5 j (k5 c AC h) a e (a8 d) m f)/\(N5 c j l h a a.tt a.lo a.hi e (a8 d) m f=o4 j (k5 c AB l) (k5 c AC h) a e (a8 d) m f):=by have r:∀ d m f,F2 c l h a a.tt a.lo a.hi e (a8 d) m f=n5 (k5 c AB l) (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[F2,n5,a8,k5] at i ⊢;rw[i,F6]};have p:∀ d m f,N6 c j h a a.tt a.lo a.hi e (a8 d) m f=p5 j (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N6,p5,a8,k5] at i ⊢;rw[i,F6,Gz]};have o:∀ d m f,W8 c h a a.tt a.lo a.hi e (a8 d) m f=G9 (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[W8,G9,a8,k5] at i ⊢;rw[i,F6]};have q:∀ d m f,N5 c j l h a a.tt a.lo a.hi e (a8 d) m f=o4 j (k5 c AB l) (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N5,o4,a8,k5] at i ⊢;rw[i,o,F6,F6]};exact⟨r d m f,p d m f,q d m f⟩
lemma W3 (c f:ℕ)(i h:h9)(m:W N):X3 c f i h (a8 m)=w6 f (k5 c AB i) (k5 c AC h) (a8 m):=by have r:∀ d e j,Du c i h (a8 d) e j=E3 (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Du,E3,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).1]};have p:∀ d e j,Dv c f i h (a8 d) e j=S7 f (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dv,S7,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Dw c f i h (a8 d) e j=E4 f (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dw,E4,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).2.1,(L7 c f i h a _ g [] _).2.2]};unfold X3 w6;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(L7 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Bl (h j v:ℕ)(hA r z p:h9)(a:N)(f d m:W N)(i:ℕ):let o:h9:=fun x b y s e c q t=>AA (k5 h AB hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:h9:=fun x b y s e c q t=>AA (k5 h AC r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(z6 h v hA r z p a a.tt a.lo a.hi f (a8 d) m i=n5 o l a f (a8 d) m i)/\(J6 h j v r p a a.tt a.lo a.hi f (a8 d) m i=p5 j l a f (a8 d) m i)/\(E0 h j v hA r z p a a.tt a.lo a.hi f (a8 d) m i=o4 j o l a f (a8 d) m i):=by intro o l;have hF:∀ d m i,z6 h v hA r z p a a.tt a.lo a.hi f (a8 d) m i=n5 o l a f (a8 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[z6,n5,a8,o,l,k5] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[i1,Bool.or_assoc]};have a0:∀ d m i,E0 h j v hA r z p a a.tt a.lo a.hi f (a8 d) m i=o4 j o l a f (a8 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[E0,o4,a8,o,l,k5] at ih ⊢;rw[ih];cases ble (lor b.tt (j3 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[i1,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Id (e h j o:ℕ)(r l y t:h9)(ws:W N):Co e h j o r l y t (a8 ws)=w6 h (x6 e j o AB r y) (x6 e j o AC l t) (a8 ws):=by set s:=x6 e j o AB r y;set m:=x6 e j o AC l t;have v:∀ a c d f,(beq a.tt j=AB->beq a.tt o=AB->F2 e r l a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\N6 e h l a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\N5 e h r l a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f)/\(beq a.tt j=AB->beq a.tt o=AC->z6 e j r l y t a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\J6 e h j l t a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h j r l y t a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f)/\(beq a.tt j=AC->z6 e o r l y t a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\J6 e h o l t a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h o r l y t a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f):=fun a c d f=>⟨fun i p=>let z:=L7 e h r l a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Bl e h j r l y t a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Bl e h o r l y t a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Da e j o r l y t (a8 d) c f=E3 s m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Da,E3,a8] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Db e h j o r l y t (a8 d) c f=E4 h s m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Db,E4,a8] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Co w6;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Ic (e h i:ℕ)(t r o l:h9)(y:W N):Cn e h i t r o l (a8 y)=w6 h (A7 e i AB t o) (A7 e i AC r l) (a8 y):=by set p:=A7 e i AB t o;set m:=A7 e i AC r l;have s:∀ a c d f,(beq a.tt i=AB->z6 e i t r o l a a.tt a.lo a.hi c (a8 d) [] f=n5 p m a c (a8 d) [] f/\J6 e h i r l a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h i t r o l a a.tt a.lo a.hi c (a8 d) [] f=o4 h p m a c (a8 d) [] f)/\(beq a.tt i=AC->n5 o l a c (a8 d) [] f=n5 p m a c (a8 d) [] f/\p5 h l a c (a8 d) [] f=p5 h m a c (a8 d) [] f/\o4 h o l a c (a8 d) [] f=o4 h p m a c (a8 d) [] f):=fun a c d f=>⟨fun j=>let z:=Bl e h i t r o l a c d [] f;let hc:=R6 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,A7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,A7];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>R6 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,A7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,A7];rw[j])⟩;have a1:∀ d c f,Cy e i t r o l (a8 d) c f=E3 p m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cy,E3,a8] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Cz e h i t r o l (a8 d) c f=E4 h p m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cz,E4,a8] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Cn w6;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Gs (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->b8->aa)(ws:W N):Bf v h l f y pz e (a8 ws)=w7 y (fun a b _ _ r i c s j z=>AA AB (Q6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA AB (Q7 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (a8 ws):=by let dA:=Q6 h l f pz e;let dO:=Q7 v h l f pz e;let fA:q4:=fun a b _ _ r i c s j z=>AA AB (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:q4:=fun a b _ _ r i c s j z=>AA AB (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,Y8 h dA dO a a.tt a.lo a.hi c (a8 d) m o=C8 fA fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Y8,C8,a8] at p ⊢;rw[p]};have a3:∀ a c d m t o,Dk h y dO a a.tt a.lo a.hi c (a8 d) m o=H3 y fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Dk,H3,a8] at p ⊢;rw[p,F6,Gz]};have a0:∀ a c d m t o,Cm h dO a a.tt a.lo a.hi c (a8 d) m o=H0 fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Cm,H0,a8] at p ⊢;rw[p,F6]};have a4:∀ a c d m t o,Dj h y dA dO a a.tt a.lo a.hi c (a8 d) m o=H2 y fA fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Dj,H2,a8] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Dl h dA dO (a8 d) c o=H4 fA fO (a8 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dl,H4,a8] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Dm h y dA dO (a8 d) c o=H5 y fA fO (a8 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dm,H5,a8] at p ⊢;rw[p,a4,a3]};unfold Bf w7;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Hj (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->b8->aa):∀ l i,M0 o p m j y v e g f (a8 l) i (c4 i)=AC<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=AC/\V9 o p m y v e g f a (d++i) (c4 (d++i)) (c4 c) (a8 c)=AC:=by intro l;induction l with | nil=>intro i;simp only[M0,a8,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold M0 at z ⊢;dsimp only[a8];rw[F6,i1,ad,N1,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Bp h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases F9 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Ze r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Ho (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->b8->aa){ws e c:W N}{a:N}(h:ws=e.reverse++a::c):V9 d m f ls t g j i a e (c4 e) (c4 c) (a8 c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (c4 e) (c4 c)) a.a0;let r:=e.reverse++c;let v:N:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;E1 ls a.tt q&&beq (land p f) f&&w8 d q ws&&((beq o m&&j q p (c4 (v::r)) (a8 (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (c4 (v::a::r)) (a8 (v::a::r))))):=by
 have hc:(ws.map N.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map N.tt).contains (xor d a.tt)||(c.map N.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>rfl
 unfold V9 w8;dsimp only;rw[Cf,Au,W9,hc];simp only[d4,BL,ch,List.map_nil,List.contains_nil,CD];cases E1 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>simp only[BD,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (d7 (e.reverse++c))=d7 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (c4 (e.reverse++c))=c4 (a::(e.reverse++c)):=rfl
   have s:lor (d6 (e.reverse++c)) (land a.s1 (d7 (e.reverse++c)))=d6 (a::(e.reverse++c)):=by
    rw[<- B5];change d6 _|||(a.s1&&&g5 _)=(a.s1&&&g5 _)|||d6 _;exact be _ _
   have hq:lor a.tt (j3 (e.reverse++c))=j3 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA AB c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[i1,a3];have a4:∀ (w:N) (l:W N),lor w.s0 (c4 l)=c4 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (c4 e) (c4 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (c4 e) (c4 c)) a.a0) a.s0) m<;>simp only[ai,BD,ak,CD,CE,bj,Bool.or_comm]<;>rfl
lemma B8 {d e c:W N}:lor (lor (d7 d) (d7 e)) (d7 c)=d7 (d4 d e c):=by simp only[d4,M2,B7,Q0,j2,bd]
lemma A0 {d e c:W N}:lor (lor (c4 d) (c4 e)) (c4 c)=c4 (d4 d e c):=by simp only[d4,m9,B7,Q0,j2,bd]
def l9 (b:ℕ)(a:aa)(c d:N):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def l8 (c b:ℕ)(a:aa)(e f:N)(d:W N):aa:=if a then J0 c (f8 b a e f).tt d else I6 (f8 b a e f).tt d
lemma G7 (c t:aa):AA AB t c=(c&&t):=by cases c<;>rfl
lemma Rb (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma D0 (w:N)(r:W N):b8.cons w (d7 r) (c4 r) (d6 r) (lor w.tt (j3 r)) (a8 r)=a8 (w::r):=rfl
lemma Hs (w x:N)(r:W N):lor (lor (d6 r) (land x.s1 (d7 r))) (land w.s1 (lor x.s1 (d7 r)))=d6 (w::x::r):=by change lor (lor (d6 r) (land x.s1 (d7 r))) (land w.s1 (d7 (x::r)))=_;rw[y9,y9]
lemma Za (w a b:N)(r:W N):lor (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (lor b.s1 (d7 r)))) (land w.s1 (lor a.s1 (lor b.s1 (d7 r))))=d6 (w::a::b::r):=by change lor (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (d7 (b::r)))) (land w.s1 (d7 (a::b::r)))=_;rw[y9,y9,y9]
lemma J3 {f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c)):(d4 d e c).length+2=f.length:=by rw[h];unfold d4;simp only[length_append,List.length_reverse,aF];omega
lemma G0 (c x:N)(r:W N):b8.cons c (lor x.s1 (d7 r)) (lor x.s0 (c4 r)) (lor (d6 r) (land x.s1 (d7 r))) (lor c.tt (lor x.tt (j3 r))) (b8.cons x (d7 r) (c4 r) (d6 r) (lor x.tt (j3 r)) (a8 r))=a8 (c::x::r):=by simp only[a8,y9];rfl
lemma Bj (c a b:N)(r:W N):b8.cons c (lor a.s1 (lor b.s1 (d7 r))) (lor a.s0 (lor b.s0 (c4 r))) (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (lor b.s1 (d7 r)))) (lor c.tt (lor a.tt (lor b.tt (j3 r)))) (b8.cons a (lor b.s1 (d7 r)) (lor b.s0 (c4 r)) (lor (d6 r) (land b.s1 (d7 r))) (lor a.tt (lor b.tt (j3 r))) (b8.cons b (d7 r) (c4 r) (d6 r) (lor b.tt (j3 r)) (a8 r)))=a8 (c::a::b::r):=by have e:lor (d6 r) (land b.s1 (d7 r))=d6 (b::r):=y9 b r;have d:lor (d6 (b::r)) (land a.s1 (lor b.s1 (d7 r)))=d6 (a::b::r):=y9 a (b::r);simp only[e,d];rfl
lemma Gm {c:ℕ}{w x:N}{r:W N}(h:beq (lor (lor (c4 r) w.s0) x.s0) c=AC):c4 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||c4 _)=(c4 _|||_)|||x.s0;rw[be x.s0 (c4 _),<- bd,be _ (c4 _)]
lemma Hf {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+3):AA ((g8 f c d g e m).fMono l j i (c4 r) (a8 r)) ((g8 f c d g e m).fTight l j (c4 r) (a8 r)) (beq i (succ (succ (succ m))))=f7 f c d g e (m+2) AB l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact F8 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (F5 f c d g e m l j r (by omega)).1}
lemma Cb {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+1):AA ((g8 f c d g e m).fD2 l j i (c4 r) (a8 r)) ((g8 f c d g e m).fD1 l j (c4 r) (d6 r) (a8 r)) (beq (succ (succ i)) (succ (succ (succ m))))=f7 f c d g e (m+2) AC l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Ia f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Bu f c d g e m l j r (by omega)}
lemma De (j e:ℕ)(d:aa){ws f g c:W N}{a b:N}(s:ws=f.reverse++a::(g.reverse++b::c))(k:N->ℕ->ℕ->ℕ->ℕ->b8->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (y6 t a b f g (a8 c) fun v y p q o=>t9 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (y7 j t a b f g (a8 c) fun v y p q o=>u5 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(l8 j e d a b ws&&k (f8 e d a b) (d7 (d4 f g c)) (c4 (d4 f g c)) (d6 (d4 f g c)) (j3 (d4 f g c)) (a8 (d4 f g c))):=by cases d;{simp only[l8,f8,t9,k7];rw[P4 _ s]};{simp only[l8,f8,u5,i7];rw[P5 _ _ s]}
lemma Gq (l:ℕ)(i:W N)(y v:q4)(P:aa->N->N->W N->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (d7 d) (d7 e)) (d7 c) (lor (c4 d) (c4 e)) (c4 c) d e (a8 c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (d4 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,m7 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=AC/\P f a b (d4 d e c)=AC;(w7 l y v (a8 i)=AC->Ex)/\((i.map N.tt).Nodup->Ex->w7 l y v (a8 i)=AC):=by intro Ex;have ⟨h1,h2⟩:=B4 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨AB,j,(h AB d a e b c g).symm.trans p⟩};{exact⟨AC,j,(h AC d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h AB d a e b c g).trans m⟩};{exact inr ⟨j,(h AC d a e b c g).trans m⟩}}
def Q9 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=f8 a b i j;let g:=l9 k b i j;beq (lor (c4 m) h.s0) f&&beq (land g a) a&&l8 c a b i j l&&f7 c d e f a (n+2) AB h.tt g (h::m)
def M3 (f b d e a m p o:ℕ)(h:aa)(i j:N)(q n:W N):aa:=let g:=f8 a h i j;let c:=l9 o h i j;let l:=lor (c4 n) g.s0;let k:=l8 f a h i j q;beq (land c a) a&&((beq l e&&k&&f7 f b d e a (m+2) AB g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def I4 (e f g b a o m:ℕ)(c:aa)(j k:N)(n l:W N):aa:=let d:=f8 a c j k;let h:=l9 m c j k;let i:=d7 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&k9 b (d::l)&&l8 e a c j k n&&f7 e f g b a (o+2) AC d.tt h (d::l)
def B9 (f d g b a o p:ℕ)(h:aa)(i j:N)(q m:W N):aa:=let c:=f8 a h i j;let e:=l9 p h i j;let l:=d7 m;let n:=lor (c4 m) c.s0;let k:=l8 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&k9 b (c::m)&&k&&f7 f d g b a (o+2) AC c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&f7 f d g b a (o+2) AC c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&f7 f d g b a (o+2) AC c.tt (sub e j.c) (c::j::m)))
def q9 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=f8 a b i j;let g:=l9 k b i j;beq (lor (d7 m) h.s1) f&&beq (land g a) a&&l8 c a b i j l&&f7 c d e f a (n+2) AC h.tt g (h::m)
def p3 (g d f b a p q:ℕ)(k h:aa)(i j:N)(r m:W N):aa:=let c:=f8 a h i j;let e:=l9 q h i j;let o:=d7 m;let n:=lor o c.s1;let l:=l8 g a h i j r;beq (land e a) a&&((beq n b&&l&&f7 g d f b a (p+2) AC c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&z5 b o c.s0 c.a0 i.s0 i.a0&&k9 b (c::i::m)&&l&&f7 g d f b a (p+2) AC c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&z5 b o c.s0 c.a0 j.s0 j.a0&&k9 b (c::j::m)&&l&&f7 g d f b a (p+2) AC c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&f7 g d f b a (p+2) AC c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def X0 (f b e c a n p o:ℕ)(h:aa)(i j:N)(q l:W N):aa:=let g:=f8 a h i j;let d:=l9 o h i j;let m:=lor (d7 l) g.s1;let k:=l8 f a h i j q;beq (land d a) a&&((beq m c&&k&&f7 f b e c a (n+2) AC g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&f7 f b e c a (n+2) AC g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&f7 f b e c a (n+2) AC g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then k9 c (g::i::j::l)&&f7 f b e c a (n+2) AC g.tt (sub (sub d i.c) j.c) (g::i::j::l) else f7 f b e c a (n+2) AC g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Bm {l f i g c m r:ℕ}(d:aa){s h j e:W N}{a b:N}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA AB ((if d then Q7 l g c (shiftRight c 5) r (g8 l f i g c m).fTight else Q6 g c (shiftRight c 5) r (g8 l f i g c m).fTight) a b h j (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c4 h) (c4 j)) (c4 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=Q9 l f i g c m r d a b s (d4 h j e):=by have hr:=J3 o;have p:=(F5 l f i g c m (f8 c d a b).tt (l9 r d a b) (f8 c d a b::d4 h j e) (by simp;omega)).1;cases d;{simp only[Q9,l8,l9,f8,Q6,k7] at p ⊢;rw[A0];cases t:beq (lor (c4 (d4 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[P4 _ o];dsimp only[t9,Nat.add];have q:c4 (f8 c AB a b::d4 h j e)=g:=(be _ _).trans (beq_eq.mp t);simp only[f8,k7] at q;rw[q] at p;rw[D0,p];simp};{simp only[Q9,l8,l9,f8,Q7,i7] at p ⊢;rw[A0];cases t:beq (lor (c4 (d4 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[P5 _ _ o];dsimp only[u5,Nat.add];have q:c4 (f8 c AC a b::d4 h j e)=g:=(be _ _).trans (beq_eq.mp t);simp only[f8,i7] at q;rw[q] at p;rw[D0,p];simp}
lemma P9 {j f i l c m p:ℕ}(d:aa){t g h e:W N}{a b:N}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then R5 j c (shiftRight c 5) p (g8 j f i l c m).fD1 else R2 c (shiftRight c 5) p (g8 j f i l c m).fD1) a b (lor (d7 g) (d7 h)) (d7 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (d7 g) (d7 h)) (d7 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=q9 j f i l c m p d a b t (d4 g h e):=by have hr:=J3 o;have r:=y9 (f8 c d a b) (d4 g h e);have s:lor (f8 c d a b).s0 (c4 (d4 g h e))=c4 (f8 c d a b::d4 g h e):=rfl;have q:=Bu j f i l c m (f8 c d a b).tt (l9 p d a b) (f8 c d a b::d4 g h e) (by simp;omega);cases d;{simp only[q9,l8,l9,f8,R2,k7] at r s q ⊢;rw[B8];cases beq (lor (d7 (d4 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[P4 _ o];dsimp only[t9,Nat.add];rw[r,s,D0,q];simp};{simp only[q9,l8,l9,f8,R5,i7] at r s q ⊢;rw[B8];cases beq (lor (d7 (d4 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[P5 _ _ o];dsimp only[u5,Nat.add];rw[r,s,D0,q];simp}
lemma F7 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W N}{a b:N}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=AC->c4 ws=f):(if i then L4 g f c (shiftRight c 5) pz h (g8 g d e f c m).fTight (g8 g d e f c m).fD0 (g8 g d e f c m).fD1 else L1 f c (shiftRight c 5) pz h (g8 g d e f c m).fTight (g8 g d e f c m).fD0 (g8 g d e f c m).fD1) a b (lor (d7 o) (d7 p)) (d7 j) o p (a8 j) (if i then lor a.tt b.tt else land a.tt b.tt)=p3 g d e f c m pz h i a b ws (d4 o p j):=by have hrl:=J3 a3;set w:=f8 c i a b;set r:=d4 o p j;set l:=l9 pz i a b;have a1:=Fy f w a o p j;have a0:=Fy f w b o p j;have a4:=y9 w r;have b1:lor w.s0 (c4 r)=c4 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (c4 r))=c4 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (c4 r))=c4 (w::b::r):=rfl;have z:=Bu g d e f c m w.tt l (w::r) (by simp;omega);have y:=Q3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=Q3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=D0 w r;have s:=G0 w a r;have q:=G0 w b r;have t:=Bj w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(l8 g c i a b ws&&(g8 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (a8 (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&l8 g c i a b ws&&f7 g d e f c (m+2) AC w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:c4 (w::a::b::r)=f:=by{rw[m9,Ax,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(F5 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,p3,l8,l9,f8,L1,Bz,Hw,k7] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[B8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,G7,P4 _ a3,t9,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Rb _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,p3,l8,l9,f8,L4,Cd,Ib,i7] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[B8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,G7,P5 _ _ a3,u5,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Rb _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Bg {l f i j c m s:ℕ}(d:aa){v g h e:W N}{a b:N}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then Cu l j c (shiftRight c 5) s (g8 l f i j c m).fD0 else Cp j c (shiftRight c 5) s (g8 l f i j c m).fD0) a b (lor (d7 g) (d7 h)) (d7 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (d7 g) (d7 h)) (d7 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=I4 l f i j c m s d a b v (d4 g h e):=by have hr:=J3 r;have q:=Fx j (f8 c d a b) g h e;have t:lor (f8 c d a b).s0 (c4 (d4 g h e))=c4 (f8 c d a b::d4 g h e):=rfl;have p:=D0 (f8 c d a b) (d4 g h e);have o:=Q3 l f i j c m (f8 c d a b).tt (l9 s d a b) (f8 c d a b::d4 g h e) (by simp;omega);cases d;{simp only[I4,l8,l9,f8,Cp,k7] at q t p o ⊢;rw[B8,q,P4 _ r];simp only[t9,t,p,o,i1,G7];ac_rfl};{simp only[I4,l8,l9,f8,Cu,i7] at q t p o ⊢;rw[B8,q,P5 _ _ r];simp only[u5,t,p,o,i1,G7];ac_rfl}
lemma Gy {e d f g c m ls pz:ℕ}{t:W N}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,m7 ls a.tt b.tt (f8 c h a b).tt=AC/\B9 e d f g c m pz h a b t (d4 q s i)=AC;(V6 e g c (shiftRight c 5) ls pz (g8 e d f g c m).fTight (g8 e d f g c m).fD0 (a8 t)=AC->Ex)/\((t.map N.tt).Nodup->Ex->V6 e g c (shiftRight c 5) ls pz (g8 e d f g c m).fTight (g8 e d f g c m).fD0 (a8 t)=AC):=by unfold V6;apply Gq ls t _ _ (fun h a b r=>B9 e d f g c m pz h a b t r);intro h q a s b i a2;have:=J3 a2;set w:=f8 c h a b;set r:=d4 q s i;set p:=l9 pz h a b;set fr:=l8 e c h a b t;have a3:∀ (x:N) (px:ℕ),AA AB (AA AB (fr&&(g8 e d f g c m).fTight w.tt px g (a8 (w::x::r))) (beq (land px c) c)) (beq (lor (lor (c4 r) w.s0) x.s0) g)=(beq (lor (lor (c4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&f7 e d f g c (m+2) AC w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (c4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(F5 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Gm hb] at hf;rw[hf];simp};have a1:=Fx g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=Q3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=D0 w r;have l:=G0 w a r;have j:=G0 w b r;have h0:lor w.s0 (c4 r)=c4 (w::r):=rfl;have y:=De e c h a2;cases h;{simp only[B9,w,r,p,fr,l8,l9,f8,k7] at a1 a0 z o v l j h0 y ⊢;rw[B8,A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,y,v,l,j];rw[h0,a0,z,a1,o];simp only[G7];ac_rfl};{simp only[B9,w,r,p,fr,l8,l9,f8,i7] at a1 a0 z o v l j h0 y ⊢;rw[B8,A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,y,v,l,j];rw[h0,a0,z,a1,o];simp only[G7];ac_rfl}
lemma Gh {f d e g c m ls pz:ℕ}{j:W N}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,m7 ls a.tt b.tt (f8 c h a b).tt=AC/\M3 f d e g c m j.length pz h a b j (d4 v y l)=AC;(K9 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (g8 f d e g c m).fTight (g8 f d e g c m).fMono (a8 j)=AC->Ex)/\((j.map N.tt).Nodup->Ex->K9 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (g8 f d e g c m).fTight (g8 f d e g c m).fMono (a8 j)=AC):=by unfold K9;apply Gq ls j _ _ (fun h a b r=>M3 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=J3 a3;set w:=f8 c h a b;set r:=d4 v y l;set i:=l9 pz h a b;set fr:=l8 f c h a b j;have hD:AA AB (fr&&(g8 f d e g c m).fMono w.tt i (sub j.length 1) g (a8 (w::r))) (beq (lor (c4 r) w.s0) g)=(beq (lor (c4 r) w.s0) g&&fr&&f7 f d e g c (m+2) AB w.tt i (w::r)):=by{cases hb:beq (lor (c4 r) w.s0) g;simp;have hm:c4 (w::r)=g:=(be _ _).trans (beq_eq.mp hb);have hf:=F8 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:N) (px:ℕ),AA AB (AA AB (fr&&AA ((g8 f d e g c m).fMono w.tt px j.length g (a8 (w::x::r))) ((g8 f d e g c m).fTight w.tt px g (a8 (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (c4 r) w.s0) x.s0) g)=(beq (lor (lor (c4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&f7 f d e g c (m+2) AB w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (c4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Gm hb,Hf (by simp;omega) b0];simp};have s:AA AB (AA AB (fr&&AA ((g8 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (c4 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (c4 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&f7 f d e g c (m+2) AB w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Hf (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=D0 w r;have p:=G0 w a r;have o:=G0 w b r;have q:=Bj w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (c4 r)))=c4 (w::a::b::r):=rfl;have a0:=De f c h a3;cases h;{simp only[M3,w,r,i,fr,l8,l9,f8,k7] at hD a2 a1 s z p o q t a0 ⊢;rw[A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[M3,w,r,i,fr,l8,l9,f8,i7] at hD a2 a1 s z p o q t a0 ⊢;rw[A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Ca {f d e i c m o pz:ℕ}(g:aa){ws p q l:W N}{a b:N}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=l9 pz g a b;let r5:=g8 f d e i c m;AA AB (X2 f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (d7 p) (d7 q)) (d7 l) p q (a8 l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=X0 f d e i c m o pz g a b ws (d4 p q l):=by have hrl:=J3 a2;set w:=f8 c g a b;set r:=d4 p q l;set j:=l9 pz g a b;set fr:=l8 f c g a b ws;have hD:=Ia f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Cb f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Cb f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((g8 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (c4 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (c4 (w::a::b::r)) (d6 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA AB ((g8 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (c4 (w::a::b::r)) (a8 (w::a::b::r))) (Q5 i (a8 (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then k9 i (w::a::b::r)&&f7 f d e i c (m+2) AC w.tt (sub (sub j a.c) b.c) (w::a::b::r) else f7 f d e i c (m+2) AC w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[k7];exact Cb (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Yp,G7,Q3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[X0,X2];rw[B8];cases beq (land j c) c;simp;simp only[ai,i1,De f c g a2];have a1:=D0 w r;have t:=G0 w a r;have s:=G0 w b r;have v:=Bj w a b r;have b2:lor w.s0 (c4 r)=c4 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (c4 r))=c4 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (c4 r))=c4 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (c4 r)))=c4 (w::a::b::r):=rfl;have a4:=Hs w a r;have a3:=Hs w b r;have y:=Za w a b r;dsimp only[w,r,j,fr,f8] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[G7];ac_rfl
lemma Zu (d:aa){e f c:W N}:lor (lor (c6 d e) (c6 d f)) (c6 d c)=c6 d (d4 e f c):=by cases d;rw[<- m9,<- m9,<- m9,<- m9];exact A0;rw[<- M2,<- M2,<- M2,<- M2];exact B8
lemma I0 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W N)(a b:N)(q:aa)(P:j1->aa):(p7 t m j d f p ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d v) (c6 d y)) (d4 v y s) s q).any P=AC<->let w:=f8 j q a b;let o:=l9 pz q a b;let r:=d4 v y s;let z:=c6 d r;let bD:=lor z (f9 d w);m7 ls a.tt b.tt w.tt=AC/\beq (land o j) j=AC/\l8 t j q a b ws=AC/\((ble (sub p 1) f=AC/\beq bD m=AC/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=AC/\(if d&&beq p f then k9 m (w::r)=AC/\P ⟨w.tt,o,w::r⟩=AC else P ⟨w.tt,o,w::r⟩=AC))\/(ble p f=AC/\beq (land (sub o a.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d a)) m)=AC/\(!(d&&beq (succ p) f)||z5 m z w.s0 w.a0 a.s0 a.a0)=AC/\(if d&&beq p f then beq (c6 AB (w::a::r)) m=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC else if d&&beq (succ p) f then k9 m (w::a::r)=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC else P ⟨w.tt,sub o a.c,w::a::r⟩=AC))\/(ble p f=AC/\beq (land (sub o b.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d b)) m)=AC/\(!(d&&beq (succ p) f)||z5 m z w.s0 w.a0 b.s0 b.a0)=AC/\(if d&&beq p f then beq (c6 AB (w::b::r)) m=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC else if d&&beq (succ p) f then k9 m (w::b::r)=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC else P ⟨w.tt,sub o b.c,w::b::r⟩=AC))\/(ble (succ p) f=AC/\beq (land (sub (sub o a.c) b.c) j) j=AC/\(if d&&beq (succ p) f then beq (c6 AB (w::a::b::r)) m=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC else if d&&beq (succ (succ p)) f then k9 m (w::a::b::r)=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC))):=by dsimp only;unfold p7;have h1:∀ (c:aa) (l:W j1),(if !c then [] else l).any P=AC<->c=AC/\l.any P=AC:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W N),(if c then C1 m e g i h l else []).any P=AC<->c=AC/\(if e then beq (c6 AB l) m=AC/\P ⟨i,h,l⟩=AC else if g then k9 m l=AC/\P ⟨i,h,l⟩=AC else P ⟨i,h,l⟩=AC):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[Zq]};cases q<;>(simp only[f8,l9,l8,ac,↓reduceIte,h1,any_append,ad,h2,Zu];cases d<;>simp only[f9,ac,↓reduceIte,BD,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Gf {h d f o c m q p:ℕ}{i j l e:W N}{a b:N}(g:aa)(r:i.length=m+4):(m7 q a.tt b.tt (f8 c g a b).tt=AC/\Q9 h d f o c m p g a b i (d4 j l e)=AC)<->(p7 h o c AB (succ (succ (succ m))) i.length q p i a b (f9 AB a) (f9 AB b) (lor (c6 AB j) (c6 AB l)) (d4 j l e) e g).any (fun s=>f7 h d f o c (m+2) AB s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[Q9,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),D7 (by omega:succ (succ (succ m)) < i.length),D7 (by omega:succ (succ (succ m)) < succ i.length),f9,m9,ac,↓reduceIte,BD,ah,aj,true_and,false_and,or_false,af];tauto
lemma Gp {h d f l c m r q:ℕ}{o i j e:W N}{a b:N}(g:aa)(p:o.length<=m+3):(m7 r a.tt b.tt (f8 c g a b).tt=AC/\M3 h d f l c m o.length q g a b o (d4 i j e)=AC)<->(p7 h l c AB (succ (succ (succ m))) o.length r q o a b (f9 AB a) (f9 AB b) (lor (c6 AB i) (c6 AB j)) (d4 i j e) e g).any (fun s=>f7 h d f l c (m+2) AB s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[M3,R1 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,f9,m9,ac,↓reduceIte,BD,ah,aj,ak,true_and,af,ad];tauto
lemma Ha {i d g o c m q p:ℕ}{e j l f:W N}{a b:N}(h:aa)(r:succ e.length < m+3):(m7 q a.tt b.tt (f8 c h a b).tt=AC/\X0 i d g o c m e.length p h a b e (d4 j l f)=AC)<->(p7 i o c AC (succ (succ (succ m))) e.length q p e a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC l)) (d4 j l f) f h).any (fun s=>f7 i d g o c (m+2) AC s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[X0,R1 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),n8 (by omega:e.length≠succ (succ (succ m))),n8 (by omega:succ e.length≠succ (succ (succ m))),f9,M2,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma I1 {g c d j e m p:ℕ}{i f:aa}{a b:N}{o r:W N}(h:q9 g c d j e m p f a b o r=AC):p3 g c d j e m p i f a b o r=AC:=by unfold q9 at h;unfold p3;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma Xw {g c d i e m o:ℕ}{f:aa}{a b:N}{l r:W N}(h:I4 g c d i e m o f a b l r=AC):B9 g c d i e m o f a b l r=AC:=by unfold I4 at h;unfold B9;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Bq {h d f i c m o z:ℕ}(e:aa){q j l g:W N}{a b:N}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=g8 h d f i c m;let t:=shiftRight c 5;A7 i z e (if e then R5 h c t o p.fD1 else R2 c t o p.fD1) (if e then L4 h i c t o AB p.fTight p.fD0 p.fD1 else L1 i c t o AB p.fTight p.fD0 p.fD1) a b (lor (d7 j) (d7 l)) (d7 g) j l (a8 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (q9 h d f i c m o e a b q (d4 j l g)) (p3 h d f i c m o AB e a b q (d4 j l g)) (beq b.tt z)) (p3 h d f i c m o AB e a b q (d4 j l g)) (beq a.tt z):=by have y:=@P9 h d f i c m o e q j l g a b r s;have v:=@F7 h d f i c m o AB e q j l g a b r s (by simp);cases e;{simp only[k7] at y v ⊢;dsimp only[A7,k5];rw[y,v]};{simp only[i7] at y v ⊢;dsimp only[A7,k5];rw[y,v]}
lemma Br {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W N}{a b:N}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=g8 h d f i c m;let t:=shiftRight c 5;x6 i v1 z e (if e then R5 h c t o q.fD1 else R2 c t o q.fD1) (if e then L4 h i c t o AB q.fTight q.fD0 q.fD1 else L1 i c t o AB q.fTight q.fD0 q.fD1) a b (lor (d7 j) (d7 l)) (d7 g) j l (a8 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (q9 h d f i c m o e a b p (d4 j l g)) (AA (q9 h d f i c m o e a b p (d4 j l g)) (p3 h d f i c m o AB e a b p (d4 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (q9 h d f i c m o e a b p (d4 j l g)) (p3 h d f i c m o AB e a b p (d4 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@P9 h d f i c m o e p j l g a b r s;have v:=@F7 h d f i c m o AB e p j l g a b r s (by simp);cases e;{simp only[k7] at y v ⊢;dsimp only[x6,k5];rw[y,v]};{simp only[i7] at y v ⊢;dsimp only[x6,k5];rw[y,v]}
lemma Ga (j l i e r t s:ℕ)(q:W N)(P:j1->aa):∀ g f,(t8 j l i e r t s q g f (c4 f)).any P=AC<->∃ d a c,g=d.reverse++a::c/\(J1 j l i e r t s q a (c4 (d++f)) ((d++f).reverse++c) c).any P=AC:=by intro g;induction g with | nil=>intro f;simp only[t8,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[t8,any_append,ad,N1,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases F9 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[cj] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma aG (i g l t c m:ℕ)(p:aa×j1):f7 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=AC->(n7 g p.2.ws||(C2 i t c (succ (succ m)) p).any (fun q=>f7 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold f7 at h;dsimp only at h;rw[I9,C3] at h;rw[ad];cases d0:n7 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=g8 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->b8->aa),z.length<=m+3->(a1=AC->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (c4 r) (a8 r)=f7 i g l t c (m+2) AB c0 b4 r)->(a1=AC->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (c4 r) (a8 r)=f7 i g l t c (m+2) AB c0 b4 r)->w9 i t c (c4 z) ls pz a1 nD nK (a8 z)=AC->(t8 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) AB s.ls s.pz s.ws)=AC:=by{intro a1 nD nK l2 i4 r1 r0 hu;unfold w9 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Hj _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Ho i t c ls pz a1 nD nK hs] at hh;apply (Ga _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold J1;simp only[a0,b1,r2,m9,ag,ac,↓reduceIte,any_append,Ie,List.any_cons,any_nil,CD,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (i4 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:q4),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->(if e then v else y) a b (lor (d7 j) (d7 o)) (d7 f) (lor (c4 j) (c4 o)) (c4 f) j o (a8 f) (f8 c e a b).tt=AC->(p7 i t c d (succ (succ (succ m))) z.length ls pz z a b (f9 d a) (f9 d b) (lor (c6 d j) (c6 d o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) d s.ls s.pz s.ws)=AC)->w7 ls y v (a8 z)=AC->(p4 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) d s.ls s.pz s.ws)=AC:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(B4 ..).1 l3;apply (F4 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨AB,i0 AB a b j o f hs a0 hy⟩;exact⟨AC,i0 AC a b j o f hs a0 hv⟩};have b0:z.length=m+4->(g8 i g l t c (succ m)).fTight ls pz (c4 z) (a8 z)=AC->(if beq (c6 AB z) t then (p4 i t c AB (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=AC:=fun f0 ht=>by{dsimp only[g8] at ht;cases a4:beq (c4 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Gs] at ht;rw[<- m9,a4];simp only[i7,AT,bk];exact a3 AB _ _ (fun e a b j o f hs a0 h1=>(Gf e f0).mp ⟨a0,by cases e<;>exact (Bm _ f0 hs).symm.trans h1⟩) ht};unfold C2;rw[C3];cases nb;{simp only[ah,aj,i7] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[g8] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (c4 z) t=AC/\K9 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (a8 z)=AC:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L2 g h1,d0] at h;exact Bp h;simp only[n8 h1] at h;exact Bp h};rw[<- m9,m1.1];simp only[i7,AT,bk];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Gh b2).1 m1.2;apply (F4 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Gp e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bk,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[g8] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:R3 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (c4 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 z)=AC:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L2 g h1,d0] at h;exact h;simp only[n8 h1] at h;exact h};unfold R3 at k2;rw[i1,ad] at k2;rcases k2 with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>(Ha e e4).mp ⟨a0,by cases e<;>exact (Ca _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 AC _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact F8 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact F8 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[g8] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=AC->c4 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->p3 i g l t c m pz d3 e a b z (d4 j o f)=AC->(p7 i t c AC (succ (succ (succ m))) z.length ls pz z a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) AC s.ls s.pz s.ws)=AC:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[I0];dsimp only;simp only[p3,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[R1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),n8 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [Ax,<- hs,l1 p2],he⟩))⟩}};have c2:w9 i t c (c4 z) ls pz AC (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (a8 z)=AC->(t8 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) AB s.ls s.pz s.ws)=AC:=fun hu=>c1 AC _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=F8 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(F5 i g l t c m _ _ r (by omega)).1) hu;unfold Cr at h;cases a4:beq (c4 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Ir] at h;cases hf:z.filter (fun w=>!k6 (xor t (d6 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>exact (F7 AB _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[Ic,u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Bq _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact I1 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Id,u8] at h;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Br _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases k8:beq b.tt u1.tt<;>simp only[t3,t2,t0,k8] at d1<;>first | exact I1 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[W3,u8] at h;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (I1 (by cases e<;>exact (P9 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AC (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (F7 AC _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[g8] at h;have g0:=beq_eq.mp h3;unfold Cq at h;rw[i1,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->B9 i g l t c m pz e a b z (d4 j o f)=AC->(p7 i t c AC (succ (succ (succ m))) z.length ls pz z a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) AC s.ls s.pz s.ws)=AC:=fun e a b j o f _ a0 hP=>by{rw[I0];dsimp only;simp only[B9,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[R1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),n8 (by omega:succ z.length≠succ (succ (succ m))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[V1,A0];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[V1,A0];exact k3,he⟩))⟩}};cases a4:beq (c4 z) t;{rw[a4] at hb;rw[W3,u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (Xw (by cases e<;>exact (Bg _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Gy g0).1 hb;apply (F4 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 AB _ _ b2 (by simp) (fun _ _ r hr=>(F5 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[i7];exact b0 (beq_eq.mp h4) h}}
lemma Wz (e c f g d m:ℕ)(o:W (aa×j1))(j:o.all (fun p=>!n7 c p.2.ws)=AC)(i:(o.flatMap (C2 e g d (succ (succ m)))).all (fun q=>!f7 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by rw[bl] at j i ⊢;intro p s;have y:n7 c p.2.ws=AB:=by{simpa using j p s};rw[cb];cases h:f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=aG e c f g d m p h;rw[y,ak,bq] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (C2 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Go (f c e g d l:ℕ)(j:W j1)(i:j.all (fun s=>!n7 c s.ws)=AC)(h:(j.flatMap (fun s=>C2 f g d (succ (succ l)) (AC,s))).all (fun q=>!f7 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!f7 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by have m:=Wz f c e g d l (j.map (fun s=>(AC,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def i3 (a:W N):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def A8 (c a b e:ℕ)(d:W N):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (i3 d)) a) a&&beq (c6 (!beq d.length (e+1)) d) c&&(if beq d.length e then k9 c d else AC)
end FastEval
section Soundness
def R4 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d9 x l<=1/\(d9 x l=1->P l)
structure f4 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:N):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u7 pairs w.tt
 hhi:w.hi=u6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:R4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:R4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=t6 lanes.length^^^w.c
lemma y8 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:N}(e:f4 M d c w):R4 w.c c.length (fun l=>i2 (c.getD l (0,0)).1 w.tt=AC):=by refine⟨e.hc ▸ w3 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,A4];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Cl p n;refine⟨m,fun g=>(D1 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma o8 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma o9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by rw[e.hs1,e.hlo,e.hhi,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma z9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma Zb {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bI {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f4 M d c a)(f:f4 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;f4 M d c ⟨y,o,v,t,m,z,s,r,q,t6 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[D2,e.sub,f.sub]};{rw[e.hlo,f.hlo,bB]};{rw[e.hhi,f.hhi,aZ]};{refine⟨w3 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[A4];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Cl u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D2];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BT]}};{refine⟨y5 e.hb.1,fun l g=>?_⟩;rw[B6];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=W2 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D2,uP (j i).1,vP (j i).2,cd]}
lemma bY {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f4 M d c a)(f:f4 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;f4 M d c ⟨y,o,v,t,m,z,s,r,q,t6 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[G3,e.sub,f.sub]};{rw[e.hlo,f.hlo,bS]};{rw[e.hhi,f.hhi,bM]};{refine⟨y5 e.ha.1,fun l g=>?_⟩;rw[B6];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=W2 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[G3,uP (j i).1,vP (j i).2];rfl};{refine⟨w3 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[A4];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Cl u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[G3];rcases j i with h | h;{rw[uP h,be,Q2 (by rw[bf,cd])]};{rw[vP h,Q2 (by rw[bf,cd])]}}
lemma bJ {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:N}(j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC)(f:∀ p ∈ d,p.1&&&M=p.1)(e:f4 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;f4 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,bC (fun o h=>(j o h).1)]};{rw[e.hhi,bA (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,w5,w4];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cm,cn m];exact bv m};dsimp only;rw[L5 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cm,cn m];exact bv m};dsimp only;rw[L5 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,be]};{exact e.hnc}
lemma Zr {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:f4 M j c a)(q:f4 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=d9 r l)(a0:∀ l < c.length,d9 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:N),f4 M j c w->∀ l < c.length,¬(d9 w.a l=1/\d9 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cm,cn e];exact bv e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Aw c.length r (a.c&&&b.c) o (y5 (y8 i).1) (fun l e=>by
  rw[B6];have h0:=a0 l e;have h1:=((y8 i).2 l e).1;have h2:=((y8 q).2 l e).1;have h3:=(W2 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d9 d l<=1/\d9 d l+d9 (a.c&&&b.c) l=d9 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=p6 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=p6 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact Xs c.length _ _ t.1 s.1 (fun l e=>by
   change d9 (r - d) l=d9 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d9 a.nc l=1^^^(d9 a.a l|||d9 a.b l)/\d9 b.nc l=1^^^(d9 b.a l|||d9 b.b l) /\
   d9 a.c l=d9 a.a l|||d9 a.b l/\d9 b.c l=d9 b.a l|||d9 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,If,Gb _ _ e,A4],
   by rw[q.hnc,q.hc,If,Gb _ _ e,A4],
   by rw[i.hc,A4],by rw[q.hc,A4]⟩
 cases m<;>simp only[↓reduceIte,ac,j5,j2]
 . exact b0 _ _ (w3 (y5 i.ha.1) (y5 q.ha.1))
    (w3 (w3 i.ha.1 q.ha.1) (y5 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[A4,B6,e1,e2,e3,e4] using Zd (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (w3 (y5 i.hb.1) (y5 q.hb.1))
    (w3 (y5 i.ha.1) (w3 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[A4,B6,e1,e2,e3,e4] using Zo (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma Xc {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(h:f4 M d c a)(g:f4 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;d9 (a.c&&&b.c) l<=d9 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,B6,A4];{exact Xr o m j i};{exact Ye o m j i}
lemma aW (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bH (M p q:ℕ)(e:M.testBit p=AC)(d:M.testBit q=AC)(a z:ℕ)(c:z ∈ g7 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g7,bb,bc] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma M4 (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aO (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma P8 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB){nu:ℕ}{s:W ℕ}{m:W N}(j:∀ w ∈ m,f4 M c g w)(h:i9 (g1 M) (g7 M) e nu s (m.map N.tt).toFinset):c6 AC m=2^c.length - 1:=by apply ao;intro r;rw[n6,ap];by_cases l:r < c.length;{simp only[l,decide_true,bq];have f:=y _ (bv l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=Wr (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (aW M c[r].1 c[r].2) (bH M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[o9 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(f9 AC w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bq.mp h1;change w.s1.testBit r=AC at i;rw[o9 (j w p)] at i;simp[l] at i}}
lemma Bb {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB){v:W ℕ}{m:W N}(i:∀ w ∈ m,f4 M c f w)(h:i9 (g1 M) (g7 M) e 0 v (m.map N.tt).toFinset):c6 AB m=2^c.length - 1:=by apply ao;intro r;rw[n6,ap];by_cases j:r < c.length;{simp only[j,decide_true,bq];have l:=z _ (bv j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=Ws (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) q (M4 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[o8 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(f9 AB w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bq.mp h1;change w.s0.testBit r=AC at g;rw[o8 (i w p)] at g;simp[j] at g}}
lemma K6 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB){k nu:ℕ}{v:W ℕ}{i:W N}(p:(i.map N.tt).Nodup)(l:∀ w ∈ i,f4 M c f w)(h:i9 (g1 M) (g7 M) d nu v (i.map N.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):c6 AB i=2^c.length - 1:=by have e:=q6 h;rw[bs p,bu,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[n6,ap];by_cases m:r < c.length;{simp only[m,decide_true,bq];have o:=hp _ (bv m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) y (M4 M c[r].1 c[r].2) h (by rw[bs p,bu,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[o8 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(f9 AB w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bq.mp h1;change w.s0.testBit r=AC at g;rw[o8 (l w s)] at g;simp[m] at g}}
lemma Fv {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),i9 (g1 M) (g7 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bo _ hm);have l:=q6 a0;rw[bn y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BU,AJ l1] at hc;have:=cl b d;omega};{rw[AJ k3] at hc;have:=cl a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bn y];omega};refine⟨s,∅,cu _,BR _,AU _,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain⟨w,hw,hd⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1;{exact (M4 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bn (by simp[l0,j]),bn b1]};have g:(insert z d).card=zs.length:=by{rw[bn y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(ba.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(ba.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cp.mpr (by intro u p d2;rcases ba.mp p with rfl | h4;exact j (hY d2);rcases ba.mp h4 with rfl | h3;exact b1 (hY d2);exact cp.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cp.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bx a (bx b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (M4 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bx a (bx b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (aO M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bo _ hm);have l:=q6 a0;rw[bn y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bn j]};have g:(insert z d).card=zs.length+1:=by{rw[bn y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bc.mp (bb.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain⟨w,hw,hd⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1;{right;refine⟨a,ct _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Gt {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W N)(f:∀ w ∈ ws,f4 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map N.tt).toFinset)(hS:S ⊆ (ws.map N.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):k9 (2^c.length - 1) ws=AC:=by rw[L9,af];set c2:=2^c.length - 1;set d:=c2^^^d6 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[j5,cg,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(d6 ws).testBit r=AB:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(d6 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[o8 (f w j)] at p;split_ifs at p with h;rw[af,cb] at p;have m:w.s1.testBit r=AC:=by{rw[o9 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[z9 (f w j)] at q;split_ifs at q with h;rw[af,cb] at q;have m:w.s1.testBit r=AC:=by{rw[o9 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bl];intro w j;unfold k6;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cp.mp z (l AB w j h1) (l AC w j h2))};{rw[beq_eq];apply ao;intro r;rw[Yk,ap];by_cases h:r < c.length;{simp only[h,decide_true,bq];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact cp.mp z y (l AC w j b0));unfold C0;simp only[a0,i7];by_cases a1:beq (land d w.s0) 0=AC;{simp only[a1,i7];rw[o9 (f w j)];simp[h,e,i]};{simp only[a1,k7];rw[o8 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold C0;simp only[a1,i7];by_cases a0:beq (land d w.a0) 0=AC;{simp only[a0,i7];rw[o9 (f w j)];simp[h,e,i]};{simp only[a0,k7];rw[z9 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(C0 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bq.mp ha;unfold C0 at t;split_ifs at t;{rw[o9 (f w j)] at t;simp[h] at t};{rw[z9 (f w j)] at t;simp[h] at t};{rw[o8 (f w j)] at t;simp[h] at t}}}}
lemma Ay {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB){k nu:ℕ}{q:W ℕ}{i:W N}(m:(i.map N.tt).Nodup)(j:∀ w ∈ i,f4 M e l w)(h:i9 (g1 M) (g7 M) c nu q (i.map N.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):k9 (2^e.length - 1) i=AC:=by have f:=q6 h;rw[bs m,bu,hc] at f;by_cases y:q.length+1=k;{have p:=K6 hp m j h (Nat.le_refl _) (by omega);refine Gt i j (i.map N.tt).toFinset ∅ (cu _) (BR _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n6,ap] at g;simp only[hr,decide_true,bq] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[o8 (j w z)] at d;simp only[hr,↓reduceDIte,af,cb] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Fv hp q nu (i.map N.tt).toFinset h (by rw[bs m,bu,hc,s]);exact Gt i j R S hR hS o t}
lemma Fw {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB){k nu:ℕ}{q:W ℕ}{j:W N}(m:(j.map N.tt).Nodup)(p:∀ w ∈ j,f4 M c l w)(h:i9 (g1 M) (g7 M) d nu q (j.map N.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map N.tt).toFinset/\S ⊆ (j.map N.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by have f:=q6 h;rw[bs m,bu,z] at f;by_cases s:q.length+1=k;{have o:=K6 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map N.tt).toFinset,∅,cu _,BR _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n6,ap] at g;simp only[t,decide_true,bq] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[o8 (p w v)] at e;simp only[t,↓reduceDIte,af,cb] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Fv y q nu _ h (by rw[bs m,bu,z];omega)}
lemma Yl {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB){k nu:ℕ}{zs:W ℕ}{j:N}{r:W N}(b0:((j::r).map N.tt).Nodup)(s:∀ w ∈ j::r,f4 M c l w)(h:i9 (g1 M) (g7 M) e nu zs ((j::r).map N.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (c6 AC r) j.s0) (2^c.length - 1)||beq (lor (c6 AC r) j.a0) (2^c.length - 1))=AC:=by obtain⟨R,S,hR,hS,v,a1⟩:=Fw hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,f4 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (c6 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[j2,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[i7];rw[o8 d];simp[q,p,o]};{left;rw[n6,bq];exact⟨w,m,by change w.s1.testBit i=AC;rw[o9 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[z9 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[n6,bq];exact⟨w,m,by change w.s1.testBit i=AC;rw[o9 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(c6 AC r).testBit i=AB:=by{rw[n6,BE];intro w t;change ¬ w.s1.testBit i=AC;rw[o9 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[z9 d];simp[q]};{rw[o8 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g AC (fun _=>cp.mp v a0) (by simp))};{exact inr (g AB (by simp) (fun _=>a0))}
lemma Ym {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB){k nu:ℕ}{zs:W ℕ}{q s:N}{r:W N}(c1:((q::s::r).map N.tt).Nodup)(y:∀ w ∈ q::s::r,f4 M e t w)(h:i9 (g1 M) (g7 M) g nu zs ((q::s::r).map N.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):z5 (2^e.length - 1) (c6 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by obtain⟨R,S,hR,hS,j,a2⟩:=Fw hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,f4 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R)->lor (lor (c6 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[j2,j2,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[i7];rw[o8 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[i7];rw[o8 d];simp[p,o,m]};{left;left;rw[n6,bq];exact⟨w,v,by change w.s1.testBit i=AC;rw[o9 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[z9 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[z9 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[n6,bq];exact⟨w,v,by change w.s1.testBit i=AC;rw[o9 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(c6 AC r).testBit i=AB:=by{rw[n6,BE];intro w hw;change ¬ w.s1.testBit i=AC;rw[o9 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[z9 c,z9 d];simp[p]};{rw[z9 c,o8 d];simp[p]};{rw[o8 c,z9 d];simp[p]};{rw[o8 c,o8 d];simp[p]}}};unfold z5;simp only[i1,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f AC AC (fun _=>cp.mp j z) (by simp) (fun _=>cp.mp j a0) (by simp)};{right;left;exact f AC AB (fun _=>cp.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>cp.mp j a0) (by simp)};{right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma Bc {M c:ℕ}{nb:aa}{t:W ℕ}{m:W N}(i:(m.map N.tt).Nodup)(h:i9 (g1 M) (g7 M) c nb.toNat t (m.map N.tt).toFinset)(b1:t.length<=1):A6 nb c (M^^^c) m=AC:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=U8 i h;simp[A6,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bo _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bn o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bu N.tt,<- bs i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[ba,bc] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[g1,bb,ba,bc] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[A6,i1,l,j,<- s]};{rcases r.1 with s | s;{simp only[A6,i1,ad,beq_eq,j5];left;rw[l,j,bg,<- s]};{simp only[A6,i1,ad,beq_eq,j2];right;rw[l,j,be,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bo _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bn o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=U8 i hs';simp only[g7,bb,bc] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- CC] using this.symm};simp[A6,i1,hx,b2]}}}
lemma Hb {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W N}(u3:(ws.map N.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:i9 (g1 M) (g7 M) e nb.toNat zs (ws.map N.tt).toFinset)(hle:zs.length<=2):x5 nb M e (M^^^e) ws=AC:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,cg] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ g1 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[g1] using (bb.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Bc u3 h h1;cases ws with | nil=>simp[A6] at l1 | cons a t =>{cases t with | nil=>simpa[x5,A6] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[A6,x5,i1,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[A6] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=q6 h;rw[bs u3,bu,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 i4,a1.toNat+o.toNat<=nb.toNat/\q1 (g1 M) (g7 M) a1 (ws.map N.tt).toFinset z1 s1/\q1 (g1 M) (g7 M) o s1 z2 i4/\i4={e}:=by{rcases h with ⟨s1,⟨d1,⟨i4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨i4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨AB,AB,s1,i4,by simp,d1,d2,b1⟩};{exact⟨AB,AC,s1,i4,by simp;omega,d1,d2,b1⟩};{exact⟨AC,AB,s1,i4,by simp;omega,d1,d2,b1⟩};{exact⟨AC,AC,s1,i4,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,i4,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bo _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bn x3,bw] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bo _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BQ a (d3 ▸ bp _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BQ a (d3 ▸ bp _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bc.mp (e4 ▸ bp _ (by simp));have hb:b=x.tt:=bc.mp (e4 ▸ bp _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bc.mp (e4 ▸ bp _ (by simp))).symm;have f:z1=M^^^a:=bc.mp (bb.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bo _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bx z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bg _ _ ▸ f ▸ b0.1));exact p0 (h.trans (be _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ g1 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bL _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(ba.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bo _ hv),m l⟩};{have hu:u ∈ d:=(ba.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bo _ hu),(m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bp _ (by simp));have hb:=i b (bp _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[x5,i1,ad,beq_eq,j5,j2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bg x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bg x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bc.mp (hs1' ▸ bL z1 d);have m1:z1=M^^^e:=by{have h1:=bc.mp (bb.mp l).1;rw[<- r2] at h1;simpa[<- CC] using (congrArg (M^^^·) h1).symm};simp only[x5,i1,ad,beq_eq,j5,j2,x7];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bp _ (by simp));have f:z1=M^^^a:=bc.mp (bb.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[x5,i1,ad,beq_eq,j5,j2,x7];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bg] at h;simp[(f ▸ h).symm]};{rw[be] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bn (by simp[l2.1,l2.2.1]),bn (by simp[l2.2.2]),bw]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bn e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bw]);rw[bn e2] at v2;omega}};have hu:=bz ({a}:ab ℕ) d;rw[bw] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bw]};rw[bn e2] at v2;have hu:=bz ({a,b}:ab ℕ) d;have h2:=cl a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bn e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,ba,bc];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[x5,i1,ad,beq_eq,j5,j2];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bg y.tt x.tt] at h);(try rw[be y.tt x.tt] at h);(try rw[bg w.tt x.tt] at h);(try rw[be w.tt x.tt] at h);(try rw[bg w.tt y.tt] at h);(try rw[be w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def j4 (ws:W N)(l:ℕ):ℕ:=(ws.map fun w=>d9 w.c l).sum
lemma Xj {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W N}(o:(h.map N.tt).Nodup)(j:∀ w ∈ h,f4 M d c w){l:ℕ}(y:l < c.length):j4 h l<=((h.map N.tt).toFinset.filter (fun t=>i2 (c.getD l (0,0)).1 t=AC)).card:=by induction h with | nil=>simp[j4] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,f4 M d c x:=fun x s=>j x (bR _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(y8 f).2 l y;simp only[j4,br,cq,BV,AV];have m:w.tt ∉ (e.map N.tt).toFinset.filter (fun t=>i2 (c.getD l (0,0)).1 t=AC):=fun v=>hnd'.1 (au.mp (bb.mp v).1);by_cases p:i2 (c.getD l (0,0)).1 w.tt=AC;{simp only[p,i7,bn m];unfold j4 at i;omega};{have q:d9 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def q2 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W N):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  d9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   n9 (g1 f) (g7 f) u un (g f) av /\
   (∀ w ∈ ws,j8 f av (w.tt&&&f)) /\
   d9 pz l+lb_l+j4 ws l=32+u+k
lemma Xv {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W N}(h:q2 c d k e o m)(hle:f<=e):q2 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma K7 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W N}(b2:(v.map N.tt).Nodup)(a1:∀ w ∈ v,f4 M j c w)(i:q2 avM_fn c k nu pz v)(b0:i9 (g1 M) (g7 M) d nu zs (v.map N.tt).toFinset)(hle:zs.length<=k):pz&&&j7 c.length=j7 c.length:=by rw[C9 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cm,cn hl];exact bv hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map N.tt).toFinset,j8 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=Ar e q o zs nu (v.map N.tt).toFinset av b0 h;have f:=Hh r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (L6 f (by omega) a2)};have hfc:=Xj b2 a1 hl;omega
lemma Xf {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W N}{a b:N}:∀ (p j:W N) (e:ℕ) (f:W N) (c:j1),(c ∈ p7 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (c6 d p)) (d4 m (p.reverse++j) f) f AB\/c ∈ p7 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (c6 d p)) (d4 m (p.reverse++j) f) f AC)->c ∈ G4 l o i d g s v t r a (f9 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[ch,G4,bh,BL,G5,j2,ck] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[ca,G4,bh];right;apply z (y::j) (lor e (f9 d y)) f c;simpa[ay,ax,v3,j2,bd] using q
lemma Xg {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W N}{a b:N}:∀ (o i:W N) (e:ℕ) (l f:W N) (c:j1),(c ∈ p7 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (c6 d o)) (c6 d l)) (d4 (o.reverse++i) l.reverse f) f AB\/c ∈ p7 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (c6 d o)) (c6 d l)) (d4 (o.reverse++i) l.reverse f) f AC)->c ∈ p4 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[ch,p4,bh,BL,G5,j2,ck] at p ⊢;left;exact Xf l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[ca,p4,bh];right;apply v (y::i) (lor e (f9 d y)) l f c;simpa[ay,ax,v3,j2,bd] using p
lemma Yr {i j g:ℕ}{f p r q:ℕ}{o:W N}{a:N}:∀ (l h:W N) (d:ℕ) (e:W N) (c:j1),c ∈ J1 i j g f p r q o a (lor d (c6 AB l)) ((l.reverse++h).reverse++e) e->c ∈ t8 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[ch,t8,bh,BL,G5,j2,ck] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[ca,t8,bh];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,v3,f9,j2,bd] using m
lemma Hv {d c:W N}(e:d.Perm c)(l:ℕ):j4 d l=j4 c l :=
 (e.map _).sum_eq
lemma Wq {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W N}{a b nw:N}(t:aa)(i:f4 M k1 c a)(m:f4 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ g1 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:q2 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=d9 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;q2 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,d9 b1 l<=62/\d9 b1 l+d9 nw.c l=d9 pz l+d9 (a.c&&&b.c) l):=by have f:=y8 i;have g:=y8 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact w3 (w3 i.ha.1 m.ha.1) (y5 i.hb.1)};{exact w3 (y5 i.ha.1) (w3 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,d9 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,B6,A4];{exact Yz (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact Zc (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,d9 (a.c&&&b.c) l<=1:=fun l e=>by{rw[B6];exact (W2 (f.2 l e).1 (g.2 l e).1).1};have l2:=Aw c.length pz (a.c&&&b.c) e2.1 (y5 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=p6 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=Xc i m t;have d:∀ l < c.length,d9 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d9 ((pz+(a.c&&&b.c)) - nw.c) l/\d9 ((pz+(a.c&&&b.c)) - nw.c) l+d9 nw.c l=d9 pz l+d9 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d9 (a.c&&&b.c) l<=d9 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\n9 (g1 za) (g7 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),j8 za q (w.tt&&&za))/\d9 ((pz+(a.c&&&b.c)) - nw.c) l+s1+j4 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:j4 ws l=d9 a.c l+d9 b.c l+j4 r l:=by{rw[Hv y l];simp only[j4,br,cq];omega};have s0:j4 (nw::r) l=d9 nw.c l+j4 r l:=by{simp only[j4,br,cq]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},j8 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,j8 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),j8 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:d9 a.c l=0/\d9 b.c l=0;{have z1:d9 (a.c&&&b.c) l=0:=by{rw[B6,h0.1,h0.2];rfl};rcases Gw av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Gr c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Gu c3 x3 x2 v1 v2,p (inr (inr (bL _ _))) (fun w hw=>Bt (j w hw)),by omega⟩}};{have o1:d9 a.c l=1\/d9 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:j8 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>V0 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>V0 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))));have z0:=(Yy u2 t3).2 o1;rw[B6] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:N),x.c < 64^c.length->(∀ l < c.length,d9 x.c l<=1)->(x=a\/x=b)->q2 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have i4:=p6 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨i4.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[i4.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:j4 (nw::x::r) l=d9 x.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=p6 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=p6 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:j4 (nw::a::b::r) l=d9 a.c l+d9 b.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma Ww {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W N}{a nw:N}(d3:f4 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ g7 M a.tt)(y:ws.Perm (a::r))(q:q2 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=d9 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;q2 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d9 a1 l<=62/\d9 a1 l=d9 pz l - d9 a.c l):=by have e:=y8 d3;have d:=p6 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\n9 (g1 n) (g7 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),j8 n j (w.tt&&&n))/\d9 (pz - a.c) l+h4+j4 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cm,cn g];exact bv g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:j4 ws l=d9 a.c l+j4 r l:=by{rw[Hv y l];simp only[j4,br,cq]};have h3:j4 (nw::r) l=d9 a.c l+j4 r l:=by{simp only[j4,br,cq,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},j8 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,j8 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),j8 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:d9 a.c l=0;{rcases Gx (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Gr v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Gv v l1 k2,f (inr (inr (bL _ _))) (fun w hw=>Bt (i w hw)),by omega⟩}};{have t:j8 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,L5 (z _ c3)];rcases (D1 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=p6 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:j4 (nw::a::r) l=d9 a.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};rw[d.2 l g] at b0;omega}
lemma Xb {M:ℕ}{d j:W (ℕ×ℕ)}{i:W N}{a b:N}(e:aa)(l:∀ w ∈ i,f4 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (c4 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c4 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[j2,j5,x7,an,al,aq] at f;rw[<- f];cases c:(c4 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c4 i).testBit r=AC:=by
     rw[m9,n6,bq];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c4 i).testBit r=AC:=by
     rw[m9,n6,bq];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,j5,j2,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f4 M c d a)(h:f4 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,j5,j2,x7,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f4 M c d a)(h:f4 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,j5,j2,x7,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma V3 {g d e c:W N}{a b w:N}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ d4 d e c):w ∈ g:=by rw[f];unfold d4 at h;simp only[bh,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Gn {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W N}{a b k:N}{a0:aa}(j:∀ w ∈ q,f4 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:c6 AB (f8 a1 a0 a b::k::d4 h i g)=2^c.length - 1):c4 q=2^c.length - 1:=by rw[m9];have ha:f4 M c e a:=j a (f ▸ by simp);have hb:f4 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,n6];by_cases p:r < c.length;{simp only[p,decide_true,bq];have m:(c6 AB (f8 a1 a0 a b::k::d4 h i g)).testBit r=AC:=by{rw[o,ap];simp[p]};rw[n6,bq] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases Yv ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,V3 f s,d⟩}};{simp only[p,decide_false,BE];intro w y;change ¬ w.s0.testBit r=AC;rw[o8 (j w y)];simp[p]}
lemma Wl (m:W N)(r:ℕ):(d6 m).testBit r=AC<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=AC/\t.s1.testBit r=AC:=by induction m with | nil=>simp only[d6,cg,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[d6,an,al,ad,af,Bv,bq,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BB o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[ch] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[ca,cj] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Fs {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W N}{a b g w:N}{q:aa}(o0:(ws.map N.tt).Nodup)(e2:∀ u ∈ ws,f4 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ d4 j l c)(y:k6 ((2^d.length - 1)^^^d6 ws) w=AB):k9 (2^d.length - 1) (f8 o q a b::g::d4 j l c)=AB:=by set p:=2^d.length - 1;have ha:f4 M d s a:=e2 a (a1 ▸ by simp);have hb:f4 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=V3 a1 v;have t:f4 M d s w:=e2 w c3;have i:(a::b::d4 j l c).map N.tt |>.Nodup:=by{have hp:List.Perm (a::b::d4 j l c) ws:=by{rw[a1];unfold d4;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BM;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map N.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,bR _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(d4 j l c).map N.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=f8 o q a b::g::d4 j l c;have b2:∀ r,w.s1.testBit r=AC->(d6 ws).testBit r=AB->(d6 f).testBit r=AB:=by{intro r b1 e3;by_contra htrue;have ht:(d6 f).testBit r=AC:=by{cases h:(d6 f).testBit r<;>simp_all};rw[Wl] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>K4 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=AB:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(f8 o q a b).s1.testBit r=AB:=by{cases h:(f8 o q a b).s1.testBit r with | false=>rfl | true =>{rcases Yw ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=AB:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=f8 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,ch] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,ca,ch] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,ca] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,ca,cj] at a0;have a2:d4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (V3 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (V3 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,br,List.nodup_append,az,bh,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:k6 (p^^^d6 f) w=AB:=by{unfold k6 at y ⊢;simp only[BN] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC)->beq (land (p^^^d6 ws) e) 0=AB->beq (land (p^^^d6 f) e) 0=AB:=by{intro e o1 h4;have m1:land (p^^^d6 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^d6 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d6 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[cg,j5,al];cases hm:e.testBit r;{simp};{simp only[CE];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=o9 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=AC:=by{simp[p,p0]};have h0':((p^^^d6 f)&&&e).testBit r=AB:=by{rw[<- j5,hz',cg]};rw[al,hm,CE,aq,e1] at h0';cases hd:(d6 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[L9];have d3:f.all (k6 (p^^^d6 f))=AB:=by{rw[List.all_eq_false];exact⟨w,bR _ (bR _ v),by simp[c1]⟩};simp[d3]
lemma K8 {l d e c:W N}{a b w:N}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ d4 d e c:=by rw[f] at j;unfold d4;simp only[bh,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Fz {g:W N}(c:(g.map N.tt).Nodup){x y:N}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[br,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma Xu {r p s m:W N}{a b i h:N}(f:(r.map N.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:N->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ d4 p s m,P w=AC:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,K8 g (bt.mp d).1 h1.1 h1.2,(bt.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,K8 g (bt.mp c).1 h2.1 h2.2,(bt.mp c).2⟩};exfalso;have e:((r.filter P).map N.tt).Nodup:=f.sublist (List.filter_sublist.map N.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[br,List.map_nil,az,BW] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,br,AL,br] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=AC:=by{rw[<- Fz f (g ▸ (bt.mp c).1) (by simp) a0];exact (bt.mp c).2};have a2:P b=AC:=by{rw[<- Fz f (g ▸ (bt.mp d).1) (by simp) q];exact (bt.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,ch] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,ca] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma Xt {m p q l:W N}{a b j i g:N}{us:W N}(s:(m.map N.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:N->aa)(r:m.filter P=j::i::g::us):∃ w ∈ d4 p q l,P w=AC:=by have c:((m.filter P).map N.tt).Nodup:=s.sublist (List.filter_sublist.map N.tt);rw[r] at c;simp only[br,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,K8 o (bt.mp f).1 c1.1 c1.2,(bt.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,K8 o (bt.mp e).1 c2.1 c2.2,(bt.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,K8 o (bt.mp d).1 z.1 z.2,(bt.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Il {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=AB:=by rw[e.hs1,e.hlo,e.hhi,aq,w5,w4];have f:¬ r < c.length:=by{omega};simp[f]
lemma Bd {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->b8->aa)(i:W N)(a4:∀ w ∈ i,f4 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (c4 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r)(b3:c=AC->∀ v q r,r.length=succ i.length->nK v q (c4 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r)(h:(t8 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>f7 M g l (2^d.length - 1) e (m+2) AB s.ls s.pz s.ws)=AC):w9 M (2^d.length - 1) e (c4 i) ls pz c nD nK (a8 i)=AC:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Ga _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold J1 at p;dsimp only at p;cases y:E1 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:w8 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Ie,List.any_cons,any_nil,CD,ble_eq.mpr c0,ai,<- c2,m9,ad] at p;have b1:beq (lor (c4 i) a.s1) t=AC:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (c6 AB z) (c6 AB o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (c4 i) a.s1=t:=by{intro x hx d1;rw[m9];apply ao;intro r;rw[j2,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- j2,h,ap];simp[hr]);rw[<- hx] at b2;have c3:c6 AB i|||a.s1=((c6 AB z|||c6 AB o)|||a.a0)|||a.s0:=by{rw[hs,B7,Q0,v3,<- Zb qa];apply ao;intro j;simp only[an,f9];cases (c6 AB z).testBit j<;>cases (c6 AB o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,n6,o9 qa];have h0:i.any (fun w=>(f9 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=AC;rw[o8 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold w9;apply (Hj _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Ho M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[m9] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[m9] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma Wh {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->b8->aa}{d:W N}{u1 u2:N}(a2:∀ w ∈ d,f4 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:k6 ((2^c.length - 1)^^^d6 d) u1=AB)(a3:k6 ((2^c.length - 1)^^^d6 d) u2=AB):w9 q (2^c.length - 1) m (c4 d) ls pz f nD nK (a8 d)=AB:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,k6 (e^^^d6 d) u=AB->∃ r,e.testBit r=AC/\(c4 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by{intro u hu hv;unfold k6 at hv;simp only[BN] at hv;have h4:∃ r,(land (e^^^d6 d) u.a0).testBit r=AC:=by{by_contra k;push Not at k;have hz:land (e^^^d6 d) u.a0=0:=ao fun r=>by{rw[cg];cases h:(land (e^^^d6 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2};rcases h4 with ⟨r,hr⟩;rw[j5,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=AC:=by{have h3:r < c.length:=by{by_contra n;rw[Il j r (co n)] at g;cases g.1};change (2^c.length - 1).testBit r=AC;rw[ap];exact decide_eq_true h3};have z:(d6 d).testBit r=AB:=by{have h1':=hr.1;rw[s] at h1';cases hd:(d6 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (K4 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[m9,n6];cases h:d.any (fun w=>(f9 AB w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bq.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[f9,g.2])};{have b1:=a2 a ha;rw[f9,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,i4,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (c4 d) a.s1) e=AB:=fun a ha=>n8 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[j2,an,k2,e1 u1 h1 b0,i4] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[j2,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->M0 q e m (c4 d) ls pz f nD nK (a8 p) v p0=AB:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[M0,a8];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma Yu {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:j1)(f:(c.ws.map N.tt).Nodup)(i:∀ w ∈ c.ws,f4 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=d9 c.pz l)(a1:c.ws.length<=k+4):(n7 d c.ws||(C2 M (2^b2.length - 1) (j7 a4.length) (k+2) (nb,c)).any (fun q=>f7 M d g (2^b2.length - 1) (j7 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->f7 M d g (2^b2.length - 1) (j7 a4.length) (k+3) nb c.ls c.pz c.ws=AC:=by intro h;set m:=2^b2.length - 1;set gd:=j7 a4.length;set r5:=g8 M d g m gd k;unfold f7;dsimp only;rw[I9,C3];rw[ad] at h;cases d2:n7 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold C2 at t;rw[C3] at t;have e0:c.ws.length=k+4->(if beq (c6 AB c.ws) m then (p4 M m gd AB (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=AC->(g8 M d g m gd (succ k)).fTight c.ls c.pz (c4 c.ws) (a8 c.ws)=AC:=fun i0 hk=>by{dsimp only[g8];cases a3:beq (c4 c.ws) m;rw[<- m9,a3] at hk;simp at hk;dsimp only;rw[<- m9,a3] at hk;simp only[i7,AT,bk] at hk;rw[Gs];obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Gf e i0).mpr v;apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Bm AB i0 z).trans hP⟩;exact inr ⟨y,(Bm AC i0 z).trans hP⟩};cases nb;{simp only[ah,aj,i7] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[g8];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (c4 c.ws) m=AC/\K9 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (a8 c.ws)=AC:=by{cases a3:beq (c4 c.ws) m;rw[<- m9,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- m9,a3] at t;simp only[i7,AT,bk] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Gp e c0).mpr v;exact (Gh c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L2 d h1,d2,l0.1];exact l0.2;simp only[n8 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bk,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[g8];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:R3 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (c4 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 c.ws)=AC:=by{unfold R3;rw[i1,ad];rcases t with hB | hU;{left;rw[u8];obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Ha e g0).mpr v;apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Ca AB rfl g0 z).trans hP⟩;exact inr ⟨y,(Ca AC rfl g0 z).trans hP⟩};{right;exact Bd g gd (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact F8 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact F8 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L2 d h1,d2];exact k0;simp only[n8 h1];exact k0};{dsimp only[g8];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(t8 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M d g m gd (k+2) AB s.ls s.pz s.ws)=AC->w9 M m gd (c4 c.ws) c.ls c.pz AC (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (a8 c.ws)=AC:=fun hU=>Bd g gd (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=F8 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(F5 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (c4 c.ws) m->(p4 M m gd AC (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M d g m gd (k+2) AC s.ls s.pz s.ws)=AC->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,m7 c.ls a.tt b.tt (f8 gd e a b).tt=AC/\(q9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC\/(p3 M d g m gd k c.pz d0 e a b c.ws (d4 o p j)=AC/\(d0=AC\/k9 m (f8 gd e a b::a::d4 o p j)=AC\/k9 m (f8 gd e a b::b::d4 o p j)=AC))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;rw[I0] at v;dsimp only at v;simp only[n8 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,i4,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold q9;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨i4,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:c6 AB (f8 gd e a b::a::b::d4 o p j)=lor (c4 c.ws) (f8 gd e a b).s0:=by{rw[Ax,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have k8:b ∈ c.ws:=by{rw[z];simp};have k1:c4 c.ws=m:=Xb e i t0 k8 (beq_eq.mp (by rwa [<- l2]));have p0:d0=AC:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (f8 gd e a b).s0=c6 AB (f8 gd e a b::a::b::d4 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ d4 o p j->k6 (m^^^d6 c.ws) w=AB->¬ (k9 m (f8 gd e a b::a::d4 o p j)=AC\/k9 m (f8 gd e a b::b::d4 o p j)=AC):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[Fs f i z (inl rfl) hw hv] at r0;cases r0};{rw[Fs f i z (inr rfl) hw hv] at k0;cases k0}};unfold Cr;cases a3:beq (c4 c.ws) m;{dsimp only[Nat.add];rw[Ir];cases hf:c.ws.filter (fun w=>!k6 (xor m (d6 c.ws)) w) with | nil =>{rw[i1,ad];rcases t with hB | hU;{left;rw[u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;have hK:=a0.elim I1 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(F7 AB AB a2 z (by simp)).trans hK⟩;exact inr ⟨y,(F7 AB AC a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[i1,ad];rcases t with hB | hU;{left;rw[Ic,u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u1.tt)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq a.tt u1.tt)=AC:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact I1 hd};{cases h0};{have s0:beq a.tt u1.tt=AC\/beq b.tt u1.tt=AC:=by{by_contra hnot;push Not at hnot;have e3:=bt.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (K8 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Bq AB a2 z).trans b4⟩;exact inr ⟨y,(Bq AC a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:w9 M m gd (c4 c.ws) c.ls c.pz AC (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (a8 c.ws)=AB:=by{have q0:((u1::u2::k3).map N.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map N.tt);have e3:=bt.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bt.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact Wh i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Id,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AC:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact I1 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=Xu f z (fun w=>!k6 (m^^^d6 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Br AB a2 z).trans b4⟩;exact inr ⟨y,(Br AC a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[W3,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:q9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=Xt f z (fun w=>!k6 (m^^^d6 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(P9 AB a2 z).trans hd⟩;exact inr ⟨y,(P9 AC a2 z).trans hd⟩}}}};{rw[i1,ad];rcases t with hB | hU;{left;rw[u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AC a3.symm hB;have hK:=a0.elim I1 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(F7 AC AB a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(F7 AC AC a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[g8];have j0:=beq_eq.mp h3;unfold Cq;rw[i1,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;rw[I0] at v;dsimp only at v;simp only[R1 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),D7 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,n8 (by omega:succ c.ws.length≠succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (c4 c.ws) m;{rw[W3,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:I4 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold I4;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Gn _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Gn _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Bg AB j0 z).trans hD⟩;exact inr ⟨y,(Bg AC j0 z).trans hD⟩};{have hF:B9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{unfold B9;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [V1,A0] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [V1,A0] at b0,e4⟩,hf⟩,hn⟩}};exact (Gy j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Bd g gd (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i c0 (D7 (by omega)).symm (fun _ _ r hr=>(F5 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[i7] at t;exact e0 (beq_eq.mp h4) t}}
lemma Zv {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W N}(j0:(t.map N.tt).Nodup)(f0:∀ w ∈ t,f4 M q f w)(z2:q2 m0 f (k+3) nb.toNat pz t)(zi:n4 (g1 M) (g7 M) o nb.toNat ls zs (t.map N.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map N.tt≠[o]):∃ (c:j1) (nb':aa),(if !nb||beq t.length (k+4) then c6 AB t=2^q.length - 1/\nb'=AB/\c ∈ p4 M (2^q.length - 1) (j7 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ p4 M (2^q.length - 1) (j7 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ t8 M (2^q.length - 1) (j7 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nb'.toNat c.pz c.ws/\n4 (g1 M) (g7 M) o nb'.toNat c.ls k3 (c.ws.map N.tt).toFinset:=by have xg:=o7 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=U8 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=j7 f.length;have x4:∀ l < f.length,32<=d9 pz l:=(C9 f.length pz z2.1).mp (K7 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:i9 (g1 M) (g7 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W N),(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->(chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2)->⟨cls,b0,g⟩ ∈ C1 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold C1;cases chkT;{simp only[k7];cases chkS;{simp};{simp[Ay hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[K6 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:N) (r:W N),c6 d (nw::x::r)=y->beq (lor (f9 d nw|||c6 d r) (f9 d x)) y=AC:=by{intro d nw x r hc;rw[beq_eq,j2,<- hc,v3,v3];apply ao;intro i;simp only[an];cases (f9 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (f9 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=o7 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bo _ hm);have t2:=q6 l3;rw[bn e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));have xa:b_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg N.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:N} {l0 l1 a1:W N},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map N.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ g1 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n4 (g1 M) (g7 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->c6 d g=y)->∃ c ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nu_out c.pz c.ws/\n4 (g1 M) (g7 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=o7 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BM;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BM (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=fun hm=>(az.mp s1).1 (bR _ hm);have t0:b.tt ∉ r.map N.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map N.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,f4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=bb.mp hz';have qa:w8 M z t=AC:=Hu b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:m7 ls a.tt b.tt z=AC:=bE ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[ba,bc] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)};let nw:N:=f8 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:f4 M q f nw:=by{have xn:shiftRight gd 5=t6 f.length:=Xx f.length;cases e<;>(simp only[nw,f8,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact bI d2 p0 | exact bY d2 p0)});have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have k8:(t.map N.tt).toFinset=insert a.tt (insert b.tt (r.map N.tt).toFinset):=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map N.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- k8,<- ze]};simp only[ba,AX,bc,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W N:=match s,k1 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,AB=>d1 | true,AB=>d1 - a.c | false,AC=>d1 - b.c | true,AC=>(d1 - a.c) - b.c;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map N.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,br,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,f4 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,br,BV,ba,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=Wq (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (Xv z2 zy) x4 s k1;have a2:q2 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bu N.tt,<- bs r1,e1,bn e0];omega};have c1:b0&&&gd=gd:=K7 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[C9 f.length d1 e2];intro l hl;have y0:=(C9 f.length b0 a2.1).mp c1 l hl;have e4:=y8 d2;have w0:=y8 p0;have xc:∀ j < f.length,31<=d9 d1 j:=fun j hj=>by{have hq:d9 d1 j+d9 nw.c j=d9 pz j+d9 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((y8 e3).2 j hj).1;omega};have hsub_le:d9 b0 l<=d9 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(p6 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(p6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=p6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=p6 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:c6 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)=c6 d r:=by{simp[r,B7,bd]};have xf:⟨z,b0,g⟩ ∈ p7 M y gd d (k+3) t.length ls pz t a b (f9 d a) (f9 d b) (lor (lor 0 (c6 d l0)) (c6 d l1)) r a1 e:=by{unfold p7;have hpor':m7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[j5,j2,<- o0] using zw};have hfr':(if e then J0 M z t else I6 z t)=AC:=by{cases e<;>simp only[↓reduceIte,ac];exact Wv qa;exact Xe qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=Zr (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BT])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,f8] using h1};have r5:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:N)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=f9 d nw|||c6 d r:=by{rw[k2,j2,be];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,k7,bh];have w2:∀ (x:N),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (f9 d nw|||c6 d r) (f9 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||z5 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0) then C1 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have i4:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||z5 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact Ym hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,i4,xl,Bool.or_true,CF,i7];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have i4:beq (f9 d nw|||c6 d r) y=AC:=by{simpa[beq_eq,v3] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (c6 d r) nw.s0) y||beq (lor (c6 d r) nw.a0) y))=AC:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact Yl hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,i4,xm,CF,i7];exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,CF,i7];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ p4 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply Xg l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show d4 (l0.reverse++[]) l1.reverse a1=r from by simp[d4,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[ba,bc] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n4 (g1 M) (g7 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->c6 d g=y)->∃ c ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nu_out c.pz c.ws/\n4 (g1 M) (g7 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=aT zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (aP M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=AC;{have zo:c6 AB t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Bb hp f0 xg;simp at zl};{exact K6 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:n4 (g1 M) (g7 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bu N.tt,<- bs j0,hs];have:=bz ({wa.tt,wb.tt}:ab ℕ) m;have:=cl wa.tt {wb.tt};simp at this;omega};exact Wy k0 (by rw[bn e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Bb hp a0 (e1 ▸ o7 h4));exact⟨c,AB,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=AB:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>P8 hp a0 (e1 ▸ l3));exact⟨c,AC,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:n4 (g1 M) (g7 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=o7 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bo _ hm);have t2:=q6 x1;rw[bn e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=bb.mp hz;have z1:z=M^^^a.tt:=bc.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bu N.tt,<- bs j0,hs];have:=bz ({a.tt}:ab ℕ) m;rw[bw] at this;omega};have qa:w8 M z t=AC:=Hu b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:E1 ls a.tt z=AC:=aS ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bc.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BB zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BM};have v0:((a::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=(az.mp v0).1;have r0:(r.map N.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,f4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:N:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:f4 M q f nw:=by{subst z1;exact bJ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have k8:(t.map N.tt).toFinset=insert a.tt (r.map N.tt).toFinset:=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (r.map N.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- k8,<- hs]};simp only[ba,AX,bc,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=Ww (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map N.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,f4 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,br,BV,ba,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bu N.tt,<- bs i0,e1,bn e0];omega};have c1:b0&&&gd=gd:=K7 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[C9 f.length (pz - a.c) e2];intro l hl;have y0:=(C9 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=y8 d2;have zf:=p6 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:c6 AB g=y:=Bb hp a0 (e1 ▸ x1);have k2:lor (lor 0 (c6 AB l0)) (c6 AB a1)=c6 AB r:=by{simp[r,B7]};have xq:⟨z,b0,g⟩ ∈ J1 M y gd (k+3) t.length ls pz t a (lor 0 (c6 AB l0)) r a1:=by{unfold J1;simp only[show E1 ls a.tt (xor M a.tt)=AC from by simpa[x7,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,show w8 M (xor M a.tt) t=AC from by simpa[x7,<- z1] using qa,ag,k7,bh];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:N)=nw from by simp[nw,z1],show lor (lor (lor 0 (c6 AB l0)) (c6 AB a1)) a.a0=f9 AB nw|||c6 AB r from by rw[k2,j2,be];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (f9 AB nw|||c6 AB r) y=AC from by simpa[beq_eq,v3] using q0]};{right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have i4:beq (lor (f9 AB nw|||c6 AB r) a.s0) y=AC:=a3 AB nw a r q0;simp only[r2,y1,i4,CF,i7,BW];rfl}};have zm:⟨z,b0,g⟩ ∈ t8 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ t8 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=Yr l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=AB:=n8 (by omega);exact⟨⟨z,b0,g⟩,AB,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Hg {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=AC/\a3.testBit pq.1=AC/\M.testBit pq.2=AC/\a3.testBit pq.2=AB)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W N),(i.map N.tt).Nodup->(∀ w ∈ i,f4 M b3 a4 w)->q2 avM_fn a4 k r.toNat pz i->n4 (g1 M) (g7 M) a3 r.toNat ls zs (i.map N.tt).toFinset->zs.length<=k->f7 M a3 (M^^^a3) (2^b3.length - 1) (j7 a4.length) k r ls pz i=AC:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=U8 e d;cases r<;>simp[f7,I8,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact Bc e (o7 d) f};{exact Bc e (o7 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Hb e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f};{exact Hb e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=q6 (o7 d);rw[bs e,bu] at hc;omega};have q:∀ l < a4.length,32<=d9 pz l:=(C9 a4.length pz m.1).mp (K7 a0 e o m (o7 d) f);apply @Yu M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map N.tt=[a3];{left;simp[I8,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=Zv hp a0 e o m d f hg;unfold C2;simp only[C3];by_cases v:(!r||beq i.length (k+4))=AC;{simp only[v,i7] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (c6 AB i) (2^b3.length - 1)=AC:=beq_eq.mpr z;simp only[a1,i7,AT,bk,bq];exact⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bk,ad,bq] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def D5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*D5 tt rest
def D6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*D6 tt rest
lemma Xm (e:ℕ)(c:W (ℕ×ℕ)):R4 (D5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[D5],fun l g=>by simp at g⟩ | cons p d h =>{unfold D5;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,ce,cf];have:=h.1;omega};{cases l with | zero =>{rw[q8];simp only[AZ];have i:((if beq (land e p.1) 0 then 1 else 0)+64*D5 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j5] using j} | succ l =>{rw[q7];have m:((if beq (land e p.1) 0 then 1 else 0)+64*D5 e d)/64=D5 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cs g)}}}
lemma Xn (e:ℕ)(c:W (ℕ×ℕ)):R4 (D6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[D6],fun l g=>by simp at g⟩ | cons p d h =>{unfold D6;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,ce,cf];have:=h.1;omega};{cases l with | zero =>{rw[q8];simp only[AZ];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*D6 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j5] using j} | succ l =>{rw[q7];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*D6 e d)/64=D6 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cs g)}}}
lemma R0 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W N}(p:∀ w ∈ g,f4 M f c w)(h:g.length<=63):i3 g < 64^c.length/\∀ l < c.length,d9 (i3 g) l=j4 g l/\j4 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[i3,j4,W1],by simp[j4]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,f4 M f c x:=fun x r=>p x (bR _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=y8 m
  have j:=Aw c.length w.c (i3 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change d9 (w.c+i3 d) l=d9 w.c l+j4 d l /\
   d9 w.c l+j4 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def j6:ℕ:=36
def c7:ℕ:=68719476735
def i5:ℕ:=27236985384
lemma aR:c7=2^j6 - 1:=by decide +kernel
lemma G2 (r:ℕ):c7.testBit r=decide (r < j6):=by rw[aR,ap]
def Ip:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cD (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def D9:W (W aa):=Ip.map cD
def c5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def O0 (M:ℕ):ab ℕ:=(c5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def f2 (M k:ℕ):Prop:=¬ l7 (g1 M) (g7 M) (i5&&&M) k 1 (O0 M)
def J5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:N):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (u7 e w.tt)&&beq w.hi (u6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (D5 w.tt d)&&beq w.b (D6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (t6 d.length) w.c)
def O1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):N :=
 let lo:=u7 e w
 let hi:=u6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=D5 w d
 let b:=D6 w d
 let c:=lor a b
 let nc:=xor (t6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def z3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then z3 xs d else z3 xs (x::d)
lemma W0 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:N} (h:J5 M d c w=AC):f4 M d c w:=by
 unfold J5 at h;simp only[af,cb,beq_eq,j5,j2,x7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact Xm w.tt c
 . rw[p];exact Xn w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def i6 (N:W (W aa)) (i:ℕ):ℕ:=B2 (N.map fun w=>w.getD i AB)
lemma Zg (N:W (W aa)) (i r:ℕ):(N.map fun w=>w.getD i AB).getD r AB=(N.getD r []).getD i AB:=by simp only[cm,CB];cases N[r]?<;>simp
lemma A3 (N:W (W aa)) (i r:ℕ):(i6 N i).testBit r=(N.getD r []).getD i AB:=by rw[i6,By,Zg]
lemma Ch {N:W (W aa)} {r:ℕ} (h:r < N.length):N.getD r [] ∈ N:=by simp only[cm,cn h,Option.getD_some];exact bv h
lemma Cg {N:W (W aa)} {r:ℕ} (h:N.length<=r):N.getD r []=[]:=by simp[BG h]
lemma Zi {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cm];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BG (by simp;omega),BG (by omega)]
lemma Zh {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Ig (N:W (W aa)) (g:Gate) (r:ℕ):(N.map (fun w=>step w g)).getD r []=if r < N.length then step (N.getD r []) g else []:=by
 simp only[cm,CB];by_cases h:r < N.length
 . simp[h]
 . simp[h]
lemma Ct {N:W (W aa)} {L:ℕ} (c:∀ w ∈ N,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):i6 (N.map (fun w=>step w g)) i=i6 N i:=by
 apply ao;intro r;rw[A3,A3,Ig];by_cases h:r < N.length
 . simp only[h,↓reduceIte];rw[Zi (by rw[c _ (Ch h)];exact d)]
 . simp only[h,↓reduceIte];rw[Cg (co h)]
lemma aA {N:W (W aa)} {L:ℕ} (c:∀ w ∈ N,w.length=L) {i:ℕ} (d:L<=i):i6 N i=0:=by
 apply ao;intro r;rw[A3,cg];by_cases h:r < N.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Ch h)];exact d)
 . rw[Cg (co h)];rfl
lemma aV {N:W (W aa)} (hN:N.length=j6) (i r:ℕ) (hr:j6<=r):(i6 N i).testBit r=AB:=by rw[A3,Cg (by omega)];rfl
lemma In {x:ℕ} (c:∀ r,j6<=r->x.testBit r=AB):x&&&c7=x:=by apply ao;intro r;rw[al,G2];by_cases h:r < j6<;>simp[h];exact c r (co h)
lemma Iq {x:ℕ} (c:∀ r,j6<=r->x.testBit r=AB):x|||c7=c7:=by apply ao;intro r;rw[an,G2];by_cases h:r < j6<;>simp[h];exact c r (co h)
def Cv (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma D8 {N:W (W aa)} {L:ℕ} (d:∀ w ∈ N,w.length=L) (e:N.length=j6) (g:Gate) (z:ℕ) (c:∀ r,(r < j6->z.testBit r=g.op.eval (g.inputs.map fun i=>(N.getD r []).getD i AB))/\(j6<=r->z.testBit r=AB)):i6 (N.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[A3,Ig];by_cases h:r < N.length
 . simp only[h,↓reduceIte];have:=Zh (w:=N.getD r []) (g:=g);rw[d _ (Ch h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def It:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def A5 (gs:W Gate):ℕ:=(gs.filter fun g=>It g.op).length
lemma Wo (C:Circuit):A5 C.gates=PEqualNP.NotBracket.notCount C:=by unfold A5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma aC {N:W (W aa)} {L:ℕ} (t:∀ w ∈ N,w.length=L) (o:N.length=j6) (av:ab ℕ) (c:∀ i,j8 c7 av (i6 N i)) (g:Gate) (hg:Cv g):∃ z,(j8 c7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ g1 c7 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g7 c7 a))/\i6 (N.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=aV o;have s:∀ r,j6<=r->c7.testBit r=AB:=fun r f=>by rw[G2];simp;omega
 have hmk':∀ r,r < j6->c7.testBit r=AC:=fun r f=>by rw[G2];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c7,inl (inr (inl rfl)),D8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),D8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c7,inl (inr (inl rfl)),D8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i6 N i,inl (c i),D8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[A3,GateOp.eval],m i r⟩
  . refine ⟨i6 N i,inl (c i),D8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[A3,GateOp.eval],m i r⟩
  . refine ⟨c7^^^i6 N i,?_,D8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c7^^^i6 N i=0
        . exact inl (inl e)
        . by_cases d:c7^^^i6 N i=c7
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i6 N i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,A3,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i6 N i&&&i6 N j,?_,D8 t o _ _ ?_⟩
    . by_cases e:i6 N i&&&i6 N j=0
      . exact inl (inl e)
      . by_cases d:i6 N i&&&i6 N j=c7
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bg,In (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,In (m i)];exact c i
            . by_cases he:i6 N i=i6 N j
              . left;rw[he,cd];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[A3,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨i6 N i|||i6 N j,?_,D8 t o _ _ ?_⟩
    . by_cases e:i6 N i|||i6 N j=0
      . exact inl (inl e)
      . by_cases d:i6 N i|||i6 N j=c7
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,CA];exact c j
          . rw[b0,be,Iq (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,ck];exact c i
            . rw[a0,Iq (m i)] at d;exact absurd rfl d
            . by_cases he:i6 N i=i6 N j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[A3,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c7^^^i6 N i,?_,D8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c7^^^i6 N i=0
        . exact inl (inl e)
        . by_cases d:c7^^^i6 N i=c7
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i6 N i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,A3,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def R7 (gs:W Gate) (N:W (W aa)):W (W aa):=gs.foldl (fun N g=>N.map (fun w=>step w g)) N
lemma aH (c:W Gate):∀ N,R7 c N=N.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro N;simp[R7]
 | cons g c d=>intro N;show R7 c (N.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma aI (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Cv g)
  (m:tgt≠0) (l:tgt≠c7) :
  ∀ (L:ℕ) (N:W (W aa)) (av:ab ℕ),(∀ w ∈ N,w.length=L)->N.length=j6 ->
   (∀ i,j8 c7 av (i6 N i))->∀ o,i6 (R7 gs N) o=tgt ->
   l7 (g1 c7) (g7 c7) tgt gs.length (A5 gs) av:=by
 induction gs with
 | nil =>
  intro L N av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L N av hl hN d o ho;obtain ⟨z,hz,f⟩:=aC hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ N.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(N.map (fun w=>step w g)).length=j6:=by simp[hN]
  have e:A5 gs<=A5 (g::gs):=by
   unfold A5;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j8 c7 av (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ct hl g hi];exact d i
    exact inl (I2 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j8 c7 (insert z av) (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Ct hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     I2 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j8 c7 (insert z av) (i6 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Ct hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:A5 (g::gs)=A5 gs+1:=by
     unfold A5;rw[AR,ite_eq_left (by simp[It,j])];simp
    have h:A5 (g::gs) - 1=A5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bZ:D9.length=j6:=by decide +kernel
lemma Is:∀ w ∈ D9,w.length=12:=by decide +kernel
lemma Bh:i5≠0/\i5≠c7/\i5&&&c7=i5:=by decide +kernel
lemma aY:(AF 12).all (fun i=>let x:=i6 D9 i
 beq x 0||beq x c7||(c5.map (fun u=>land u c7)).contains x)=AC:=by decide +kernel
def V7 (i j w:Nat):Nat:=U3 (CI 2 i) fun pi=>U3 (CI 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma zX (i j w:Nat):V7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold V7;rw[Df,Df,Y9,Y9];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Yb (i j w k:Nat):(V7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[zX];by_cases e:i=j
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
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>V7 i j (m8 xs w)
def Bn:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bn xs)
lemma P7 (c:W (Nat×Nat)) (w k:Nat):(m8 c w).testBit k=w.testBit (Bn c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (Yb i j _ k).trans (e _)
lemma Xz (c:W (Nat×Nat)):Function.Injective (m8 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Bn c).surjective k;simpa only[P7] using congrArg (fun z:Nat=>z.testBit j) d
lemma Xy (c:W (Nat×Nat)) (a b:Nat):m8 c (a&&&b)=m8 c a&&&m8 c b:=by apply ao;intro j;simp only[P7,al]
lemma Yi (c:W (Nat×Nat)) (a b:Nat):m8 c (a|||b)=m8 c a|||m8 c b:=by apply ao;intro j;simp only[P7,an]
lemma Ya (c:W (Nat×Nat)) (a b:Nat):m8 c (a^^^b)=m8 c a^^^m8 c b:=by apply ao;intro j;simp only[P7,aq]
lemma Xo (c:W (Nat×Nat)):m8 c 0=0:=by apply ao;intro j;simp[P7]
lemma Av (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):l7 (g1 m) (g7 m) g k nu s->l7 (g1 (m8 i m)) (g7 (m8 i m)) (m8 i g) k nu (s.image (m8 i)):=by
 let f:=m8 i;have t:Function.Injective f:=Xz i;have z0:f 0=0:=Xo i
 have d {x:Nat} (y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AS f h
 | succ k p =>
  rintro (j | ⟨a,r,b,hb,ne,z,q,n⟩ | ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=bb.mp q
    refine inr (inl ⟨f a,AS f r,f b,AS f hb,
     fun e=>ne (t e),f z,bb.mpr ⟨?_,d o⟩,?_⟩)
    . rcases ba.mp c with rfl | h
      . exact ba.mpr (inl (Xy i a b))
      . rcases bc.mp h with rfl;exact ba.mpr (inr (bc.mpr (Yi i a b)))
    . simpa only[BS] using p nu _ n
  . obtain ⟨c,o⟩:=bb.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,bb.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bc.mp c with rfl;exact bc.mpr (Ya i m a)
    . simpa only[BS] using p (nu - 1) _ n
def k4 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l7 (g1 M) (g7 M) (i5&&&M) k 1 (k4 M A)
def G8:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::G8 xs (am/2) else G8 xs (am/2)
def B (am:ℕ):W ℕ:=G8 c5 am
lemma Xq {M k:ℕ} (h:f2 M k):V M c5 k:=h
lemma Hc {M k:ℕ} (h:V M c5 k):f2 M k:=h
lemma aM {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):k4 M A ⊆ k4 M d:=by intro x c;simp only[k4,bb,au,ar] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Gg {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:V M c k):V M A k :=
 fun d=>e (I3 d (aM h))
lemma Xh {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:V M c k):V M A k :=
 Gg (fun a d=>bm.mp (bl.mp h a d)) e
lemma V5 (L:W ℕ):∀ (d a:ℕ),a ∈ G8 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[G8] at c
 | cons x xs e =>
  intro d a c;simp only[G8] at c;split_ifs at c
  . rcases aw.mp c with rfl | f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
lemma Wp (c:ℕ) {M k:ℕ} (h:f2 M k):V M (B c) k :=
 Gg (fun a d=>V5 c5 c a d) h
def b6 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ k4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (g1 M) (g7 M) (i5&&&M) 1 0 zs S
lemma Aq {M K:ℕ} {A:W ℕ} (h:b6 M A K []):V M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=He g;exact h e S d i (fun _ f=>nomatch f) c
lemma Yt (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:b6 M s K e) (z:b6 M A K (w::e)):b6 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aw.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[k4,bb,au,ar] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bl.mp y a v;simp only[ad,beq_iff_eq,bm] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def N2 (M:ℕ) (d:W ℕ) (l:W N):aa:=d.all (fun r=>(l.map N.tt).contains (land r M))
def m5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W N :=
 let e:=v4 M d (AF j6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (z3 raw []).map (O1 e f)
def I5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W N)
  (A:W ℕ):aa :=
 let g:=v4 M d (AF j6)
 beq (land M c7) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j7 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map N.tt).Nodup &&
 f.all (J5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map N.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e7 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v4 M d (AF j6)
 beq (land M c7) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (j7 e.length) &&
 beq i (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def n3 (M d f g:ℕ):aa :=
 let e:=v4 M d (AF j6)
 beq (land M c7) M &&
 beq d (land i5 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def d8 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (j7 d.length) &&
 beq f (m2 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i5 p.1) 0&&!beq (land i5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma e6 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:n3 M c d j=AC) (i:d8 M f g K e=AC):e7 M c d j f g K e=AC:=by unfold e7;unfold n3 at h;unfold d8 at i;simp only[af] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma Yn (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W N) (A:W ℕ):I5 M c f i g h K e d A=(e7 M c f i g h K e&&decide (d.map N.tt).Nodup&&d.all (J5 M (v4 M c (AF j6)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map N.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Hx:∀ (d c:W ℕ) (y:ℕ),y ∈ z3 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[z3]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bm.mp e;rw[z3,ite_eq_left e,f,aw];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[z3,ite_eq_right e,f,aw,aw];tauto
lemma Yo:∀ (d c:W ℕ),c.Nodup->(z3 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[z3];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[z3,ite_eq_left e];exact f c h
  . rw[z3,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bm.mpr g),h⟩)
lemma cA (c d:W (ℕ×ℕ)) (w:ℕ):(O1 c d w).tt=w:=rfl
lemma aD (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (O1 c d)).map N.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[br,e,cA]
lemma Ii (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(m5 M c d A).map N.tt=z3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 aD _ _ _
lemma aB {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):J5 M c d (O1 c d y)=AC:=by unfold J5 O1;simp only[e,g,f,ah,CH,CE]
lemma Ih {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:N} (e:w ∈ m5 M c d A):∃ x ∈ A,w=O1 (v4 M c (AF j6)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m5,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Hx _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bt,ar,af,
  cb] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Bk {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:e7 M c e i f g K d=AC):I5 M c e i f g K d (m5 M c d A) A=AC:=by
 rw[Yn,h,ai];simp only[af,decide_eq_true_eq,bl];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ii];exact Yo _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Ih l;exact aB (by rw[j5,j5,bf,cd]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((m5 M c d A).map N.tt).contains (land x M))=AC
   rw[Ii];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bm.mpr;apply (Hx _ _ _).mpr;left;simp only[bt,ar,af,cb];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Ih l;exact bm.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma F {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=aN d c
lemma Wt {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:V M A d):V M A e :=
 fun f=>h (L6 f c (le_refl 1))
lemma Xp {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:b6 M A K c):b6 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bm.mp (bl.mp e r l))) g
lemma Wi {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):b6 M A K d:=by intro zs S e f _ c;exact h (I3 (L6 (Gc (o7 c)) e (le_refl 1)) f)
def e8 (Q M:Nat) (A:W Nat) (k:Nat):=¬ l7 (g1 M) (g7 M) (Q&&&M) k 1 (k4 M A)
def J4 (Q:Nat) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W N)
  (A:W ℕ):aa :=
 let g:=v4 M d (AF j6)
 beq (land M c7) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j7 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map N.tt).Nodup &&
 f.all (J5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map N.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Iw (Q:Nat) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ k4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (g1 M) (g7 M) (Q&&&M) 1 0 zs S
lemma Hp {Q:Nat} {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W N} {A k0:W ℕ} (h2:J4 Q M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,e8 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>N2 M k0 l&&A8 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n4 (g1 M) (g7 M) c 1 0 zs (l.map N.tt).toFinset):Iw Q M A K k0:=by
 unfold J4 at h2
 simp only[af,cb,beq_eq,ble_eq,j5,x7,
  decide_eq_true_eq,bl,ad,bm] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v4 M c (AF j6)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Bo M c (AF j6)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (k4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=Q&&&p.1:=by
   rw[j,bf,bg M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have b0:(l.map N.tt).Nodup:=by
  have r2:(l.map N.tt).Sublist (z.map N.tt):=List.Sublist.map N.tt List.filter_sublist;exact zc.sublist r2
 have i:∀ w ∈ l,f4 M g d w:=fun w hw =>
  W0 (zb w (bt.mp hw).1)
 have e4:(l.map N.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[k4,bb,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n4 (g1 M) (g7 M) c 1 0 zs (l.map N.tt).toFinset:=e4 ▸ o0;have htr':=o7 hpor'
 have h3:l.length<=K+1:=by
  have:=q6 htr';rw[bs b0,bu] at this;omega
 have t2:=V2 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=R0 i (by omega)
 have b1:=p6 d.length (m2 K d) (i3 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:q2 (fun M'=>k4 M' A) d K 1 (o - i3 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,k4 (d.getD f (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bt.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bf,bg M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have i4:(o - i3 l)&&&m=m:=by
  rw[l2];exact K7 (avM_fn:=fun M'=>k4 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=P8 v i htr';rw[hl,G5] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j6,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[cg];by_cases h4:b < j6
      . by_cases a0:M.testBit b=AC
        . exact cv.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cv.mpr a0;rw[j,al,s1,bj]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,G2] at this;simp[h4] at this;exact this
        rw[j,al,a0,bj]
     have w0:∃ b < j6,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < j6
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cv.mpr a0;rw[j,al,s1,bj]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,G2] at this;simp[h4] at this;exact this
        rw[j,al,a0,bj]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Be,Q8,BK,ar,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:A8 k1 m o K l=AC:=by
  unfold A8;simp only[zi,ah,ai,af,ble_eq,beq_eq,j5];refine ⟨⟨⟨h3,i4⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact P8 v i htr'
    . simp only[ag];exact K6 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ay v b0 i htr' t h
    . rfl
 have k2:N2 M k0 l=AC:=by
  simp only[N2,bl,j5,bm];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>N2 M k0 l&&A8 k1 m o K l) :=
  bt.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma Zf {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W N} {A k0:W ℕ} (h2:I5 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,V p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>N2 M k0 l&&A8 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n4 (g1 M) (g7 M) c 1 0 zs (l.map N.tt).toFinset):b6 M A K k0:=Hp (Q:=i5) h2 hL m1
lemma Xa {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W N} {A:W ℕ} (h4:I5 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,V p.1 A (p.2 - 1)) (k2:A8 e1 m g K e=AC->!f7 M c b1 e1 m K AC 0 (sub g (i3 e)) e=AC):b6 M A K A:=by
 unfold I5 at h4
 simp only[af,cb,beq_eq,ble_eq,j5,x7,
  decide_eq_true_eq,bl,ad,bm] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have i4:c≠M:=fun he=>by simp[he] at m1
 let r:=v4 M c (AF j6)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Bo M c (AF j6)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (k4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i5&&&p.1:=by
   rw[s,bf,bg M p.1,c2]
  refine ⟨c2,?_,?_,o1,?_⟩
  . rw[a2];intro he;simp[he] at s1
  . rw[a2];intro he;simp[he] at s0
  . rw[a2];exact hL p hp
 have z:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d3 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S y l2 u1 l3;rw[<- s] at l3;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have p2:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,a0,b2⟩:=ar.mp (za w hw);have t3:=u1 u a0;rw[b2] at t3;exact decide_eq_true t3
 have j:∀ w ∈ e,f4 M r d w:=fun w hw=>W0 (zc w hw)
 have p1:(e.map N.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,au,ar,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[k4,bb,au,ar] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ar.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n4 (g1 M) (g7 M) c 1 0 zs (e.map N.tt).toFinset:=p1 ▸ l3;have htr':=o7 hpor'
 have k0:e.length<=K+1:=by
  have:=q6 htr';rw[bs k,bu] at this;omega
 have r1:=V2 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=R0 j (by omega)
 have b0:=p6 d.length (m2 K d) (i3 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:q2 (fun v2=>k4 v2 A) d K 1 (g - i3 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,k4 (d.getD i (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ar.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bf,bg M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨au.mpr (ar.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - i3 e)&&&m=m:=by
  rw[d1];exact K7 (avM_fn:=fun v2=>k4 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=P8 o j htr';rw[hl,G5] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j6,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply ao;intro b;rw[cg];by_cases k1:b < j6
      . by_cases a1:M.testBit b=AC
        . exact cv.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bj]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,G2] at this;simp[k1] at this;exact this
        rw[s,al,a1,bj]
     have u3:∃ b < j6,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply i4;apply ao;intro b;by_cases k1:b < j6
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bj]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,G2] at this;simp[k1] at this;exact this
        rw[s,al,a1,bj]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Be,Q8,BK,ar,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:A8 e1 m g K e=AC:=by
  unfold A8;simp only[zd,ah,ai,af,ble_eq,beq_eq,j5];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ah];exact P8 o j htr'
    . simp only[ag];exact K6 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Ay o k j htr' y h
    . rfl
 have h1:=Hg (avM_fn:=fun v2=>k4 v2 A) t2 i4 o t K AC 0
  (g - i3 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !f7 M c b1 e1 m K AC 0 (g - i3 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Gd {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e7 M c e i f g K d=AC) (l:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:([⟨0,sub g (i3 (m5 M c d A)),m5 M c d A⟩]:W j1).all (fun s=>!f7 M c e i f K AC s.ls s.pz s.ws)=AC):b6 M A K A :=
 Xa (Bk j) l (fun _=>by simpa using h)
lemma Xd {K m:ℕ} (d:c5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (h:b6 c7 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n4 (g1 c7) (g7 c7) i5 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have f:=bl.mp d x (V5 c5 m x e);simpa[af,j5,and_assoc] using f
 have j:i5&&&c7=i5:=Bh.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact bb.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
lemma b5 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:V M c k):V M A k:=Xh h d
lemma f1 (c:ℕ) {M k:ℕ} (h:f2 M k):V M (B c) k:=Wp c h
lemma Fr {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:V M A d):V M A e:=Wt c h
lemma g3 {M k:ℕ} (h:f2 M k):V M c5 k:=h
lemma g2 {M k:ℕ} (h:V M c5 k):f2 M k:=h
lemma f6 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:b6 M d K c) (f:b6 M A K (w::c)):b6 M A K c:=Yt w e g f
lemma f5 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:b6 M A K c):b6 M A K d:=Xp e h
lemma B0 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:V M A K):b6 M A K c:=Wi c h
lemma o5 {M K:ℕ} {A:W ℕ} (h:b6 M A K []):V M A K:=Aq h
lemma U {a b:aa} (h:(a&&b)=AC):a=AC:=(af a b ▸ h).1
lemma O {a b:aa} (h:(a&&b)=AC):b=AC:=(af a b ▸ h).2
lemma J {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=U (U (U h))
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (U (U h))
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (U h)
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def M7 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma U6 {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ M7 M A<->x ∈ k4 M A:=by
 simp only[M7,k4,bt,ar,bb,au,
  af,cb,j5]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cv.mpr (fun h=>e (beq_eq.mp h)),cv.mpr (fun h=>d (beq_eq.mp h))⟩
def a6 (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::a6 (n/4096)
def a5 (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m8 xs M) M'&&beq (m8 xs (land i5 M)) (land i5 M')&&(M7 M A).all (fun x=>(M7 M' A').contains (m8 xs x))
lemma a7 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:a5 e M f A g=AC) (h:V f g k):V M A k:=by unfold a5 at c;simp only[af,beq_eq,j5,bl,bm] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Av e M (i5&&&M) k 1 (k4 M A) l;rw[o,m] at hb';apply h;apply I3 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact U6.mp (d x (U6.mpr j))
lemma Bi:∀ (c:W ℕ) (m:ℕ),c.Nodup->(G8 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[az] at e
  unfold G8
  split_ifs
  . rw[az]
    exact ⟨fun d=>e.1 (V5 c (m/2) x d),Bi c (m/2) e.2⟩
  . exact Bi c (m/2) e.2
def h5 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c7) M_sub&&!beq (land i5 M_sub) 0&&!beq (land i5 M_sub) M_sub&&ble K ((A.filter (fun u=>i2 M_sub u)).length+K_sub)
lemma h7 {M_sub K_sub K m:ℕ} (s:c5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (c3:c5.Nodup) (c:h5 M_sub K_sub K (B m)=AC) (hL:V M_sub (B m) K_sub):b6 c7 (B m) K (B m):=by
 unfold h5 at c;simp only[af,cb,beq_eq,ble_eq,j5] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i5&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i5&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i5&&&c7=i5:=Bh.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have hp:=bl.mp s x (V5 c5 m x hx);simpa[af,j5,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[k4,bb,au,ar] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact au.mpr o
  . intro hx;have o:=au.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o7 l
 have g:∀ t ∈ (B m).toFinset,j8 M_sub (k4 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=au.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨au.mpr (ar.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Ar j c2 c1 zs 1 (B m).toFinset (k4 M_sub (B m)) b2 g;have v:(B m).Nodup:=Bi c5 m c3
 have f:((B m).toFinset.filter (fun w=>i2 M_sub w=AC)) =
   ((B m).filter (fun w=>i2 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>i2 M_sub w=AC)).card =
   ((B m).filter (fun w=>i2 M_sub w)).length:=by
  rw[f,bs (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (L6 d1 d (le_refl 1))
def M1 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W N->W ℕ->ℕ->ℕ->ℕ->W N->W j1
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W j1) []
    (let l:=f.reverse
     AA (motive:=fun _=>W j1) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (k9 e l) (beq len K))
       (beq (c6 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AG (motive:=fun _=>W j1) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W j1)
       (AA (motive:=fun _=>W j1) []
        (M1 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W j1) []
       (U3 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W j1) []
         (U3 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W j1) []
           (M1 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def q3 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W N):W j1:=M1 h e K g M d (M8 AC d) 0 f 0 []
lemma Zw (d c:W N):i3 (d++c)=i3 d+i3 c:=by
 induction d with
 | nil=>simp[i3]
 | cons w e ih=>change w.c+i3 (e++c)=(w.c+i3 e)+i3 c;omega
lemma As {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W N} (f:∀ w ∈ g,f4 M c e w) (r:ℕ) (j:c.length<=r):(c6 d g).testBit r=AB:=by
 rw[n6];simp only[BE];intro w h;have i:=Il (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,al,i,bj];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Ge {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W N} (f:∀ w ∈ g,f4 M c e w) (h:c6 AB g=2^c.length - 1):c6 AC g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,n6,bq] at o;obtain ⟨w,j,d⟩:=o;rw[n6,bq];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[As f r i,ap];simp[l]
lemma Ft {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W N} (i:p.Sublist f) (h:∀ w ∈ l,f4 M c d w) (g:∀ w ∈ f,f4 M c d w) (e:c6 AC (l++p)=2^c.length - 1):lor (c6 AC l) (c6 AC f)=2^c.length - 1:=by
 apply ao;intro r;change ((c6 AC l)|||(c6 AC f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,B7,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[n6,bq] at v;obtain ⟨w,y,o⟩:=v
     have m:(c6 AC f).testBit r=AC:=by
      rw[n6,bq];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[As h r j,As g r j,ap];simp[q]
lemma Xl {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W N} (m:∀ w ∈ p,f4 M l c w) (s:∀ w ∈ q,f4 M l c w) (v:(p++q).length<=K+1) (hg:(m2 K c - i3 (p++q))&&&j7 c.length=j7 c.length):(m2 K c - i3 p)&&&j7 c.length=j7 c.length:=by
 have y:=V2 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,f4 M l c w:=fun w hw=>by
  rcases bh.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=R0 o (by omega);have i:=R0 m (by simp at v;omega)
 have h:=p6 c.length (m2 K c) (i3 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=p6 c.length (m2 K c) (i3 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[C9 c.length _ h.1] at hg;rw[C9 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:j4 p e<=j4 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[j4]
  | cons w ws ih=>simp only[ca,j4];exact Nat.add_le_add_left ih _
 omega
lemma Fu {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W N),l2.Sublist s->((c.reverse++s).map N.tt).Nodup->(∀ w ∈ c.reverse++s,f4 M d lanes w)->N2 M c3 (c.reverse++l2)=AC->A8 (2^d.length - 1) (j7 lanes.length) (m2 K lanes) K (c.reverse++l2)=AC->(⟨0,m2 K lanes - i3 (c.reverse++l2),c.reverse++l2⟩:j1) ∈ M1 (2^d.length - 1) (j7 lanes.length) K c3 M s (M8 AC s) c.length (m2 K lanes - i3 c.reverse) (c6 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold A8 at v;simp only[af,cb,ble_eq,beq_eq,j5] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:c6 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ge t l
  unfold M1
  have h0:(!c.isEmpty&&beq (c6 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (k9 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (c6 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[o3];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m2 K lanes - i3 c.reverse,c.reverse⟩:j1) ∈
   AA (motive:=fun _=>W j1) [] [⟨0,m2 K lanes - i3 c.reverse,c.reverse⟩]
    (AA
     (AA AC (k9 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (c6 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,f4 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:f4 M d lanes w:=t w (BH _ (List.mem_cons_self));have i:∀ x ∈ s,f4 M d lanes x:=fun x hx=>t x (BH _ (bR _ hx))
  have k1:∀ x ∈ c.reverse++l2,f4 M d lanes x:=fun x hx=>by
   rcases bh.mp hx with ha | hl
   . exact g x ha
   . exact t x (BH _ (z.subset hl))
  have h:=v;unfold A8 at h;simp only[af,cb,ble_eq,beq_eq,j5] at h
  have m:c6 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ge k1 l
  rw[Zt AC (w::s)];unfold M1;simp only[bh];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bq.mp e1;have f:=bl.mp b2 r k2;rw[bm] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[br,az] at h4;rw[AL,bh] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map N.tt hsub').subset c2)
   have j:lor (c6 AC c.reverse) (c6 AC s)=2^d.length - 1 :=
    Ft hsub' g i m
   simp only[a1,j,CH]
   have hnd':((c.reverse++s).map N.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map N.tt)
   have hwf':∀ x ∈ c.reverse++s,f4 M d lanes x:=fun x hx=>by
    rcases bh.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=AC:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aF] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:i3 (w::c).reverse=i3 c.reverse+w.c:=by
    rw[ay,Zw];change i3 c.reverse+(w.c+0)=_;omega
   have e2:sub (m2 K lanes - i3 c.reverse) w.c =
     m2 K lanes - i3 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,f4 M d lanes x:=fun x hx=>by
    rw[ay,bh,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,f4 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m2 K lanes - i3 (w::c).reverse)&&&j7 lanes.length =
     j7 lanes.length:=by
    apply Xl o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (c6 AC c.reverse) w.s1=c6 AC (w::c).reverse:=by
    rw[ay,B7];change (c6 AC c.reverse)|||w.s1=(c6 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (c6 AC (w::c).reverse) (c6 AC s)=2^d.length - 1:=by
    apply Ft hsub' o i;rw[q];exact m
   simp only[y,o3,↓reduceIte,Df,e2,j5,a2,CH,b0,j]
   have hnd':(((w::c).reverse++s).map N.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,f4 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma Iv {Q:Nat} {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W N} {A k2:W ℕ} (b2:J4 Q M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,e8 Q p.1 A (p.2 - 1)) (k1:(q3 c2 j f K k2 M m).all (fun s=>!f7 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):Iw Q M A K k2:=by
 have m1:=b2;unfold J4 at b2
 simp only[af,cb,beq_eq,ble_eq,j5,x7,
  decide_eq_true_eq,bl,ad,bm] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v4 M d (AF j6)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Bo M d (AF j6)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (k4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,bf,bg M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,f4 M a1 c w:=fun w hw=>W0 (x w hw);apply Hp m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bt.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - i3 l,l⟩:j1) ∈ q3 c2 j f K k2 M m:=by
  unfold q3;rw[d3,r,t]
  have h1:=Fu p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[i3,c6] using h1
 have c3:∀ w ∈ l,f4 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map N.tt).Nodup:=k.sublist (i.map N.tt);have htr':=o7 d2
 have p1:l.length<=K+1:=by
  have:=q6 htr';rw[bs e1,bu] at this;omega
 have o0:=V2 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=R0 c3 (by omega)
 have z:=p6 c.length (m2 K c) (i3 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:q2 (fun t2=>k4 t2 A) c K 1 (f - i3 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have i4:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,k4 (c.getD g (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bf,bg M _,i4.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Hg (avM_fn:=fun t2=>k4 t2 A) s0 r2 h3 o K AC 0
  (f - i3 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bl.mp k1 ⟨0,f - i3 l,l⟩ c1;change !f7 M d a2 c2 j K AC 0 (f - i3 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Yj {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W N} {A k2:W ℕ} (b2:I5 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,V p.1 A (p.2 - 1)) (k1:(q3 c2 j f K k2 M m).all (fun s=>!f7 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):b6 M A K k2:=Iv (Q:=i5) b2 hL k1
lemma f3 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:e7 M c f i e g K d=AC) (m:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(q3 i e g K j M (m5 M c d A)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):b6 M A K j :=
 Yj (Bk l) m h
lemma e9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e7 M c f i e g K d=AC) (l:∀ p ∈ d,V p.1 A (p.2 - 1)) (h:(q3 i e g K [] M (m5 M c d A)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):V M A K :=
 Aq (f3 j l h)
lemma p9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:e7 M c f i e g K d=AC) (m:∀ p ∈ d,f2 p.1 (p.2 - 1)) (h:(q3 i e g K [] M (m5 M c d c5)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):f2 M K :=
 Hc (e9 j (fun p l=>Xq (m p l)) h)
abbrev R9 (cell target ngoal m60 guard k:ℕ) (s:j1):aa :=
 !f7 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev Iu (cell target ngoal m60 guard k:ℕ) (q:aa×j1):aa :=
 !f7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b9 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (q3 M60 GD BI K req M (m5 M T L A)).all (R9 M T NG M60 GD K)
lemma Zp {K v t:ℕ} {g:W ℕ} (b0:e7 c7 i5 t v 0 0 K []=AC) (y:c5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (a2:(q3 v 0 0 K [] c7 (m5 c7 i5 [] c5)).all (fun s=>g.any (fun m=>s.ws.map N.tt==B m))=AC) (a1:∀ m ∈ g,b6 c7 (B m) K (B m)):f2 c7 K:=by
 have c:=Bk (A:=c5) b0;have a0:=c;unfold I5 at c
 simp only[af,cb,beq_eq,ble_eq,j5,x7,
  decide_eq_true_eq,bl,ad,bm] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v4 c7 i5 (AF j6)
 have i:∀ w ∈ m5 c7 i5 [] c5,f4 c7 r [] w :=
  fun w hw=>W0 (k w hw)
 apply Hc;apply Aq;apply Zf a0 b7;intro l hl zs hz hp;obtain ⟨d,j⟩:=bt.mp hl;have p:l.Sublist (m5 c7 i5 [] c5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - i3 l,l⟩:j1) ∈
   q3 v 0 0 K [] c7 (m5 c7 i5 [] c5):=by
  unfold q3
  have h1:=Fu (lanes:=[]) b1 (fun _ h=>by cases h)
   (m5 c7 i5 [] c5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,j7,m2] using z)
  rw[q];simpa[i3,c6,j7,m2] using h1
 have h:=bl.mp a2 ⟨0,0 - i3 l,l⟩ f;obtain ⟨m,hm,he⟩:=bq.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Xd y (a1 m hm) zs hz hp
lemma Jg {M T ng d gd bi k:Nat} {A:W Nat} {ds:W (Nat×Nat)}
 (h:J4 T M T ng d gd bi k ds (m5 M T ds A) A=AC)
 (hs:∀ p ∈ ds,e8 T p.1 A (p.2-1))
 (hd:(q3 d gd bi k [] M (m5 M T ds A)).all
 (fun s=>!f7 M T ng d gd k AC s.ls s.pz s.ws)=AC):e8 T M A k:=by
 have e:=Iv h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=He hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
abbrev cw:=[(57811402805,11)]
abbrev cx:=[(39738146853,8)]
abbrev cy:=B 4094
abbrev cz:=B 4091
abbrev da:=B 3582
abbrev db:=B 4030
abbrev dc:=B 3071
abbrev dd:=B 3070
abbrev de:=B 2046
abbrev df:=B 4087
abbrev dg:=B 3583
abbrev dh:=B 4079
abbrev di:=B 3838
abbrev dj:=B 2047
abbrev dk:=B 3966
abbrev dl:=B 3967
abbrev dm:=B 3831
abbrev dn:=B 3067
abbrev dp:=B 4031
abbrev dq:=B 3839
abbrev dr:=B 3055
abbrev dt:=B 3039
abbrev du:=B 3959
abbrev dv:=B 3063
abbrev dw:=B 4063
abbrev dx:=B 4093
abbrev dy:=B 4027
abbrev dz:=B 3963
abbrev ea:=B 3823
abbrev eb:=B 3575
abbrev ec:=B 4023
abbrev ed:=B 3579
abbrev ee:=B 2039
abbrev ef:=B 3567
abbrev eg:=B 2031
abbrev eh:=B 4028
abbrev ei:=B 4015
abbrev ej:=B 4029
abbrev ek:=34905131040
abbrev el:=17452565520
abbrev em:=8726282760
abbrev en:=0x7ffffffffffffffffffffffff
abbrev eo:=0x7fffffffffffffff
abbrev ep:=67645734912
abbrev er:=0xfffffffffffffffffffffffffffffffffffffff
abbrev et:=1090785345
abbrev eu:=0xffffffffffffffff
abbrev ev:=4363141380
abbrev ew:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ex:=46892494891
abbrev ey:=2181570690
abbrev ez:=0x7ffffffff
abbrev fa:=0xfffffffffffffffffffffffff
abbrev fb:=1056964608
abbrev fc:=184594443
abbrev fd:=16515072
abbrev fe:=29451202587
abbrev ff:=48330362925
abbrev fg:=29444124699
abbrev fh:=61218459705
abbrev fi:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fj:=64356331579
abbrev fk:=0x1011021432872882c948c58d4ce5cf51055151359471971a75b89f8a08e1
abbrev fl:=0x20820820820820
abbrev fm:=55630049331
abbrev fo:=62174527545
abbrev fp:=0x820c32042852c63073883c9
abbrev fq:=0x820820820
abbrev fs:=0x820c31041851c63073883c9
abbrev ft:=704815146
abbrev fu:=66537652285
abbrev fv:=0x1411821c32442852c63473883c9
abbrev fw:=0x1011421c32042452c63073483c9
abbrev fx:=0x811431442072c92ca48c50d4ce5cf5505915955d669975b75c81f8e18e2
abbrev fy:=67628687422
abbrev fz:=51266908207
abbrev ga:=167813130
abbrev gb:=0x820820820820
abbrev gc:=46903590955
abbrev gf:=0x20820820820820820820820820820820
abbrev gg:=57811619893
abbrev gh:=56922210357
abbrev gi:=44711280681
abbrev gj:=0xfffffffff
abbrev gk:=0x1011821c32042852c63073883c9
abbrev gl:=0xfffff
abbrev gm:=151031817
abbrev gn:=0x410820c31441851c63473883c9
abbrev gp:=64356089915
abbrev gq:=3194892
abbrev gu:=42540625959
abbrev gv:=0x5c07412c21438c44454c66476487497ca34b48c60d4ce5cf7904915126936546158166978187197da8db89c79d81e8df8a1
abbrev gw:=0x1011021432872882c948c58d4ce5cf5105515135947988997da8db81c85d81f8a0
abbrev gx:=172074
abbrev gy:=62174761017
abbrev ia:=55616679987
abbrev ib:=11995754507
abbrev ic:=0x20820820
abbrev ie:=0x410820c32442852c63473883c9
abbrev ig:=258048
abbrev ii:=52626194481
abbrev ij:=0x3003c138234340444524755379885981a7db89c8dd
abbrev ik:=0x20820820820
abbrev il:=44023414825
abbrev im:=0xc32042452c63073483c9
abbrev io:=61069066296
abbrev ip:=44722196521
abbrev iq:=0xfffffffffffffff
abbrev ir:=0x820820820820820820820820820820
abbrev it:=0x3ffff
abbrev iu:=0x8020638c8127d37948558968d7698
abbrev iv:=0x20820820820820820820820820820
abbrev iw:=9814671369
abbrev ix:=54774411315
abbrev iy:=46171074603
abbrev iz:=0x10228840e59471a8a0
abbrev ja:=0x10110228728840d40e59359471971a89f8a0
abbrev jb:=0x800811431442062072c92ca80c78d7ce8cf8508917d28137948958d685769869975b75c
abbrev jc:=0xc31041451c63073483c9
abbrev jd:=0x820820
abbrev je:=28998217755
abbrev jf:=221564941
abbrev jg:=0x401431441c62c92ca7cc78d80e8cf8508917927d38148958d685765875b75c7de
abbrev jh:=834928689
abbrev ji:=61218226233
abbrev jj:=25769902104
abbrev jk:=3727374
abbrev jl:=0x3003c134238340444524724838d3ce5535547988597da81b89c8dd81f860
abbrev jm:=647651366
abbrev jn:=49073541165
abbrev jo:=41886154791
abbrev jp:=35987128353
abbrev jq:=27917393946
abbrev jr:=26172456984
abbrev js:=20406153235
abbrev jt:=0x20820
abbrev ju:=0xffffffffffffff
abbrev jv:=68719476736
abbrev jw:=57811402805
abbrev jx:=49085153325
abbrev jy:=28991139867
abbrev jz:=11811205131
abbrev ka:=0x10210328828940e40f59459571a71b8a08a1
abbrev kb:=0x820820820820820
abbrev kc:=0x8120738d51369981f
abbrev kd:=55848206388
abbrev ke:=51539804208
abbrev kf:=44711448617
abbrev kg:=38168166435
abbrev kh:=29451091995
abbrev ki:=14180155405
abbrev kj:=0x3c02415428436c484538620750880968a54b44c54d5ce8cf7508518525d38547956168d77988598da7db85c81d81e8df8a1
abbrev kk:=9150170671482912
abbrev kl:=630456357
abbrev km:=0xffffffffffffffffffffffff
abbrev kn:=0x4804c15c25435045852c82ca44e4505945d675a75c8e08e2
abbrev ko:=0x1431442c92ca48c4cd50e5cf5505915955d675b75c8e18e2
abbrev kp:=0x10228840e7927d38948558168d77987d981a85b89c8dd8a0
abbrev kq:=0x8008120620738c38d8127937d48558968d76986997de81f
abbrev kr:=0x4804811826033047855466072486c93ca84b5cc78d84e74f4508d14d26146557967d77987d975a71b8dc89d8e08a1
abbrev ks:=0x2403c15428436c484530748878960a78b78c44d5ce8cf7508517928538547d56568d77988d985a81b85c7dd8e08a1
abbrev kt:=0x808012023835046858067c77c83494ca64b7cc78d80e7cf49061151289389489571781885979a7db89c7dd8df860
abbrev ku:=0x404c17c21c36443457c650780880968a38b64c58d88e68f7107114d27947d56166577987d985a81b81c85d8e08a1
abbrev kv:=425984025
abbrev kw:=62159818809
abbrev kx:=27168809000
abbrev ky:=27168677896
abbrev kz:=0x5c04c14825435845055064c75c854958a48b74c64d60e6cf7106918d27d37948558968178d87d979a85b89c81d
abbrev la:=0x5c04815825034c45455465c74c858948a50b50c54d48e4cf5d05917526137146956566d78d879989a81b7dc85d
abbrev lc:=0x4804c15c25435845052c844e75a8e0
abbrev ld:=65535
abbrev lf:=17476
abbrev lg:=0x10028158240370488558620750838968a80b70c58d48e70f6107916925135956567d769971b85d89e81f8a1
abbrev lh:=0x10028140288358470558658730878948a60b48c58d58e7cf4d06514d259481569771871971a8db89e89f8a0
abbrev li:=0x407c11c23434c46451c680738950a68b7cc78d80e7cf4906114d289389571779885981a7db89c7dd85e8df
abbrev lj:=0x20820820820820820
abbrev lk:=954204216
abbrev ll:=562298913
abbrev lm:=419532825
abbrev ln:=11980845
abbrev lp:=44023582761
abbrev lq:=38168309795
abbrev lr:=37187522579
abbrev lu:=24702185495
abbrev lv:=22554083349
abbrev lw:=0x1012023031842853861c72c83c9
abbrev lx:=2282524691
abbrev ly:=11714604
abbrev lz:=0x5c04c14825435045855864c75c854948a50b74c64d60e6cf6907115125945d671875a8de8e08e2
abbrev ma:=766955565
abbrev mb:=0x400811431441c62072c92ca4cc50d48e5cf5505915125135955d665869975b75c7de81f8e18e2
abbrev md:=0x3c02415426c484538620750854968a80b38d48e6107916126935946d57168977197dd81f8a0
abbrev me:=0x2403c16c254384454530760848978a48b48c44d74e5cf8d05515536547d675975b81c8df8e1
abbrev mf:=66537902141
abbrev mg:=48318566445
abbrev mh:=42540625920
abbrev mi:=40349204517
abbrev mj:=39738146853
abbrev ml:=37581107235
abbrev mm:=35442130977
abbrev mn:=32220241950
abbrev mo:=28998217728
abbrev mq:=20406075411
abbrev mr:=10649640
abbrev ms:=0xffffffff
abbrev mt:=0x3003413c24433844052482c92ca48c4cd54e5cf5105915945955d66da75b75c8608e18e2
abbrev mu:=0x801011432062872c980c88d78e8cf7d08517927d38148558968d781889979a8db7dc85d
abbrev mv:=0x801011432062872c980c88d78e8cf7d08517927d38148558968d769871975b81e89f8e1
abbrev mw:=954433592
abbrev mx:=715825194
abbrev my:=715653162
abbrev mz:=664694823
abbrev na:=0x810c32842452c63873483c9
abbrev nd:=0x20820820820820820820820
abbrev nf:=10915881
abbrev nh:=10117158
abbrev ni:=0x5c04c14825435845052c62c874c64d60e6cf7106918d27d379485589681769875a
abbrev nj:=0x4804c15c25035845452c82c948c4cd54e5cf5905117987d98da81b89c85d8608e1
abbrev nk:=0x3003814424033c43453064473483c940a38b40f5135d459569975a71b81f8e08a1
abbrev nl:=1863687
abbrev nm:=0x401021031c62882897cc78d88e80f8508d14d25945957987d985a89b81c8dd7de
abbrev nn:=664694784
abbrev np:=56706990132
abbrev nq:=55834574900
abbrev nr:=54525952050
abbrev ns:=52344913968
abbrev nt:=47256354860
abbrev nv:=44034330665
abbrev nx:=40358903845
abbrev ny:=38663393285
abbrev nz:=37053272083
abbrev oa:=34368426001
abbrev ob:=33814343711
abbrev oc:=28353495066
abbrev od:=27162386440
abbrev oe:=26850033704
abbrev og:=18576777248
abbrev oh:=11995709451
abbrev oi:=0x3011827834846053063473487c94ca64b38d80f5106915138957176998db81f
abbrev oj:=10383399
abbrev ol:=0x3003813c23434044452072483cd3ce51355479881985a7db89c8dd85f860
abbrev oo:=0x400811c620764c68d60e6cf7107517d28137948558968d769869981e81f
abbrev oq:=9666969640
abbrev os:=805503024
abbrev ot:=2281738259
abbrev ou:=218157069
abbrev ov:=204472332
abbrev ow:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ox:=62277263418
abbrev oy:=61069295672
abbrev oz:=55629840435
abbrev pa:=49073544000
abbrev pb:=42949836840
abbrev pc:=41482489863
abbrev pe:=41482223638
abbrev pf:=39334445077
abbrev pg:=38664142884
abbrev ph:=31632654365
abbrev pk:=27269529625
abbrev pl:=27203207208
abbrev pm:=26146463784
abbrev pn:=20401172480
abbrev po:=16361779200
abbrev pp:=16110120975
abbrev pr:=13962104845
abbrev ps:=12247086
abbrev pt:=0x1012023031442453461c72c83c9
abbrev pu:=9584676
abbrev pv:=3993615
abbrev pw:=971477049
abbrev py:=783999022
abbrev rb:=9784418344
abbrev rc:=5453905920
abbrev rd:=11182122
abbrev re:=0x1011421c31041453073483c9
abbrev rf:=0x810c31841451c63873483c9
abbrev rg:=62159818752
abbrev rh:=60129771520
abbrev ri:=60129542200
abbrev rj:=44722028585
abbrev rk:=41610
abbrev rl:=41348239367
abbrev rm:=39728447525
abbrev rn:=39200231445
abbrev ro:=38177484800
abbrev rp:=37187485715
abbrev rq:=37187485699
abbrev rr:=37178347523
abbrev rs:=35039514641
abbrev rt:=35039477777
abbrev ru:=27168604200
abbrev rv:=27135246376
abbrev rx:=27135049768
abbrev ry:=20401172499
abbrev rz:=18611388448
abbrev sc:=16110120960
abbrev sd:=12884951052
abbrev se:=0x30118278348460538780950a68b7cf4d06518957178db
abbrev sf:=851968050
abbrev sg:=822284337
abbrev sh:=749731884
abbrev si:=738377772
abbrev sj:=698781737
abbrev sk:=687865897
abbrev sl:=647495718
abbrev sn:=570564642
abbrev so:=48048
abbrev sp:=238551054
abbrev sq:=11534380
abbrev sr:=0x7fffffffffffff
abbrev ss:=0x3003c13823434044452476126d369465571675785f
abbrev su:=0x10228860c64d70e6cf6907517927d38948558168d7
abbrev sv:=0x1021432882c948c4cd58e5cf51055171a75b8a08e1
abbrev sw:=0x811432072c948c50d4ce5cf59055169975b81f8e1
abbrev sx:=0x8020668c64d60e6cf7107518127d37948558968d7
abbrev sy:=0x401431c62c97cc78d80e8cf8908514d25d565875b
abbrev s2:=9716105256
abbrev s3:=9714147368
abbrev s4:=6443241495
abbrev s5:=180268
abbrev s6:=1192386592
abbrev s7:=1074790432
abbrev s8:=56784
abbrev ta:=79645873537609
abbrev tb:=65447116860
abbrev tc:=56589
abbrev td:=53687091250
abbrev te:=53469
abbrev tf:=52613550080
abbrev tg:=47883
abbrev th:=45243
abbrev ti:=38663356437
abbrev tj:=38177484835
abbrev tk:=37077647394
abbrev tm:=37044097043
abbrev tn:=35039514625
abbrev tp:=33814216735
abbrev tq:=32220241920
abbrev ts:=28998107163
abbrev tu:=27917393920
abbrev tv:=27236985384
abbrev tw:=27203420200
abbrev tx:=26850201625
abbrev ty:=18572582944
abbrev tz:=18258853920
abbrev ua:=14909496
abbrev ub:=0x1801c12022432842c5
abbrev uc:=971243577
abbrev ud:=869216307
abbrev ue:=783998976
abbrev uf:=783810606
abbrev ug:=715825152
abbrev uh:=704643114
abbrev ui:=604127268
abbrev uj:=587345955
abbrev uk:=408944664
abbrev ul:=3727360
abbrev um:=3293224
abbrev uo:=221511693
abbrev uq:=218103821
abbrev ur:=201375756
abbrev ut:=60942
abbrev uu:=57582
abbrev uv:=2233928386592
abbrev uw:=9682681896
abbrev ux:=0x248619e8a269a69a39628e79a8a28967
abbrev uy:=0x218618a39249249239e79a38e69a69a4
abbrev uz:=6389784
abbrev va:=5058579
abbrev vb:=3461133
abbrev vc:=3407885
abbrev vd:=15175737
abbrev ve:=0x9e5924968a28a289658a59a5922868
abbrev vf:=0x3003413824033c444528959571b8a1
abbrev vg:=0x10228860c64d70e6cf6907515948a0
abbrev vh:=0x10228840e7927d38948558168d771a
abbrev vi:=0x269a69a69a69a38e38e38e69a69a6
abbrev vj:=0x238e48a28a39659e68628a29a69e3
abbrev vk:=0x228668e59659a69a69a48a1924925
abbrev vl:=835129393
abbrev vm:=749912108
abbrev vn:=426086425
abbrev vo:=0x7ffffff
abbrev vp:=68719472703
abbrev vq:=65446871100
abbrev vr:=64424755260
abbrev vt:=63366475835
abbrev vu:=63351009339
abbrev vw:=61203517497
abbrev vx:=61152
abbrev vy:=60129771576
abbrev vz:=59070443575
abbrev wc:=55616679936
abbrev wd:=54526156850
abbrev we:=52626395185
abbrev wf:=51552190512
abbrev wg:=50176122926
abbrev wh:=50176122880
abbrev wi:=50175934510
abbrev wj:=48330365760
abbrev wk:=48330178605
abbrev wl:=44034330624
abbrev wm:=41482491351
abbrev wn:=41348239360
abbrev wo:=40811364359
abbrev wp:=40242876197721568301482641440
abbrev wq:=39334481941
abbrev wr:=39200227349
abbrev wt:=38663356421
abbrev wu:=37590282275
abbrev wv:=36516401171
abbrev ww:=35987263488
abbrev wx:=35030863889
abbrev wy:=34368389137
abbrev wz:=33294250015
abbrev xa:=32723435550
abbrev xb:=30534533148
abbrev xc:=30072225820
abbrev xd:=27263078425
abbrev xe:=27236851720
abbrev xf:=27128954920
abbrev xg:=26850099225
abbrev xh:=26849910792
abbrev xi:=26849837096
abbrev xj:=26849837064
abbrev xk:=26843619336
abbrev xl:=25777233928
abbrev xm:=25088061463
abbrev xn:=22548664341
abbrev xo:=20406153216
abbrev xp:=18611175456
abbrev xq:=18258944000
abbrev xr:=18258010144
abbrev xt:=18257879040
abbrev xu:=14176747533
abbrev xv:=0x8a79e79e49e59a39e79e58a58e7
abbrev xw:=0x820820820820820820820820820
abbrev xx:=0x3412024833041c54463872484c9
abbrev xy:=0x2011822433442c53864874084c9
abbrev xz:=0x2010c24831442053c62472084c9
abbrev ya:=0x1c11822433042c53864474084c9
abbrev yb:=0x181242983184185946ac7b88909
abbrev yc:=0x41642b03644605ac6947a48909
abbrev yd:=0x229249638e3924965965965963
abbrev ye:=0x20820820820820820820820820
abbrev yf:=6922240
abbrev yg:=3170312
abbrev yh:=1204256
abbrev yi:=7518056448
abbrev yj:=6577491991
abbrev yk:=6443008022
abbrev yl:=2148306963
abbrev ym:=2148274195
abbrev yn:=2147520531
abbrev yo:=13107250
abbrev yp:=12779568
abbrev yq:=1192386560
abbrev yr:=11448363
abbrev yu:=0x8618a29269a68669269249a6
abbrev yv:=0x820820820820820820820820
abbrev yw:=0x2023032042453462072c83c9
abbrev yx:=0xc2943184245986ac7b88909
abbrev yy:=0xc11033442c53864874084c9
abbrev yz:=0x259248a49249269a29a69a6
abbrev za:=0x218a39a69a19618a59679e7
abbrev zb:=869216256
abbrev zd:=822083633
abbrev ze:=817889328
abbrev zf:=654471207
abbrev zg:=620757029
abbrev zh:=613416996
abbrev zi:=546050055
abbrev zj:=545783814
abbrev zk:=443023386
abbrev zl:=425984000
abbrev zm:=255651855
abbrev zn:=238608398
abbrev zo:=134516741
abbrev zp:=134254595
abbrev zq:=118644768
abbrev zr:=101867552
abbrev zt:=0x1032842c53863c74084c9
abbrev zu:=229432
abbrev zv:=1048575
abbrev zw:=(il,5)
abbrev zx:=(iw,5)
abbrev zy:=(jp,5)
abbrev zz:=(ii,7)
abbrev L0:=(jr,5)
abbrev L3:=(ll,5)
abbrev L8:=(jj,5)
abbrev St:=(gi,7)
abbrev aa0:=(ke,5)
abbrev aa1:=(gq,5)
abbrev aa2:=(ga,5)
abbrev aa3:=(vx,5)
abbrev aa4:=(ut,5)
abbrev aa5:=(te,6)
abbrev aa6:=(s5,5)
abbrev aa7:=(ov,5)
abbrev aa8:=(mm,5)
abbrev aa9:=(ml,6)
abbrev ab0:=(kd,7)
abbrev ab1:=(jh,7)
abbrev ab2:=(gx,5)
abbrev ab3:=(fc,7)
lemma aK {M E z:Nat} {A:Finset Nat}
  (sub:M&&&E=M) (b:Bool)
  (h:X1 (g1 M) (g7 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\X1 (g1 E) (g7 E) b (A.image f) w:=by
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
  . have eq:(f x&&&f y)&&&M=z:=by rw [D2,hfx,hfy,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw [G3,hfx,hfy,Finset.mem_singleton.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
 | true =>
  obtain ⟨x,rfl,hx⟩:=h
  have hz:=Finset.mem_filter.mp hx
  have eq:(E^^^f x)&&&M=z:=by rw [L5 sub,agree x (by simp),Finset.mem_singleton.mp hz.1]
  exact ⟨_,eq,f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Ik {M E z:Nat} {S S':Finset Nat} {b:Bool}
  (sub:M&&&E=M) (h:q1 (g1 M) (g7 M) b S z S')
  (f:Nat->Nat) (agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat) (g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   q1 (g1 E) (g7 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
 have ra:r ⊆ S:=by rw [eq];exact Finset.subset_union_right
 obtain ⟨w,split,hw⟩:=aK sub b hg f (fun x hx=>agree x (eq ▸ Finset.mem_union_left _ hx))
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
 . rw [BS,gz,Finset.image_congr gr]
lemma Zy {M E target:Nat} (sub:M&&&E=M) (zs:List Nat) :
  ∀ nu (S:Finset Nat) (f:Nat->Nat),
   i9 (g1 M) (g7 M) target nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=target/\vs.length=zs.length/\i9 (g1 E) (g7 E) y nu vs (S.image f):=by
 induction zs with
 | nil =>
  intro nu S f tr ok
  change S={target} at tr
  subst S
  exact ⟨f target,[],ok target (by simp),rfl,by simp [i9]⟩
 | cons z zs ih =>
  intro nu S f tr ok
  obtain ⟨S',hb | ⟨hn,hu,rest⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Ik sub hb.1 f ok
    obtain ⟨y,vs,hy,hlen,out⟩:=ih nu S' g hb.2 agree
    exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Ik sub hu f ok
    obtain ⟨y,vs,hy,hlen,out⟩:=ih (nu-1) S' g rest agree
    exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inr ⟨hn,step,out⟩⟩
def C6 (d:Nat):Nat:=2^(36+d)-1
def F3 (j:Nat):Nat:=i5+jv*j
lemma aJ (d y:Nat) (hy:y&&&c7=i5) :
  ∃ j<2^d,y&&&C6 d=F3 j:=by
 change y&&&(2^36-1)=i5 at hy
 rw [AO] at hy
 change y % jv=i5 at hy
 unfold C6 F3
 rw [AO,Nat.pow_add]
 change ∃ j<2^d,y%(jv*2^d)=i5+jv*j
 have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right jv (2^d))
 have hb:y%(jv*2^d)<jv*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (jv*2^d)
 refine ⟨z/jv,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<jv)).2 (Nat.mul_comm jv (2^d) ▸ hb)
 . have h:z%jv=i5:=hm.trans hy
   rw [← h]
   exact (Nat.mod_add_div z jv).symm
def W7 (d j K:Nat) (U':List Nat):Prop :=
 ∀ y zs,y&&&C6 d=F3 j->zs.length≤K ->
  ¬i9 (g1 (C6 d)) (g7 (C6 d)) y 1 zs U'.toFinset
def Cj (d j K m k:Nat) (U':List Nat):Bool :=
 (m&&&C6 d==m)&&(F3 j&&&m != 0)&&(F3 j&&&m != m) &&
 decide (K≤k+(U'.toFinset.filter (fun w=>i2 m w=AC)).card)
lemma Yx {d j K m k:Nat} {U':List Nat}
  (ok:Cj d j K m k U'=AC) (h:e8 (F3 j) m U' k) :
  W7 d j K U':=by
 simp only [Cj,BJ,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok
 intro y zs hy hl tr
 have hp:y&&&m=F3 j&&&m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (C6 d),sub]
 have inv:∀ x ∈ U'.toFinset,j8 m (k4 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact Or.inl h0
  by_cases h1:x&&&m=m
  . exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
   ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=Ar sub (by rw [hp];exact hn) (by rw [hp];exact hf) zs 1 _ _ tr inv
 rw [hp] at proof
 exact h (L6 proof (by omega) (le_refl 1))
abbrev Ck:=Nat×Nat×Nat
def Zz (d K:Nat) (U':List Nat) (b:Ck):Bool :=
 (b.1&&&C6 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K ≤ b.2.2+(U'.toFinset.filter (fun w=>i2 b.1 w=AC)).card)
def Ij (d K:Nat) (U':List Nat) (L:List Ck):Bool :=
 L.all (Zz d K U') &&
  (AF (2^d)).all (fun j=>L.any (fun b=>F3 j&&&b.1==b.2.1))
lemma Hq {d K:Nat} {U':List Nat} {L:List Ck}
  (ok:Ij d K U' L=AC)
  (proofs:∀ b ∈ L,e8 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AF (2^d),W7 d j K U':=by
 simp only [Ij,BJ,List.all_eq_true,List.any_eq_true,beq_iff_eq] at ok
 intro j hj
 obtain ⟨b,hb,eq⟩:=ok.2 j hj
 apply Yx (m:=b.1) (k:=b.2.2)
 . unfold Cj
   rw [eq]
   exact ok.1 b hb
 . have masked:b.2.1&&&b.1=F3 j&&&b.1:=by rw [← eq,Nat.and_assoc,Nat.and_self]
   simpa only [e8,masked] using proofs b hb
lemma Zn (a d K:Nat) (U':List Nat) (f:Nat->Nat)
  (sub:c7&&&C6 d=c7)
  (ok:(B a).all (fun w=>f (w&&&c7)&&&c7==w&&&c7)=AC)
  (eq:(k4 c7 (B a)).image f=U'.toFinset)
  (all:∀ j ∈ AF (2^d),W7 d j K U'):b6 c7 (B a) K (B a):=by
 intro zs S hl hs req tr
 have es:S=k4 c7 (B a):=by
  apply Finset.Subset.antisymm hs
  intro x hx
  simp only [k4,BY,BX,List.mem_map] at hx
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
  exact req w hw
 have agree:∀ x ∈ S,f x&&&c7=x:=by
  intro x hx
  have vv:=hs hx
  simp only [k4,BY,BX,List.mem_map] at vv
  obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv
  exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 have h:=o7 tr
 rw [Bh.2.2] at h
 obtain ⟨y,vs,hy,hv,tr'⟩:=Zy sub zs 1 S f h agree
 obtain ⟨j,hj,out⟩:=aJ d y hy
 rw [es,eq] at tr'
 exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
def Cs:Nat->Nat->List (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Cs n (p/4096)
def Di (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=m8 (Cs 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (M7 M A).all (fun w=>(M7 M' A').contains (f w))
lemma qb (code:Nat) {M M' T T' k:Nat} {A A':List Nat}
  (ok:Di code M M' T T' A A'=AC)
  (h:e8 T' M' A' k):e8 T M A k:=by
 unfold Di at ok
 dsimp only at ok
 simp only [BJ,beq_iff_eq,List.all_eq_true,BF] at ok
 obtain ⟨⟨hm,ht⟩,coverage⟩:=ok
 intro b
 have on:=Av (Cs 64 code) M (T&&&M) k 1 (k4 M A) b
 rw [hm,ht] at on
 apply h
 apply I3 on
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact U6.mp (coverage x (U6.mpr hx))
lemma a9 (code:Nat) {M M' T T' k:Nat} {A A':List Nat}
 (p:e8 T' M' A' k) (ok:Di code M M' T T' A A'=AC:=by decide +kernel):e8 T M A k:=qb code ok p
lemma g4 {M T k:Nat} {A:List Nat} (pairs:Nat)
 (h:J4 T M T (M^^^T) pairs 0 0 k [] (m5 M T [] A) A=AC:=by decide +kernel)
 (hd:(q3 pairs 0 0 k [] M (m5 M T [] A)).all
 (fun s=>!f7 M T (M^^^T) pairs 0 k AC s.ls s.pz s.ws)=AC:=by decide +kernel):e8 T M A k :=
 Jg h b7 hd
lemma o2 {M T k:Nat} {A:List Nat} {ds:List (Nat×Nat)} (pairs gd bi:Nat)
 (hs:∀ p ∈ ds,e8 T p.1 A (p.2-1))
 (h:J4 T M T (M^^^T) pairs gd bi k ds (m5 M T ds A) A=AC:=by decide +kernel)
 (hd:(q3 pairs gd bi k [] M (m5 M T ds A)).all
 (fun s=>!f7 M T (M^^^T) pairs gd k AC s.ls s.pz s.ws)=AC:=by decide +kernel):e8 T M A k :=
 Jg h hs hd
lemma Jh (a d K:Nat) (U':List Nat) (f:Nat->Nat)
 (all:∀ j ∈ AF (2^d),W7 d j K U')
 (sub:c7&&&C6 d=c7:=by decide +kernel)
 (ok:(B a).all (fun w=>f (w&&&c7)&&&c7==w&&&c7)=AC:=by decide +kernel)
 (eq:(k4 c7 (B a)).image f=U'.toFinset:=by decide +kernel):b6 c7 (B a) K (B a) :=
 Zn a d K U' f sub ok eq all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F1:e8 84 511 [7,56,73,146] 7:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:e8 86 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma x9:e8 29 511 [7,56,73,146] 4:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H7:e8 28 511 [7,56,73,146] 4:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K0:e8 12 511 [7,56,73,146] 4:=g4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zY:e8 229 511 [7,56,73,146] 7:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zZ:e8 350 511 [7,56,73,146] 7:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ah:e8 334 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:e8 271 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2:e8 2366 4095 [15,240,273,546,1092] 9:=o2 (ds:=[(3003,8),(3549,7),(3822,6)]) ez 133152 145569 (F (a9 0xc31041451c62072482c9 zZ) (F (a9 0x820c31041851c62072882c9 Ah) (F (a9 0x410820c31441851c62472882c9 gL) b7)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3:e8 267 511 [7,56,73,146] 7:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v5:e8 46 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v6:e8 37 511 [7,56,73,146] 4:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma S3:e8 14 511 [7,56,73,146] 3:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma S4:e8 13 511 [7,56,73,146] 3:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:e8 924 ld [15,240,3840,4369,8738,lf] 9:=o2 (ds:=[aa5,(th,5),(uu,5),(tg,5),(so,5),aa3,(tc,4),(ut,4),(s8,4)]) iq kk 10579883748116771 (F (a9 fs v5) (F (a9 re v6) (F (a9 rf v6) (F (a9 im H7) (F (a9 fw x9) (F (a9 fv K0) (F (a9 fp S3) (F (a9 ie S3) (F (a9 gk S4) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C7:e8 342 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E2:e8 285 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4:e8 358 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:e8 302 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:e8 39 511 [7,56,73,146] 3:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:e8 45 511 [7,56,73,146] 2:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:e8 47 511 [7,56,73,146] 2:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:e8 2477 ld [15,240,3840,4369,8738,lf] 9:=o2 (ds:=[(th,6),(uu,6),(so,6),aa4,(s8,5),aa3,(te,4),(tg,3),(tc,3)]) eo kk 10865756771334371 (F (a9 0x410c31441c63473083c9 v5) (F (a9 gn v5) (F (a9 fw v5) (F (a9 na v6) (F (a9 0x2012822c31041851c63073883c9 v6) (F (a9 fv v6) (F (a9 fs Kg) (F (a9 im gN) (F (a9 fp gO) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v7:e8 102 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N3:e8 103 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:e8 100 511 [7,56,73,146] 5:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:e8 6317 ld [15,240,3840,4369,8738,lf] 9:=o2 (ds:=[(so,7),aa5,(uu,6),(tc,6),(s8,6),aa4,aa3]) eo uv 2513152391394 (F (a9 fw v7) (F (a9 fs N3) (F (a9 gn v5) (F (a9 fp N3) (F (a9 gk Kh) (F (a9 na v6) (F (a9 fv v6) b7)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma S5:e8 110 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5:e8 101 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:e8 119 511 [7,56,73,146] 4:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:e8 6844 ld [15,240,3840,4369,8738,lf] 9:=o2 (ds:=[(tg,7),(tc,7),aa5,(uu,6),(ut,6),(s8,6),(so,5)]) eu uv 2512078649506 (F (a9 0x2012422c32042452063073483c9 v7) (F (a9 fp v7) (F (a9 fs S5) (F (a9 gn v5) (F (a9 ie v5) (F (a9 gk Y5) (F (a9 fw gR) b7)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:e8 280222 zv [31,992,31744,33825,67650,135300,270600] 11:=o2 (ds:=[(777975,10),(913275,10),(980925,10),(845600,7),(947072,7),(820025,6),(852826,6),(642067,6),(844825,6),(878618,6),(946204,6),(710304,6),(879424,6),(623219,5),(642656,5),(744128,5)]) en wp 47788410687469681347560347745 (F (a9 0x810821043052862c738838928a2cb44d3ce40f4d0 gP) (F (a9 0xc10c20c31043452862c738828a2cb48d3ce40f4d0 gQ) (F (a9 0x34130228338438528634738838a38c48d44e3cf4d0 gS) (F (a9 0x3412823832041452464873c84c9 v7) (F (a9 0x2011c22433443053864874484c9 v7) (F (a9 0xc10c21032041452464873c84c9 Y5) (F (a9 0xc11032041852464874084c9 N3) (F (a9 zt v5) (F (a9 0x3412823833453464873c84c9 S5) (F (a9 yy N3) (F (a9 0xc10821033443053864874484c9 N3) (F (a9 0x1411c22432843053863c74484c9 v5) (F (a9 xy Kh) (F (a9 0x411031841452464073c84c9 v6) (F (a9 0x2812c23831441852463c74084c9 v6) (F (a9 ya v6) b7))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma S6:e8 485 511 [7,56,73,146] 4:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:e8 374 511 [7,56,73,146] 5:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:e8 94 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6:e8 85 511 [7,56,73,146] 5:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:e8 13740 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,8),(tg,7),(ut,7),(s8,7),(uu,6),(tc,6),(so,6),(vx,6)]) eu 142971416741920 160842843568354 (F (a9 0x1413431041453061c73083c9 zY) (F (a9 yw v7) (F (a9 ie o6) (F (a9 lw o6) (F (a9 gn S5) (F (a9 fp Dt) (F (a9 pt S5) (F (a9 fv Y6) b7))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:e8 118 511 [7,56,73,146] 4:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:e8 5806 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(s8,8),(te,7),(tg,7),(tc,7),(so,7),(th,5)]) eu ek 40324970722 (F (a9 gk F1) (F (a9 fs v7) (F (a9 im o6) (F (a9 fp o6) (F (a9 fw o6) (F (a9 jc gU) b7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:e8 87 511 [7,56,73,146] 4:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y7:e8 303 511 [7,56,73,146] 4:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gX:e8 5786 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(tc,8),(tg,7),(th,6),aa5,(so,6),(s8,6),(uu,5),aa4,aa3]) eo kk 10579883748116706 (F (a9 fp F1) (F (a9 im o6) (F (a9 jc S5) (F (a9 0x1011821c31041c51c63073883c9 Y5) (F (a9 fw Y6) (F (a9 gk Y6) (F (a9 gn v6) (F (a9 ie x9) (F (a9 fv H7) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gY:e8 6060 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,7),(te,7),(tg,7),(s8,7),(uu,6),(tc,6),(so,6),aa4,aa3]) eu kk 10579815028373731 (F (a9 re v7) (F (a9 fs v7) (F (a9 yw o6) (F (a9 lw o6) (F (a9 gn v5) (F (a9 fp Dt) (F (a9 fw Dt) (F (a9 na x9) (F (a9 fv x9) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gZ:e8 5771 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(so,8),(s8,8),(th,6),aa5,(tc,6),(uu,5),(tg,5),aa4,aa3]) eo kk 10579884821858466 (F (a9 fw F1) (F (a9 gk F1) (F (a9 jc N3) (F (a9 fs Y5) (F (a9 fp Y6) (F (a9 gn v6) (F (a9 im gW) (F (a9 ie x9) (F (a9 fv H7) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC:e8 4716 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,8),(tg,8),(te,7),(uu,5),(so,5),(s8,5)]) iq ek 40359049378 (F (a9 jc F1) (F (a9 im F1) (F (a9 fs o6) (F (a9 rf x9) (F (a9 pt H7) (F (a9 lw K0) b7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:e8 33623 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,8),(tc,8),(ut,8),(so,8)]) eu 8521760 9054370 (F (a9 jc Y3) (F (a9 fp Y3) (F (a9 ie Y3) (F (a9 0x2011023032441453462c73c9 Y3) b7))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hH:e8 4712 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,8),(te,8),(tg,8),(uu,5),aa4,(so,5),(s8,5)]) sr uv 2582979684514 (F (a9 jc F1) (F (a9 fs F1) (F (a9 im F1) (F (a9 gn H7) (F (a9 ie K0) (F (a9 pt H7) (F (a9 lw K0) b7)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:e8 287 511 [7,56,73,146] 5:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI:e8 34749 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(tg,7),(ut,7),(s8,7),(vx,7),(uu,6),(tc,6),(so,6),(th,5),(te,5)]) iq kk 10579815028373731 (F (a9 im E2) (F (a9 na E2) (F (a9 gk E2) (F (a9 fv E2) (F (a9 gn Kf) (F (a9 fp Kk) (F (a9 fw Kk) (F (a9 re Y7) (F (a9 fs Y7) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hJ:e8 39630 ld [15,240,3840,4369,8738,lf] 10:=o2 (ds:=[(th,6),aa5,(tg,6),(tc,6),(so,6),(s8,6),(vx,6),(uu,5),aa4]) eo kk 10579815028640036 (F (a9 jc Y4) (F (a9 fs Ki) (F (a9 im Ki) (F (a9 fp Y4) (F (a9 0x2012422c31041451c63073483c9 Y4) (F (a9 gk Y4) (F (a9 fv Kf) (F (a9 rf Y7) (F (a9 ie Y7) b7)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hM:e8 1946 ld [15,240,3840,4369,8738,lf] 9:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hO:e8 926 ld [15,240,3840,4369,8738,lf] 9:=o2 (ds:=[(th,6),aa5,(tg,5),(so,5),aa3,(tc,4),(s8,4)]) eo uv 2582962653411 (F (a9 jc v5) (F (a9 fs v5) (F (a9 0x410c32442052c63473083c9 x9) (F (a9 fw x9) (F (a9 fv K0) (F (a9 fp S3) (F (a9 gk S4) b7)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hQ:e8 909 ld [15,240,3840,4369,8738,lf] 8:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hV:e8 401717 zv [15,240,3840,61440,69905,139810,279620] 11:=o2 (ds:=[(987135,10),(1044735,10),(1048335,10),(1048560,9),(917742,6),(974862,6),(721083,5),(852189,5),(723723,5),(855309,5),(723888,5),(855504,5),(921312,5),(905424,5),(908544,5),(978432,5),(975072,4),(768768,4)]) km 164834820905867543762872899340320 200891180389144890161990833150049 (F (a9 0x4114224344424518628748828940c44d48e40f4d0 hM) (F (a9 0x4114234344434518638748838934a30b40c44d48e3cf4d0 hO) (F (a9 0x4124234344434528638748824930b40c44d40e3cf4d0 gM) (F (a9 0x14124234344418528638748838938a30b40c48d40e3cf4d0 hQ) (F (a9 0x411424434441854864474c9 v5) (F (a9 0x413424434443854864473c84c9 v5) (F (a9 0x1414431041454061c74084c9 x9) (F (a9 0x811824834844064874c9 x9) (F (a9 0x412424432442054062472c84c9 H7) (F (a9 0x812824834842054064872c84c9 x9) (F (a9 0x1412424431042054061c72c84c9 x9) (F (a9 0x1812824831042054061c72c84c9 H7) (F (a9 0x1412424431842854861c72c84c9 v6) (F (a9 0x1813824831043054061c73c84c9 K0) (F (a9 0x2813824832043054062c73c84c9 K0) (F (a9 0x3412424433842854863c72c84c9 v6) (F (a9 0x1413424431843854861c73c84c9 Kg) (F (a9 0x2413424432043054062c73c84c9 S3) b7))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:e8 229 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:e8 267 511 [7,56,73,146] 6:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N4:e8 84 511 [7,56,73,146] 6:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:e8 350 511 [7,56,73,146] 6:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ix:e8 1810 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:e8 3038 4095 [15,240,273,546,1092] 7:=g4 vo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M9:e8 790 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iy:e8 2237 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma X4:e8 2957 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:e8 2494 4095 [15,240,273,546,1092] 7:=g4 ms
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N0:e8 889 ld [15,240,3840,4369,8738,lf] 8:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma S2:e8 837 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dg:e8 3021 4095 [15,240,273,546,1092] 7:=g4 ms
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma X5:e8 2972 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:e8 856 ld [15,240,3840,4369,8738,lf] 8:=g4 sr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jb:e8 2478 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma X6:e8 857 ld [15,240,3840,4369,8738,lf] 8:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jc:e8 2477 4095 [15,240,273,546,1092] 7:=g4 ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jd:e8 4715 ld [15,240,3840,4369,8738,lf] 8:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:e8 854 4095 [15,240,273,546,1092] 7:=g4 gj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:e8 854 ld [15,240,3840,4369,8738,lf] 6:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:e8 855 ld [15,240,3840,4369,8738,lf] 6:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u4:e8 11 511 [7,56,73,146] 3:=g4 it
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma X7:e8 10 511 [7,56,73,146] 2:=g4 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:e8 13678 zv [31,992,31744,33825,67650,135300,270600] 9:=o2 (ds:=[(777975,7),(913275,7),(980925,7),(1014750,7),(623219,4),(721622,4),(820025,4),(918428,4),(709653,4),(743446,4),(844825,4),(878618,4),(642656,4),(710304,4),(879424,4),(947072,4),(688821,3),(642067,3),(744128,3)]) en 10549428537975522800823865557780512 12527445131256052147179330927732898 (F (a9 0x1042852c63073882c930a38b30c3cd40e44f4d0 cH) (F (a9 0x2010c23434841452062873c828948a2cb40c48d40e4d0 Dh) (F (a9 0x3410c22034842853463473c830930a3cb44c38d3ce4d0 Dh) (F (a9 0xc11043452c630738830a38b30c48d40e44f4d0 Dh) (F (a9 0x1814031441853c62472484c9 u4) (F (a9 0x410821031841c52464074484c9 u4) (F (a9 xz u4) (F (a9 0xc10821032041c52464874484c9 u4) (F (a9 0x3010824432843053c63873084c9 u4) (F (a9 0x811033042c53864474084c9 u4) (F (a9 0x3410c24832843453c63873484c9 u4) (F (a9 yy u4) (F (a9 0x1411822432842c53863c74084c9 u4) (F (a9 0x2811423c33041c54463872484c9 u4) (F (a9 xy u4) (F (a9 xx u4) (F (a9 0x821031441c52463c74484c9 X7) (F (a9 zt X7) (F (a9 ya X7) b7)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:e8 859 ld [15,240,3840,4369,8738,lf] 7:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:e8 310 ld [15,240,3840,4369,8738,lf] 6:=g4 sr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:e8 315 ld [15,240,3840,4369,8738,lf] 6:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:e8 363 ld [15,240,3840,4369,8738,lf] 6:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:e8 31 511 [7,56,73,146] 2:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Je:e8 15 511 [7,56,73,146] 1:=g4 gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:e8 276836 zv [31,992,31744,33825,67650,135300,270600] 9:=o2 (ds:=[(1014750,8),(777975,7),(913275,7),(980925,7),(946204,5),(820025,4),(852826,4),(918428,4),(743446,4),(878618,4),(642656,4),(744128,4),(710304,3),(879424,3),(845600,2),(947072,2)]) km wp 49045698262235378558899464353 (F (a9 0x3412020c34843051c64874482c948a2cb40c38d48e4d0 cJ) (F (a9 0x1c11821432443052c62873882c928a38b30c44d40e3cf4d0 cK) (F (a9 0x2013420c34841852c63474082c928a2cb3cc3cd38e4d0 cL) (F (a9 0x2013420c34841c530648744830928a30b3cc38e44f4d0 cM) (F (a9 0x3410c24833044854463874884c9 x9) (F (a9 xz S4) (F (a9 0x2010c24831841854062472484c9 S4) (F (a9 0xc12024834841c54461c72484c9 S3) (F (a9 0x3010824432c44454063874484c9 u4) (F (a9 0x3410c24832c42c54063872c84c9 S4) (F (a9 0x1811422432c42853864073c84c9 u4) (F (a9 0x2c11824033041c54463872484c9 u4) (F (a9 0x1c11422433042853864473c84c9 X7) (F (a9 0x2013424831842c54062473884c9 cN) (F (a9 0x2013424831442853c62473884c9 Je) (F (a9 xx Je) b7))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:e8 63642 ld [15,240,3840,4369,8738,lf] 7:=g4 eo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jf:e8 63643 ld [15,240,3840,4369,8738,lf] 7:=g4 iq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:e8 63677 ld [15,240,3840,4369,8738,lf] 7:=g4 sr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:e8 1042320 zv [31,992,31744,33825,67650,135300,270600] 9:=o2 (ds:=[(777975,8),(913275,8),(980925,8),(1014750,8),(688821,5),(721622,5),(642067,5),(709653,5),(642656,5)]) km kk 10293942004619361 (F (a9 0x1411c21832442853062c73883092ca38b38c3cd44e40f4d0 cP) (F (a9 0x3412020c34842853473c82c934a2cb40c38d40f4d0 Jf) (F (a9 0x2011421c324434528630738824938b34c48d3ce44f4d0 cQ) (F (a9 0x2011c21832443453062c73882492ca38b34c48d44e40f4d0 Jf) (F (a9 0x1c10824431441c53c62474c9 S6) (F (a9 0x1c10824431844454062474484c9 S6) (F (a9 0x2812823c32c42854063872884c9 S6) (F (a9 0x2812823c33043c54463873c84c9 S6) (F (a9 0x2811423c32c41854063872484c9 S6) b7)))))))))
abbrev bU:List Nat:=[137439211520,274894422016,550812778496,1167157362688,et,ey,ev,em,el,ek]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:b6 c7 (B 4092) 14 (B 4092):=Jh 4092 5 14 bU (fun w:Nat=>if w=ig then 137439211520 else if w=fd then 274894422016 else if w=fb then 550812778496 else if w=ep then 1167157362688 else w) (Hq (L:=[(481043259418,206164795400,9),(756501590051,618525761568,9),(1358283608113,1186484912160,9),(1333587451930,231928307720,9),(1031388672035,412367331360,10),(1031388672035,274928377888,10),(1031507976234,824669511720,10),(1031746584632,550030737448,10),(1876145811475,87291928576,10),(1900137320489,696875352104,10),(2034314510374,1099613339680,10),(1876145811475,1324242509824,10),(1900137320489,147119538216,10),(2033223729189,1994023501856,10),(2049585446964,1666788098080,10),(2178298331180,8660336680,11),(1622434279463,1512903434272,11)]) (by decide +kernel) (F (a9 0x3c14023439445455864c798894954a40b90c Y2) (F (a9 0x7416426039c444534630794834964a74b90c Y2) (F (a9 0x8c1882783a0444540630794840944a8cb90c Y2) (F (a9 0x3c14023439448458867c7a0894984a40b90c Y2) (F (a9 0x4413423039445c54c648798874964a60b9cc4cd44f910 gZ) (F (a9 0x5c17424431444c564634774848960a30b5cc98d9ce94f910 hC) (F (a9 0x7415c24431446c55463c75486494ca34b5cc9cd98e94f910 Kj) (F (a9 0x6c13c25437454465c744870940a58b74c9cd94e98f910 gY) (F (a9 0x70140288310460530678770864934a7cb40c9cd94ea0f910 hE) (F (a9 0x6c13c28437454468c744860930a78b6cc9cd94ea0f910 Kj) (F (a9 0x8c17425c31448056865075c87c964a4cb74ca0d9ce98f910 hH) (F (a9 0x4013023439448857867c7a0870960a64b9cc88d40e88f910 hI) (F (a9 0x3c18426c34458c67478c830978a60b3cc94da0e9cf910 gX) (F (a9 0x7416026839c45c54865079888c978a80ba0c48d74e68f910 hJ) (F (a9 0x7417026839c48c5886807a085c958a50b98c88d8ce68f910 gV) (F (a9 0x3813c24439445055465c79886896ca74b9cc80d84e8cfa10451952553914 hV) (F (a9 0x3013423834449454864c75085c998a78b7cc80d8cea0f8108d1a12914 gT) b7))))))))))))))))))
abbrev bV:List Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,140754940920848,281509881841696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:b6 c7 (B 4095) 14 (B 4095):=Jh 4095 13 14 bV (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=ig then 549756071936 else if w=fd then 1099528142848 else if w=fb then 2200080220160 else if w=ep then 4465692246016 else if w=et then 8797183807553 else if w=ey then 17594367615106 else if w=ev then 35188735230212 else if w=em then 70377470460424 else if w=el then 140754940920848 else if w=ek then 281509881841696 else w) (Hq (L:=[(ta,8933531976200,6),(ta,9070970929672,6),(ta,9002251452936,6),(ta,9139690406408,6),(79920751480841,79714593013768,6),(79920751480841,79852031967240,6),(88716844507146,70987219476488,6),(352599635296296,70437463785512,6),(28793511084035,17729675329536,6),(28793511084035,17798394806272,6),(83778705817609,78383153160,6),(81982486777856,73117540024320,6),(90778596581376,72567800995840,6),(53532472401926,35390530543616,6),(294910708154401,285942816440352,6),(27144193323011,26525718028288,6),(176677774770196,140943646867456,6),(89266602901514,18691699769352,6),(55181840482310,35321911705600,6),(356490875502632,4475355922472,6),(355211656822784,283674002063360,6),(352737074252288,70987219601920,6),(428930599223296,283760167747584,6),(81982486777856,70918516768768,6),(151939048275985,9002536665088,6),(355211656822784,284773513691136,6),(97512937533451,96757023252488,7),(302434996453376,282574521892864,6),(83778705817609,8874476175368,6),(29205827956736,618525630464,6),(321302208446500,39582418599968,6),(370329260305024,88854283561472,7),(427005648571392,285958922569728,6),(422968379506736,206158626848,6),(101785356251136,87970593906688,7),(357040631480360,351921030430760,7),(212411908882456,140943653077000,6),(89404041855616,17867066049024,6),(159223027672192,141012366336000,6),(292951682975841,2336478988320,7),(167881681743891,150289495695360,7),(84191022714880,9355512512512,6),(57799522410496,21990232580096,6),(321714525454336,285941742845952,6),(305770029645824,285873056776192,6),(154156039929873,140961900396544,6),(493337123717176,755914440744,7),(357040631480360,352470786244648,7),(338169192669184,1099613495296,8),(359102886871040,7155415646208,7),(84465900622400,834297397760,7),(359652653006848,358518102163456,7),(230004095451162,159635350749192,7),(296010228432929,295838421090336,7),(112781747601408,4956459384832,7),(176815213724928,35459250077696,6),(65489780633600,8796211535872,8),(124450976038926,52776561278984,7),(54631985602566,54082229264384,7),(357452958662656,285950334730240,6),(115105123586061,79920751460360,7),(333261101596672,281476135387136,8),(99574706384896,73186293063680,7),(91465793929226,3298570534920,7),(390945853063168,2199093657600,8),(54631985602566,52982717636608,7),(58349279772672,58274117320704,6),(66596689178624,43981538877440,7),(297110285058081,294738926239776,7),(225220568913472,141314087780864,8),(58349279772672,57174605692928,6),(493886893981752,282780653060136,7),(49139794595845,44737453113344,7),(229454332928026,141493402673160,7),(304257630871586,4535485603872,7),(226045209186304,576605716480,8),(227145133690880,70395873001472,8),(29205827956736,68769816576,6),(312505041682467,303672441438240,7),(229591771883136,211106232607232,7),(366525003598400,1109177403904,8),(185473867796501,44736379437056,7),(101373039345675,26397942743048,7),(29343266910211,27144243650560,7),(85977880068105,2346142662664,7),(199653708095488,4415231713280,8),(250924874334236,175947630247944,7),(120066887909389,147105775624,8),(252024393302044,35210149232648,8),(336106970832934,17592187248672,8),(27144193323011,8933531983872,6),(80195629388361,79920751444488,7),(445012299161650,145152714940448,8),(172437568304320,293131591680,8),(262883631169536,27203207168,9),(265738224525342,140737495785480,9),(208038558171159,208032114933760,9)]) (by decide +kernel) (F (a9 yx o6) (F (a9 yb o6) (F (a9 yx C7) (F (a9 yb C7) (F (a9 0x3c10c2b833043c5ac69c7948909 v7) (F (a9 0xc10c29433c43059c6b87ac8909 Kl) (F (a9 0x3c10c2b83344345b069c7948909 Ah) (F (a9 0xc13c2b83144445c069479c8909 E2) (F (a9 yc o6) (F (a9 yc C7) (F (a9 0x8410c2b83784845ac6a87948909 Km) (F (a9 0x6c1602a433c43059c6b87ac8909 v7) (F (a9 0x6c1642a433c43459c6b87b08909 o6) (F (a9 0x81382b43384345b069479c8909 C7) (F (a9 0x8c1142c037848c5ac6a87948909 Ah) (F (a9 0x41342b03344305ac69479c8909 v7) (F (a9 0x101402bc3bc4385b469479c8909 C7) (F (a9 0x4c1542a03544545946b07b88909 o6) (F (a9 0x81682b43684645b06947a48909 o6) (F (a9 0x8418c2a83145946b87c08909 E2) (F (a9 0x7415c2c036c4545b86a47a08909 N4) (F (a9 0x3c1242b834442c5c069c7988909 Kn) (F (a9 0x741702a438c4885a86c07bc8909 C7) (F (a9 0x3c13029c36c4605a46b87ac8909 N4) (F (a9 0x602ac3104705bc6947a48909 C7) (F (a9 0x5c1542a037446c5a46c07b88909 v7) (F (a9 0x410c20c39443453c63079c8b09b8aacb90c Ix) (F (a9 0x5c14c2a03744645a46c07b08909 N4) (F (a9 0x781782ac3844845b86a87948909 E2) (F (a9 0x3413029c3644605a46b07ac8909 E2) (F (a9 0x801082b438c4145c06a87948909 N4) (F (a9 0x1c12422c39843453c64479c8b09b8ac0b90c cE) (F (a9 0x8c12c2c03884285bc6a87988909 Ah) (F (a9 0x1411029434444059c6c07bc8909 E2) (F (a9 0x7c1842783a843453c63079c8b09b8aacb90c M9) (F (a9 0xc13c2843b841454468c7c089499caa8b90c Iy) (F (a9 0x1010c2943584545a06bc7b88909 Kn) (F (a9 0x1c12429834c4545a06b07b88909 o6) (F (a9 0x281402bc31c4345b069879c8909 o6) (F (a9 0x7411422c3c04605746ac8a4994a98b90c M9) (F (a9 0x4013023439c4406307948bc9acab0b90c X4) (F (a9 0x301782ac33c4845b869c7a88909 o6) (F (a9 0x7c1342b03804385b46a879c8909 o6) (F (a9 0x8c1442c03804385b46a879c8909 C7) (F (a9 0x8c1742c037c4645b06a87a48909 N4) (F (a9 0x101882bc3104785ac6947a88909 C7) (F (a9 0x1411020c39444454063c79c8c09bcab8b90c Iy) (F (a9 0x3c10c2843b844458c7c089c994aa8b90c Iz) (F (a9 0x5014c25c3a043853464479c868964a74ba4cb4db0ec0f910 N0) (F (a9 0x3c18426c3b844458c6747c089c9a8aa4b90c Ix) (F (a9 0x2413c2843b84185306787ac89899caa8b90c S2) (F (a9 0x8416c2543b848c57465c7c08a89a4aa0b90c X4) (F (a9 0x5814c2543a044c6a07948bc9b0ab8b90c Dg) (F (a9 0x8c15c2143c047854868c7ac8a89a0a94b90c X5) (F (a9 0x801382683b448453c66c7b88a899caa4b90c M9) (F (a9 0x201382b43284405bc69879c8909 o6) (F (a9 0x601302483ac4685386507b4864934a4cbb0ca4d9cea0f910 N0) (F (a9 0x5014c2543a045454c6a07948b49b0ab8b90c S2) (F (a9 0x501082383b444c5386347b08a0994a9cb90c Dg) (F (a9 0x8c1842a835c4545a06c07b88909 C7) (F (a9 0x3c13023839c49c53c6387948b89acab4b90c X5) (F (a9 0x7415c28c3c04605486787ac868950a80bb4ca4da0ea8f910 Ja) (F (a9 0x6c1642603a443c53463079c8b89b0aacb90c Jb) (F (a9 0x6c15420c3b846454c6547b08a49a0a94b90c M9) (F (a9 0x6816c2743a443853c64479c850954a5cba0cb4db8ec0f910 X6) (F (a9 0x81382503b443853464c7b089499caa0b90c Jb) (F (a9 0x5014c2a038047c5a86b47b08909 Kl) (F (a9 0x3013823439c47858067c7a88ac9b4ab0b90c M9) (F (a9 0x781782603ac48c5747c08a8994aa4b90c Jc) (F (a9 0x401882283bc43c5846247b8830978a78bacc9cda8e98f910 Jd) (F (a9 0x801502b437c44c5b06a87a08909 v7) (F (a9 0x5c1542583a04145a06a07948c09b8abcb90c Iz) (F (a9 0x301302783ac4385786807b489c994aa8b90c X5) (F (a9 0x4013c23439c49c63c7948bc9b8ab0b90c Jc) (F (a9 0x1418c2443c048c57c6347b08949a8a9cb90c S2) (F (a9 0x4013c23039c4885846787a8858954a48ba0cbcdb8eacf910 N0) (F (a9 0x8416c23c3b84885706407bc878960a30bacca8da4e9cf910 N0) (F (a9 0x641342b03604305ac6a479c8909 Km) (F (a9 0x8c17c2783a841457c68c7948c09b0aacb90c X5) (F (a9 0x3c14023439c42452861c7988b89bcab0b90c M9) (F (a9 0x5414825c3a042451862c798884978a8cba8cb8dacec0f910 X6) (F (a9 0x3813024039c4405386407948b49acabcb90c X4) (F (a9 0x7817c2843a847857c6a87948ac9b0ab8b90c S2) (F (a9 0x341643b04305346607ac89c994aa4b90c Dg) (F (a9 0x602783ac4ac56c6847b88949a4aa8b90c cG) (F (a9 0x8818027c3a844053863479c858950a4cba0cbcdb4eb0f910 N0) (F (a9 0x881802843a84846a87948bc9b4ab8b90c S2) (F (a9 0xc10c2944545486507a0884978a80ba8cb8daceb4f910 X6) (F (a9 0x501802b44545846b47b8858988a54bbcca0da8e94f910 N0) (F (a9 0x3414c3b043854c6507b484494ca5cbc0c9cd94ea0f910 X6) (F (a9 0x9433043459c6ac7b08909 N4) (F (a9 0xc13c2243b84b85306ac89499ca98b90c X4) (F (a9 0x881402103bc48c5446447c087c934a40bb0ca8d9ce94f910 Jd) (F (a9 0x2811821c39844053063479c888978a7cba8cbcdaceb0f910 Ja) (F (a9 0x481502543584a056066876c8709a4a78b80c84d88ea8fad0b51b92bd3914 cI) (F (a9 0x410820c31049453463873c84099ca4cb50c54d58ea0fb10b51b92bd3914 cO) (F (a9 0x1049454864c7508589a0a78b7cc80d88ea8fad0b11b52bd3914 cR) b7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma h6:c5.all (fun x=>(Nat.land x c7==x)&&(x != 0)&&(x != c7))=AC:=by decide +kernel
lemma h8:c5.Nodup:=by decide +kernel
abbrev Wb:List (ℕ×ℕ):=[]
abbrev Wc:=[(sn,5)]
abbrev Wd:=[(pu,5),aa1,(sh,7),(si,7),aa7,(ui,5)]
abbrev Uq:List (ℕ×ℕ):=[]
abbrev Ur:List (ℕ×ℕ):=[]
abbrev Us:=[(nr,7),ab1,(sf,7),(kg,7),zz,zy]
abbrev Ut:List (ℕ×ℕ):=[]
abbrev Uu:=[zz,(nq,5),ab0]
abbrev Uv:List (ℕ×ℕ):=[]
abbrev Uw:=cx
abbrev Ux:=cx
abbrev Uy:=[zz,ab0,(pg,5),aa8]
abbrev Uz:=[(ou,7),aa7,aa1]
abbrev Va:=[(we,9)]
abbrev Vb:=[aa1]
abbrev Vc:=[(ly,8)]
abbrev Vd:=[(vd,9)]
abbrev Ve:List (ℕ×ℕ):=[]
abbrev Vf:=[(mr,4)]
abbrev Vg:=[(nf,6)]
abbrev Vh:=[(vd,9)]
abbrev Vi:List (ℕ×ℕ):=[]
abbrev Vj:=[zz,aa8,L8,(yp,5),aa0,(wf,5),(zu,5),zw]
abbrev Vk:=[(ln,9)]
abbrev Vl:=[(ly,8)]
abbrev Vm:=cx
abbrev Vn:=[(ln,9)]
abbrev Vo:List (ℕ×ℕ):=[]
abbrev Vp:List (ℕ×ℕ):=[]
abbrev Vq:=[(ft,6),(rd,6),(ug,6),(my,6)]
abbrev Vr:=[zw,(pg,5),(pu,5),(sq,5),aa6,(mg,8)]
abbrev Vs:=[(vn,9)]
abbrev Vt:=[aa2,(gm,5)]
abbrev Vu:=[(lm,8)]
abbrev Vv:=[(xd,9)]
abbrev Vw:=[(gm,5),ab3,zx]
abbrev Vx:=[(ib,9)]
abbrev Kq:=[(fg,10)]
abbrev Kr:List (ℕ×ℕ):=[]
abbrev Ks:=[(mq,4),(va,4)]
abbrev Kt:=[(kl,7),(nl,4),(uj,6),(oj,7),L3]
abbrev Ku:=[(je,10)]
abbrev Kv:=[L8,(mq,4),(js,7),(uz,5),(jz,6)]
abbrev Kw:=[ab3,zx,L0,(lm,7),(je,9)]
abbrev Kx:List (ℕ×ℕ):=[]
abbrev Ky:=[aa7,zx]
abbrev Kz:List (ℕ×ℕ):=[]
abbrev La:=[zw]
abbrev Lb:=[zx,(gm,5),St,(lp,7)]
abbrev Lc:=[(ft,7),zy,ab2,(kg,8),(sk,4),(45801971754,9),(iy,9)]
abbrev Ld:=[aa2,zw,(ft,7),St,(kf,9),(fc,8),(iy,9)]
abbrev Le:=[zw,zy,zx]
abbrev Lf:=[(kg,7),ab3,aa2,(iy,9),(lq,9),(ft,8)]
abbrev Lg:=[(gi,8),zy,ab3,(kg,7),(ib,9),(iy,9)]
abbrev Lh:=[(kg,7),ab2,(gm,5),aa2,(sn,5),zx,zy,zw,(jz,6),(uj,6),St,ab3,(ft,7),(tk,5),(oh,6),aa9,(iy,8)]
abbrev Li:List (ℕ×ℕ):=[]
abbrev Lj:=[L8,(11811160075,4),(45067,5),(102425,5),(106522,5),(jq,7)]
abbrev Lk:=[(fc,8),(lm,8),L8,(oc,7),(jy,9)]
abbrev Ll:=[(fo,11)]
abbrev Lm:=[aa0,L0,(fh,10),(vn,9),(io,8),(vl,9)]
abbrev Ln:=[(lm,8),zw,St,(kf,9),(vy,8)]
abbrev Lo:=[(kw,11)]
abbrev Lp:=[(ln,9),(gm,5),L3,(kl,7),(ou,7),(uq,4),(zg,4),(sj,9),(sk,5)]
abbrev Lq:=[(pw,11)]
abbrev Lr:=[(io,7),zx,L0,zy,ab1,St,zz,(lk,7)]
abbrev Ls:=[(rj,9)]
abbrev Lt:=[(gi,8)]
abbrev Lu:=[(kf,9)]
abbrev Lv:=[L3,(gm,5),(553783329,4)]
abbrev Lw:=[(gq,4)]
abbrev Lx:=[St,L3,zx,zy,zw,(sj,8),(nf,5)]
abbrev Ly:=[L3,aa0,(lm,7),ab1,zy,zz,L0,(fh,10),zx,(ns,5),(os,5),(io,7),(mw,9),(oy,9),(fo,10),(ip,10)]
abbrev Lz:=[L3,aa8,zy,(pg,5),(ns,5),(kd,8),(np,8),(kl,8),(jh,8),(mi,8),(ii,8),(nq,5),(rm,5),(9699365,5),(12845105,5),(872415284,5),(13631540,5),(zh,5),(zd,5)]
abbrev Ma:=[(jw,12)]
abbrev Mb:List (ℕ×ℕ):=[]
abbrev Mc:=[(kv,6)]
abbrev Md:=[(31146115101,6),(lv,5),(xb,6),(uo,6),(kv,6),(xu,6),(14180155392,6),(pk,7),(30541873180,7)]
abbrev Me:=[L0,(ns,5),ab1,(io,8),(gh,9),(lv,6),(lk,8),(ph,9),(nq,5),(ze,5)]
abbrev Mf:=[zw,(sq,5),(vc,4)]
abbrev Mg:=[(11714560,5),(mr,5),(ul,5),aa1,aa6,ab2,(jk,7),(rd,7)]
abbrev Mh:=[aa7,zx,zw,(sk,4),(sh,7),St,(wk,9),(ki,9),(uq,5)]
abbrev Mi:=[(jx,11)]
abbrev Mj:=[(zg,4),zy,zz,(mj,8),ab1,(kl,7),(mi,7),(rm,5)]
abbrev Mk:=cw
abbrev Ml:=cw
abbrev Mm:=[(kl,7),(pg,5),aa8,L3,(mi,7),(39258685476,5)]
abbrev Mn:=[(uo,6),(kl,7),(lk,7),(io,7),(fo,10),(gh,9),(mi,7),(zh,5),L0,zy,zw,(sq,5),(xb,6),(xu,6),(kv,6),(ki,8),(uk,5),(vq,10),(nx,9)]
abbrev Mo:=[(65431388220,11)]
abbrev Mp:=[(uj,6),(620908544,5)]
abbrev Mq:=[(ul,5),(yf,5),(xc,7),(7987230,7)]
abbrev Mr:=[(wf,5),L0,(lk,8),(oz,10),(sf,7),zz,(nr,7),(io,8),(td,5),(kh,9),(yo,5)]
abbrev Ms:=[(67628433470,12)]
abbrev Mt:=[(my,6),aa2,(ly,8),(ft,7),(uh,4),(ur,5),(57358,5),(sp,7),(234881038,5)]
abbrev Mu:=[(py,11)]
abbrev Mv:=[(sl,7)]
abbrev Mw:=[(ui,5),aa7,(sq,5),(pu,5),aa1,aa6,(vq,10),ab0,(si,8),(56707203124,8),(vr,8)]
abbrev Mx:=[(tb,12)]
abbrev My:=[(kg,8)]
abbrev Mz:=[(kg,7),(oh,6),(my,7)]
abbrev Na:=[St,zw,(my,6),(oh,7)]
abbrev Nb:=[(gi,8)]
abbrev Nc:=[(kg,7),(my,6),L3,zx,(tk,5),zw,St]
abbrev Nd:=[(jk,6),ab2,aa2,(sn,5),(ft,8),(jm,8),(ps,8),(wi,10)]
abbrev Nf:=[(wg,12)]
abbrev Ng:=[aa7,(oy,9),(nr,7),(wi,10),ab0,aa2,(pu,5),(uz,5),(mw,9),(rd,6),(xc,7),aa6,(jm,8),aa0,(os,5),(sn,5),L0,(58902183990,10)]
abbrev Nh:=[(jw,12)]
abbrev Ni:=[aa0,(os,5),(lv,6),(gh,9),(nq,5),(vl,9),(xn,6),(np,7)]
abbrev Nj:=cw
abbrev Nk:=cw
abbrev Nl:=[(uo,6),(ou,6)]
abbrev Nm:=[(os,5),aa0,zy,(ze,5),(nx,9),(ui,5),(yp,5),(np,7),ab0,(mi,7),ab1,(gh,9),(kl,7),(56908533813,7),(sg,6)]
abbrev Nn:=[aa8,(nf,6),zw,(ln,9),(mj,8),(mg,9),(pr,7)]
abbrev No:=[(yi,7)]
abbrev Np:=[(lu,9)]
abbrev Nq:=[(jk,6),(vb,5),(nl,4)]
abbrev Nr:=[ab3,(nl,4),(ou,7),(uo,6),(pv,7)]
abbrev Ns:=[(pv,7),(jk,6),(jz,6),(57358,4),(13958696973,6),(sc,8)]
abbrev Nt:=[(lu,9),(pv,7),(pr,7),(je,9),(31138631709,7),(pp,9)]
abbrev Nu:=[(14176800781,9),(ph,9),zx,(ib,9),(js,7),(kv,6),(yi,7),(xm,10),(zm,10),(wz,11)]
abbrev Nv:=[(gg,12),(fu,12),(pa,11),(pw,11),(wj,11),(ob,13)]
abbrev Nw:=[(vy,8),(102425,5),ab2,(iy,9),(jy,9)]
abbrev Nx:=[(py,11),(fg,11),(jx,11),(65498501181,11)]
abbrev Ny:=[zz,zw,(14680120,5)]
abbrev Nz:=[(30064885760,5),(tu,5),(yf,5),(15036112896,7)]
abbrev Oa:=[(zu,5),L8,(ww,5),(pb,5),(tf,5),(rh,5),(44711448576,7),(rg,8),(956534841,8)]
abbrev Ob:=[(jk,6),(ga,4),(170434560,4),(ur,4),(sp,6)]
abbrev Oc:=[(436207642,4),(oc,6),(lm,6),(jq,6),(29444124672,7),(ib,8),(28353601562,7)]
abbrev Od:=[(jk,7),(tq,8),(sd,5),(6922266,7),(30064885788,7),(jq,7)]
abbrev Oe:=[aa9]
abbrev Of:=[(pg,5),aa8]
abbrev Og:=[(pu,4)]
abbrev Oh:=[(9850917,5),(nh,6)]
abbrev Oi:=[(tf,5),aa9,(pn,5),(13578291,7),(53687296050,6)]
abbrev Oj:=[(jk,7)]
abbrev Ok:=[(jq,7),(tu,5),L8,(pn,5),(3221237763,5),(2662410,5),(10740080640,5),(jz,7),(mo,8),(7188507,8)]
abbrev Ol:=[(nx,9),(mz,10)]
abbrev Om:=[(143395,4)]
abbrev On:=[(6553625,4)]
abbrev Oo:=[(9699365,5),(pu,5),(143395,4)]
abbrev Op:=[(26843648025,6)]
abbrev Oq:=[(41449684992,5),(119304192,5),(39738146816,5),(7518027776,5),(630607872,6),(42540466176,8),(nn,8),(rc,5)]
abbrev Os:=[(mh,10)]
abbrev Ot:=[(nf,6)]
abbrev Ou:=[(596520995,8),(ro,8)]
abbrev Ov:=[(tj,10)]
abbrev Ow:=cx
abbrev Ox:=[(jo,9)]
abbrev Oy:=[(nn,6),(ro,7),(jo,7),(rc,5),(5370019845,5),(kl,6),(sl,6),(7518056455,7),(40359055360,7)]
abbrev Oz:=[(jx,11)]
abbrev Pa:=[(po,11)]
abbrev Pb:=[(ly,8),(sq,5),aa1,aa6,(sd,4),(pb,5),(47244820524,7),(mr,5)]
abbrev Pc:=[(nt,10)]
abbrev Pd:=[(ma,11)]
abbrev Pe:=[(my,7),(rd,6),(ul,5),(tj,10),(uf,9),(sc,9),(238551040,5),(2928640,5),(ue,8)]
abbrev Pf:=[(ff,11)]
abbrev Pg:=[(pp,9),(ul,5),(sp,6),(wl,6),(49085337600,10),(ff,10),(po,10),(gu,11),(rd,6),(9817030656,5),(187478016,7),(ug,7),(732868608,9),(ma,10),(py,10),(jx,10),(uf,8),(46182346795,9),(gc,9)]
abbrev Ph:=[(rk,4)]
abbrev Pi:=[(nh,6),(637689894,5)]
abbrev Pj:=[(pn,5),(sg,7),(52613550129,7),(wc,8),(wd,8)]
abbrev Pk:=[(lq,9)]
abbrev Pl:=[(38168309760,8)]
abbrev Pm:=[(wc,8),(uj,6),aa9,(822284288,5),(pn,5),(ww,5),(wd,8),(tf,5),(lq,8)]
abbrev Pn:=[(ia,10)]
abbrev Po:=[(vw,10)]
abbrev Pp:=[(pw,11)]
abbrev Pq:=[(mw,10)]
abbrev Pr:=[(ox,10)]
abbrev Ps:=[(gy,12)]
abbrev Pt:=[(ua,8)]
abbrev Pu:=[(nv,9)]
abbrev Pv:=[(11714560,5),(ua,6),aa6,aa1]
abbrev Pw:=[(wl,6),(mr,5),(pb,5),(uz,5),(14909440,5),L8,(rh,5),(44034162729,6),(ji,8),(60144451640,7)]
abbrev Px:=[(63250104378,9)]
abbrev Py:=[(kh,10)]
abbrev Pz:=[(uc,9)]
abbrev Qa:=[(jh,6),(ii,6),(td,5),(kh,9),(lk,7),(io,7)]
abbrev Qb:=[(nn,8),(rc,5),(40349356032,7),(7635496960,8)]
abbrev Qc:=[(je,10)]
abbrev Qd:=[zw,(14680120,5),(6553625,4),(ri,5)]
abbrev Qe:=[(ue,9)]
abbrev Qf:=[(460173339,10)]
abbrev Qg:=[(mo,9)]
abbrev Qh:=[(kh,10)]
abbrev Qi:=[(fg,9),(kh,9),(xo,6),(426086400,6),(460173312,8),(mo,8)]
abbrev Qj:=[(nn,8),(kl,6),(sl,6),(620908581,7)]
abbrev Qk:=[(ud,10)]
abbrev Ql:=[zw,aa8,(mr,5),(lp,7)]
abbrev Qm:=[(54761041971,9)]
abbrev Qn:=[(ix,10)]
abbrev Qo:=[(ud,10)]
abbrev Qp:=[(oz,10)]
abbrev Qq:=[(xo,6),(yo,5),aa0,(ix,9),(ia,9),(zb,8),(os,5),(835129344,6)]
abbrev Qr:=[(uc,8),(kv,6),(sg,6),(jh,6),(jq,6),(ia,9),(kh,9),(ua,6),aa0,(ri,5),(mw,9),(63250341888,8),(zb,8),(rg,8),(61218459648,8),(988520448,8),(oy,9),(fh,10),(gp,11),(fe,11),(fm,11)]
abbrev Qs:=[(jy,9)]
abbrev Qt:=[(jz,8)]
abbrev Qu:=[(ib,9)]
abbrev Qv:=[(jq,7),(fc,6),(jz,7),(tu,5),(pn,5),L8]
abbrev Qw:=[(jh,6),(lk,7),(kv,7),(io,7),(zl,5)]
abbrev Qx:=[(ou,7)]
abbrev Qy:=[ab1,(ns,4),(zd,5),(rj,8),(io,6)]
abbrev Qz:=[(kv,8)]
abbrev Ra:=[(kv,7),(uk,5),(zl,5),L0,zx,L3,(698613801,7)]
abbrev Ji:=[aa9,zz,(js,7)]
abbrev Jj:=[aa9,(js,7),(lq,9),zz,(sf,7),(nr,7),(sn,5),(oz,10),(ix,9)]
abbrev Jk:=[(js,7),(jq,6),(je,10),(iy,9),aa9,(ix,9),ab2,(45067,5),zz,(15441978,8),(ox,8)]
abbrev Jl:=[(ps,8)]
abbrev Jm:=[(oh,6),(ji,8),(tk,5),aa2,ab2,ab3,(oc,6),(gc,10),(ex,11),(ft,8),(fg,10),(my,7),(sf,7),(nr,7),(js,7),(45067,5),(uh,5),(zk,6),(fm,12),(vt,12),(15708219,9)]
abbrev Jn:=[(jq,7),(jz,7)]
abbrev Jo:=[aa1,(tb,12),(jn,11),(jf,9),(si,8),ab0,(mj,8),(jw,11),(vr,8),(ki,8),(ui,5),aa7,(sq,5),(pu,5),aa6,(sh,8),(40349356069,9),(mg,9),(pr,8),(39728599077,6)]
abbrev Jp:List (ℕ×ℕ):=[]
abbrev Jq:=[(mq,5)]
abbrev Jr:=[(ph,9),(oc,6),(lv,6),(zk,6),(kh,9),(xa,9),(32220119070,6),(ts,6)]
abbrev Js:=[(ry,6),(mq,5),(va,5)]
abbrev Jt:=[(lv,6),(mq,5),(ry,6),(xn,6),(23628087318,5),(va,5),(js,8)]
abbrev Ju:=[(yp,5),(lv,6),(we,9),(yo,5),ab0,(gh,9),(td,5),(ry,6),(lu,10)]
abbrev Jv:=[(ry,6),(vn,9),L8,L0,(xa,9),(lm,7),(tp,11),(lu,10),(402751512,5)]
abbrev Jw:=[(sf,7),(nr,7),(np,7),(kh,9),(ph,9),(fu,12),(fy,13),(vl,9),(fj,13),(io,8),(lk,8),(939753528,8),(tp,11),(vz,12),(ob,13)]
lemma Z:(((((((((((a5 (a6 ko) pu gq cy cy)&&(a5 (a6 0x811431442072c92ca60c68d64e74f6d07116126536947157566d769981f8e18e2) sn gq cy cy))&&((a5 (a6 sw) sh ft cy cy)&&(a5 (a6 kc) si ft cy cy)))&&((a5 (a6 0x60c64d68e6cf710751) ov gq cy cy)&&(a5 (a6 0x1431442c92ca60c64d68e74f6d07116126536947157566d78e18e2) ui gq cy cy)))&&((a5 (a6 0x401011021431c62872882c97cc88d78e8cf8108518928137d48557968d765871971a75b81e81f8a08e1) nr fc cy cy)&&(a5 (a6 fk) jh fc cy cy)))&&(((((a5 (a6 0x401011021431c62872882c94cc58d48e5cf51055159251365871971a75b7de89f8a08e1) sf fc cy cy)&&(a5 (a6 jg) kg fc cy cy))&&((a5 (a6 gw) ii fc cy cy)&&(a5 (a6 0x401431441c62c92ca64c60d68e74f6d07116126536947157566d77d879981a8db85c89d8e18e2) jp ga cy cy)))&&((a5 (a6 0x10028140288358470558658730878948a60b40c40d80f5106915937d56577187198db89e89f) nq gm dc cy)&&(a5 (a6 mu) kd fc cy cy)))&&((dd.all (fun a=>cy.contains a))&&(dd.all (fun a=>dc.contains a)))))&&(((((a5 (a6 iu) mj mj di db)&&(a5 (a6 0x800811431442062072c92ca80c78d7ce8cf8508917d28137948958d68577987d981a85b89c8dd81e81f8e18e2) pg gm cy cy))&&((a5 (a6 0x1431442c92ca48c4cd50e5cf5505915955d67987d981a8db85c89d8a18e2) mm gm cy cy)&&(cy.all (fun a=>a==et||db.contains a))))&&(([et,ev,el].all (fun r=>(et::[ev,el]).contains r))&&(cy.all (fun a=>a==ev||di.contains a))))&&(([ev,el].all (fun r=>(ev::[el]).contains r))&&(cy.all (fun a=>a==el||dd.contains a)))))&&((((([el].all (fun r=>(el::[]).contains r))&&(a5 (a6 kc) ou fc cy cy))&&((a5 (a6 fx) kl fc cy cy)&&(di.all (fun a=>cy.contains a))))&&((a5 (a6 0x1021432882c948c4cd58e5cf5105517987d989a8db81c85d) we jf dd di)&&(da.all (fun a=>cy.contains a))))&&((a5 (a6 iz) vd ln da da)&&(a5 (a6 me) mr gx c5 c5))))&&((((((((a5 (a6 iz) vd ln db db)&&(a5 (a6 kp) jj gq cy cy))&&((a5 (a6 sv) yp gq cy cy)&&(a5 (a6 0x1021432882c978c7cd88e8cf8108517927d38148558968d77987d989a8db81c85d) ke gq cy cy)))&&((a5 (a6 gw) wf ga cy cy)&&(a5 (a6 ja) zu gx cy cy)))&&((a5 (a6 0x401431c62c97cc78d80e8cf8908517927d38148558968d77d879981a8db89c85d) il gx cy cy)&&([et,em,el].all (fun r=>(et::[em,el]).contains r))))&&(((((cy.all (fun a=>a==em||da.contains a))&&([em,el].all (fun r=>(em::[el]).contains r)))&&((a5 (a6 0x1432c948c4cd50e5cf59055175b8e1) ln ln de da)&&(a5 (a6 sw) sq gx cy cy)))&&((a5 (a6 kc) s5 gx cy cy)&&(a5 (a6 0x6006c17426436847052472c82ca60c64d70e6cf7506916126d369465571675775a75c85f8e08e2) ft jk c5 c5)))&&((a5 (a6 kn) rd jk c5 c5)&&(a5 (a6 lz) ug fc c5 c5))))&&(((((a5 (a6 0x7406c16026436847052c62472c82ca5cc54d48e4cf5105915925d471875a8de85f8e08e2) my fc c5 c5)&&(a5 (a6 0x2403c15428436c48451c63474c87c964a3cb3cc44d5ce8cf7508518528d38547956167d78d87d985a81b85c79d7de8e08a1) mg mx c5 c5))&&(([et,ev,em,ek].all (fun r=>(et::[ev,em,ek]).contains r))&&([ev,em,ek].all (fun r=>(ev::[em,ek]).contains r))))&&(([em,ek].all (fun r=>(em::[ek]).contains r))&&(cy.all (fun a=>a==ek||de.contains a))))&&(([ek].all (fun r=>(ek::[]).contains r))&&(a5 (a6 iz) vn jf dd di))))&&(((((a5 (a6 ja) lm fc da da)&&(a5 (a6 0x1801813026034847851c63486494ca7cb64c60d3ce6cf5508516126536d46956d681765871b89d7de8608a1) iw gx dp cy))&&((db.all (fun a=>cy.contains a))&&(db.all (fun a=>dp.contains a))))&&((a5 (a6 0x800811431442062072c92ca68c60d64e74f6d07116526936147157566d781e81f8e18e2) uj jk c5 c5)&&(a5 (a6 nm) mq nl c5 c5)))&&((a5 (a6 ka) va nl c5 c5)&&(a5 (a6 0x4811826033047856065472486c93ca84b60c50d6ce68f6d08115546556567d771b89d8608a1) oj js dp cy)))))&&((((((((a5 (a6 ko) ll gm cy cy)&&(a5 (a6 ku) je mz dk db))&&((a5 (a6 oo) iw gq cy cy)&&(a5 (a6 su) jr gq cy cy)))&&((a5 (a6 ja) lm fc cy cy)&&(a5 (a6 iz) uz gq cy cy)))&&((a5 (a6 ij) jz fc c5 c5)&&(cy.all (fun a=>a==ey||dk.contains a))))&&((((([et,ey,em,el].all (fun r=>(ey::[et,em,el]).contains r))&&(a5 (a6 kc) 14176800781 ib db db))&&((a5 (a6 0x1802812421c32c42053064073c834944a38b48c58d54e4cf5d05115535d45d55d679889985a7db8dc81d8df8e08a18e2) 31146115101 nn c5 c5)&&(a5 (a6 jg) kg fc de da)))&&((a5 (a6 0x2406c13c25448452c67474488495ca8cb8cc60d8ce84f4907917526536146d56567d77986998da85b79c81d7de8e2) sk rk c5 c5)&&(a5 (a6 0x401431c62c97cc78d80e8cf8908517927d38148558968d765875b7de8e1) gi ft cy cy)))&&((a5 (a6 sy) 45801971754 kf de da)&&(a5 (a6 0x8c02c15c21437444458062075085c968a38b7cc50d4ce4cf65051189269359475571665779881989a8db79c7dd85e81f8e2) iy kf de da))))&&(((((de.all (fun a=>cy.contains a))&&(a5 (a6 md) iy kf da da))&&((a5 (a6 li) iy ib dk db)&&(a5 (a6 0x401431441c62c92ca7cc78d80e8cf8508914d25d55d665875b75c8a18e2) lq ib dk db)))&&((a5 (a6 0x401431c62c94cc48d50e5cf5905517d27938148d589685765875b7de8e1) ft gi dk db)&&(dk.all (fun a=>cy.contains a))))&&((a5 (a6 se) iy ib db db)&&(a5 (a6 jg) tk gm cy cy))))&&(((((a5 (a6 sx) oh jk c5 c5)&&(a5 (a6 0x7c08c18027838448851c62c72c92ca8cc88d80e7cf7908514d25d35d55d689885981a8db7dc79d85e85f8a18e2) ml fc c5 c5))&&((a5 (a6 0x2403c15428436c484520638750880968a54b54c44d5ce8cf75085151255379561681781885979a7db85c8dd8df8a1) iy mx c5 c5)&&([et,ey,em,ek].all (fun r=>(et::[ey,em,ek]).contains r))))&&(([ey,em,ek].all (fun r=>(ey::[em,ek]).contains r))&&(a5 (a6 0x8008c17c27838848452062c72c82c97cc84d8ce80f8907915125d35d45d58d879985a7db89c81d85e81f8608e1) jn ex dw cy)))&&((a5 (a6 0x2406c13c254484560730848a78b48c70d40e54f59089169359481771a7dd8a0) oc ft dg cy)&&(a5 (a6 0x400811c620734c38d7d28137948558968d78187997da85b89c8dd) 11811160075 vc da da)))))&&((((((((a5 (a6 md) 45067 gm dg cy)&&(a5 (a6 0x3c02415426c48453464c864a7cb48e61079169681789d) 102425 gm dg cy))&&((a5 (a6 0x2403c15426c484530748860a78b4ce6507d169681789d) 106522 ga dg cy)&&(a5 (a6 0x2403c15426c484530748860a78b60c40d58e6cf7108915936968177197dd89f) jq ft dg cy)))&&((da.all (fun a=>dg.contains a))&&(a5 (a6 gv) fo fg de da)))&&((a5 (a6 0x10010110228628728840c40d40e59259359471871971a89e89f8a0) io gi dd db)&&(a5 (a6 sv) vl jf dd di)))&&(((((a5 (a6 kp) vy ly da da)&&(a5 (a6 0x18018130260348478520630738868950a80b68c60d3ce6cf5508516926d36146556d67d769971b89d81e81f8608a1) uq rk c5 c5))&&((a5 (a6 0x18018130260348478520630738868950a80b80c78d44e74f5d08d18128d37946558d67d769869975a75c85d81f8e2) zg rk c5 c5)&&(a5 (a6 0x3001814827833046053464c87c934a64b38c4cd50e80f4906918127d35548557966d78187d979a89b85c85d8a08e1) sj gh dp cy)))&&((a5 (a6 0x1801813026034847851c63486494ca7cb64c60d3ce6cf5508516126536d46956d68177d879985a75b81c8dd8608e2) sk ga dp cy)&&(a5 (a6 iz) pw ma db db)))&&((a5 (a6 0x1011021432872882c960c70d64e74f6906d16126937146d56567577988997da8db81c85d89f8a0) ns ga cy cy)&&(a5 (a6 0x1021432882c960c64d70e74f6906d16126536946d571675771a75b8a08e1) os gq cy cy))))&&(((((a5 (a6 0x1011021432872882c978c88d7ce8cf8108517928138948557d68d771971a75b8e1) io ft cy cy)&&(a5 (a6 iz) mw vm cy cy))&&((a5 (a6 vh) oy vm cy cy)&&(a5 (a6 fk) lk ft cy cy)))&&((a5 (a6 gv) rj jy de da)&&(a5 (a6 0x401431443463073884493ca40b64c60d68e74f6d07116526136946d571675775b75c7de8e18e2) 553783329 rk c5 c5)))&&((a5 (a6 0x20008168238380450520760830978a48b38d6ce8505516126936546d57d669779881971a85b89c7dd81f8e2) gq gx c5 c5)&&(a5 (a6 mt) nf vb c5 c5))))&&((((([et,em,ek].all (fun r=>(em::[et,ek]).contains r))&&([et,ek].all (fun r=>(et::[ek]).contains r)))&&(([et,em,el,ek].all (fun r=>(et::[em,el,ek]).contains r))&&([em,el,ek].all (fun r=>(em::[el,ek]).contains r))))&&(([el,ek].all (fun r=>(el::[ek]).contains r))&&(a5 (a6 mu) kd fc de da)))&&((a5 (a6 mv) np fc de da)&&(a5 (a6 fx) kl fc de da)))))=AC:=by decide +kernel
abbrev q1g:=U (H (G (J Z)))
abbrev qh:=O (I (H (J Z)))
abbrev qi:=O (I (I (I Z)))
abbrev qj:=G (H (G Z))
abbrev qk:=O (G (H (J Z)))
abbrev qm:=U (I (J (H Z)))
abbrev qn:=J Z
abbrev qo:=I (G Z)
abbrev qp:=U (J (I (I Z)))
abbrev qv:=O (H (G qn))
abbrev q10:=U (J (G (G Z)))
abbrev q11:=O (G (I qn))
abbrev q19:=H (H Z)
abbrev q1b:=U qj
abbrev q1c:=O (H (I qn))
abbrev q1d:=I Z
abbrev q1e:=U (H qo)
abbrev q1f:=U (J (H qn))
abbrev jQ:=G Z
abbrev jS:=H Z
abbrev jZ:=O (I qo)
abbrev kE:=J q1d
abbrev kH:=O (I (I qn))
abbrev kM:=H q1d
abbrev kV:=O qj
abbrev lF:=G q1d
abbrev lS:=J jQ
abbrev lT:=G jQ
abbrev mD:=J qn
abbrev mH:=G jS
abbrev mI:=I jS
abbrev nJ:=U (I q19)
abbrev nL:=O (G q19)
abbrev nM:=I q1d
abbrev nO:=O (H kE)
abbrev nP:=J jS
abbrev oC:=G qn
abbrev oD:=H jQ
abbrev oJ:=I qn
abbrev oK:=H qn
abbrev oL:=O (J lT)
abbrev oM:=U (I qo)
lemma c9:(((((((((((a5 (a6 fk) jh fc de da)&&(a5 (a6 jb) mi fc de da))&&((a5 (a6 gw) ii fc de da)&&(a5 (a6 0x8c02c14421435c47457867873088c948a60b80c80d44f5106917d27938146157966578987d981a7db79c79d85e8df) nq gm dj cy)))&&((a5 (a6 0x8c02c14421435c47457c63482c94ca64b80c44f5106918526536947557566d77987d981a8db85c79d89e8e1) rm gm dj cy)&&(a5 (a6 0x5c02c14421437448c54c63482c964a7cb48c4cd48e5cf6107915527d35d48d56d68578587d98da79b8dc81d8608e2) 9699365 gm dj cy)))&&((a5 (a6 0x5c02c14421437448c54c63482c964a7cb48c4cd48e5cf61079151279569681769875b89d8e1) 12845105 gm dj cy)&&(a5 (a6 0x2c07414421435c48c56073082c948a78b68d44f5108116126536947556567d77197db89d8e1) 872415284 ga dj cy)))&&(((((a5 (a6 0x2c05c14421437448c54873082c960a78b50d44f6908115d56567d775b89d8e1) 13631540 ga dj cy)&&(a5 (a6 fx) zh ga cy cy))&&((a5 (a6 0x2c07414421435c48c51c66473487494ca7cb64c60d64e7cf49079161269365479565681769871981b89d89e81f8e1) zd ga dj cy)&&(de.all (fun a=>dj.contains a))))&&((a5 (a6 0x1002814025837048852863484c964a7cb70c64d70e48f61079161265371471569681769871b85d89e8a08a1) lv nf dd db)&&(a5 (a6 0x10010110228628728840c40d40e8927937d48558168d771871971a81e89f) lk gi dd db)))&&((a5 (a6 0x1814827833046054c87c934a64b48c4cd50e80f5106915948957177987d989a85b81c85d8e1) lv vb c5 c5)&&(a5 (a6 0x8110220728860c68d70e6cf6507517928138948557d68d771971a89f8a0) xb jk c5 c5))))&&(((((a5 (a6 0x401c664c60d68e6cf7107514d27de) uo jk c5 c5)&&(a5 (a6 0x401021c628864c60d70e6cf6907514d25947de8a0) kv jk c5 c5))&&((a5 (a6 oo) xu jk c5 c5)&&(a5 (a6 0x4c05814825035c45455865c74c848954a50b7cc88d78e80f8d08516527136146957566d76d869975a71b89e8df8e08a1) 14180155392 ly c5 c5)))&&((a5 (a6 kq) 30541873180 pk c5 c5)&&(a5 (a6 fk) ze ga cy cy)))&&((a5 (a6 0x3003c13424434043853064473c838940a34b48c54d4ce5cf5905116d96da75b85f8608e1) 11714560 gx cz cy)&&(a5 (a6 mt) mr gq cz cy))))&&(((((a5 (a6 0x3003c14023434443853063474483c938a40b48c54d58e4cf5d05115945d66d971a75c85f8a08e2) ul gx cz cy)&&(a5 (a6 0x3003413c23834044452485546da860) gq gq cz cy))&&((a5 (a6 0x3003c134238340444524724838d3ce5535546d96da85f860) s5 gx cz cy)&&(a5 (a6 0x3003c13823434044452475536d985f) gx gx cz cy)))&&((a5 (a6 0x3003c14023434443852472882ca48c54d58e4cf5d05116126d371465575669771a75c85f8a08e2) jk ft cz cy)&&(a5 (a6 ss) rd ft cz cy)))&&((a5 (a6 0x1801814826033047851c64c864934a7cb64c60d54e6cf6d08514d269569681771b89d7de8a1) ki ps dg cz)&&(a5 (a6 0x2406c13c25448451c66473486c94ca7cb64c60d64e6cf4907914d271371489769981d7de81f) uq ga dg cy))))&&((((((((a5 (a6 jb) mi fc cy cy)&&(a5 (a6 0x1813027834846053487c94ca64b80f5106917927d38148558566d78db8dc8a1) rm gm dp cy))&&((a5 (a6 iu) jw jw di db)&&(a5 (a6 vg) uk gq cy cy)))&&((a5 (a6 kq) vq fo cy cy)&&(a5 (a6 jb) 39258685476 gm cy cy)))&&(([et,ev,em,el,ek].all (fun r=>(et::[ev,em,el,ek]).contains r))&&([ev,em,el,ek].all (fun r=>(ev::[em,el,ek]).contains r))))&&(((((a5 (a6 0x800811432062072c980c78d7ce8cf8908515125135d569869975b7de81f) 65431388220 kw de da)&&(a5 (a6 lh) td gm dc cy))&&((a5 (a6 0x4804c15825435c45054864c75c854950a58b40e45071a75c8a08e2) ul gx df cy)&&(a5 (a6 0x4804c15025435c45854864c750854958a5cb4505d675c8e2) yf gx df cy)))&&((a5 (a6 0x8008120620768c60d64e6cf7107518127937d48558968d76586997de81f) xc pk c5 c5)&&(a5 (a6 0x3403013c244340438530634744838940a3cb64c60d6ce74f7106916126536d475571669765875a75b7de8608e1) 620908544 gx cz cy)))&&((a5 (a6 0x400811021031441c62072882892ca4cc50d58e48f5d05516526937146157566d77187596da7de81f8a08a18e2) 7987230 zf df cz)&&(a5 (a6 0x1c04c26437c43452064c750868980a38b68c64d54e6cf8506d18127d359471589685771885a75b8dc89e8e1) kh mn dc df))))&&(((((a5 (a6 0x10028140258370488570670730848960a78b60c70d70e4cf6507d16526137147156968178987997da81b75c8dd7de8a08e1) yo gm dc cy)&&(a5 (a6 iu) 67628433470 gp dd dd))&&((a5 (a6 0x2406c13c25448452c67474488495ca8cb74c64d64e6cf4d07d18d26137548558d67977d869975c81d81f8e2) uh rk c5 c5)&&(a5 (a6 kc) ur ga cy cy)))&&((a5 (a6 0x2403c15426c484530748860a78b4ce6507d16126535946d571689771a81d8a0) 57358 ga dg cy)&&(a5 (a6 0x2406c13c284454560730878a48b68d8105117927138148558968977dc7dd8e2) sp ft dg cy)))&&((a5 (a6 0x2406c13c254484560730848a78b60c64d64e6cf4d07d171371489769981d81f) 234881038 ga dg cy)&&(a5 (a6 0x800811432062072c950c48d4ce5cf5905518127937d48d589685769869975b8e1) si gi di db))))&&(((((a5 (a6 mb) sl fc cy cy)&&(a5 (a6 0x8110210320728828938d40e40f7928138947d58568d769971a71b89f860) 56707203124 jm cy cy))&&((a5 (a6 0x8020180238350468580680778830948a60b78c80d7ce80f4d06515125138948957177d879985a81b89c81d85e8e0) vr ki dq cy)&&(di.all (fun a=>dq.contains a))))&&((a5 (a6 0x401c14c23436447c51c648830960a78b64c60d58e40f7108914d259569681771b85d7de8a1) ps ki dl cy)&&(a5 (a6 0x4c01c26433447c54864c748860930a78b5cc7cd78e74f4508d151269579681769875c85d8e2) my fc dl cy)))&&((dk.all (fun a=>dl.contains a))&&(a5 (a6 0x2406c13c25448452066873883c950a80b38c60d4907915127138976987dd81e) oh ft dg cy)))))&&(((((((([ey,em,ek].all (fun r=>(em::[ey,ek]).contains r))&&([ey,ek].all (fun r=>(ey::[ek]).contains r)))&&((a5 (a6 iu) wi gc cy cy)&&(a5 (a6 iu) 58902183990 oz cy cy)))&&(([ey,ev,em,el,ek].all (fun r=>(ey::[ev,em,el,ek]).contains r))&&(a5 (a6 ub) 67628691328 fy dx cy)))&&((a5 (a6 0x1002815824037048852864c834964a7cb70c64d48e70f61079159259569681771b85d89e8a1) xn nf dd db)&&(a5 (a6 mv) np fc cy cy)))&&(((((a5 (a6 kc) ou fc c5 c5)&&(a5 (a6 0x1813027834846053487c94ca64b80f5106918957178db) 56908533813 jf c5 c5))&&((a5 (a6 0x401021431c62882c964c60d70e74f6906d16126536946d571675765871a75b7de8a08e1) sg jk c5 c5)&&([et,ev,el,ek].all (fun r=>(et::[ev,el,ek]).contains r))))&&(([ev,el,ek].all (fun r=>(ev::[el,ek]).contains r))&&(a5 (a6 ub) 57811623232 gg dx cy)))&&((a5 (a6 0x1802011c22432842c538d51369981f) pa ex dx cy)&&(a5 (a6 oi) mg ib db db))))&&(((((a5 (a6 0x3003413c23834044452485547987d985a81b89c8dd) pr jf c5 c5)&&(a5 (a6 ub) wj ff ej db))&&((a5 (a6 0x4803014827831846055463c778884984a6cb4cc4ce7cf7d06515927d35548958567178987d985a81b79c85d8a08e1) yi fc dp cy)&&(a5 (a6 0x802018023835046852067c83494ca64b80c7cd78e80f4906115128948957177987d985a81b89c81d85e8e0) 31138631709 jf c5 c5)))&&((a5 (a6 0x1c04c23436447c52064c750838968a80b38c54e6d085151261679769889d81e) 57358 rk c5 c5)&&(a5 (a6 jl) 13958696973 fc c5 c5)))&&((a5 (a6 0xc03c12428436c45456c640728888970a58b88c38d70e80f6905118528936d47956168578187197db89d8e1) sc mx c5 c5)&&(eh.all (fun a=>cy.contains a)))))&&(((((eh.all (fun a=>dx.contains a))&&(eh.all (fun a=>db.contains a)))&&((eh.all (fun a=>ej.contains a))&&(a5 (a6 kc) 65498501181 vu da da)))&&(((B 3580).all (fun a=>da.contains a))&&(a5 (a6 0x7c08c18027838848451c62c72c98cc84d80e7cf8907914d25d35d585879981a8db89c7dd) ex ex dw cy)))&&((a5 (a6 fk) 14680120 gx cy cy)&&(a5 (a6 0x3003c13423834444053063873c834940a44b78c84d7ce80f8d08917928537d48158968d779881985a7db8dc89d) 30064885760 gx cz cy)))))&&((((((((a5 (a6 0x3003c13823434444053063473883c940a44b78c84d80e7cf8d08917927d38148558968d779885981a7db8dc89d) tu gx cz cy)&&(a5 (a6 0x3003c13823434444053063473883c940a44b48c54d50e4cf5d05916d975c85f8e2) yf gx cz cy))&&((a5 (a6 0x3003c14023434443853063474483c938a40b48c54d58e4cf5d05115945d679885989a7db8dc81d8e08e2) 15036112896 ft cz cy)&&(a5 (a6 0x3003413c240338444524828940e40f5545956da71b8608a1) ua ly c5 c5)))&&((a5 (a6 0x3003c134240338444524724828940d3ce5535545956d96da71b85f8608a1) zu gx cz cy)&&(a5 (a6 0x3003413c240338444524828940e40f7927d38548958168d77987d989a81b85c8dd) jj gq cz cy)))&&((a5 (a6 0x3403013824433c440530634738840944a3cb64c60d68e74f6d07116126536947556d67177d879981a8db85c89d) ww ga cz cy)&&(a5 (a6 0x3003413c24433844052482c92ca78c7cd84e8cf8108917927d38948158d68577987d981a85b89c8dd8608e18e2) pb gq cz cy)))&&(((((a5 (a6 0x3403013824433c440530634738840944a3cb7cc78d80e8cf8508917927d38148d58568977d879981a89b8dc85d) tf gx cz cy)&&(a5 (a6 0x3003c13424433844053064473c840934a38b78c84d7ce8cf8108917928138947d58d68577987d981a85b89c8dd85f8608e18e2) rh gx cz cy))&&((a5 (a6 0x3c03013424433844054463c730840934a38b6cc60d64e74f6907116927137546556d66178587997da8db81c89d) 44711448576 fc cz cy)&&(a5 (a6 0x3c03413824033044454063473883093ca44b6d265369471561675771871b85e8a1) rg ji cz cy)))&&((a5 (a6 0x2801015827038844051c68874c86497ca34b34c40d5ce74f8d08927d38946157968d765871971a85c7de8a0) 956534841 mx c5 c5)&&(a5 (a6 0x1c03426434c47c52864c740870958a88b70c64d3ce6cf5508515927146157976da81d89e860) 436207642 rk c5 c5)))&&((a5 (a6 su) oc jk c5 c5)&&(a5 (a6 ja) lm fc c5 c5))))&&(((((a5 (a6 kp) jq jk c5 c5)&&(a5 (a6 0x3c00c12428436c454538624780968a50b44c54d50e8cf7505d15d28d379561679885981a7db85c8dd8de8a1) 29444124672 pk c5 c5))&&((a5 (a6 0x8007c18828438c47852062882ca68c64d70e6cf7506118927d38d485579681771875a8de8e08e2) ib mx c5 c5)&&(a5 (a6 0x3003c13823434044456066c768864970a74b6126536946d57167576d985f) ga rk c5 c5)))&&((a5 (a6 0x3003c13823434044456066c768864970a74b48c54d50e4cf5905d155385f) 170434560 rk c5 c5)&&(a5 (a6 0x3003c13423834044456066c764868970a74b38d3ce6126936d465571675785f860) ur rk c5 c5)))&&((a5 (a6 0x60c64d68e6cf710751) sp jk c5 c5)&&(a5 (a6 vh) 28353601562 zn c5 c5))))&&(((((a5 (a6 0x6007416427036846c57868c77c888980a84b60c6cd74e68f6507117928538d48157d68977196da71b75c89f8608a18e2) ns rk c5 c5)&&(a5 (a6 0x6c07416826037046452462c73cc44d5525d385e8df) ex ex dh cy))&&((a5 (a6 0x6c07416426037046852462c72c83cc44d44e5525d35d469975a85e8df8e0) jn ex dh cy)&&(a5 (a6 jl) sd ga cz cy)))&&((a5 (a6 0x3003c13823434444052472ca48c54d50e4cf5d05916126d369465575671785f8e2) 6922266 ft cz cy)&&(a5 (a6 0x3003c13423834444052472482ca78c84d7ce80f8d08915535545d67987d981a85b8dc89d85f860) 30064885788 ft cz cy)))&&((a5 (a6 0x3003c13823434444052472ca78c84d80e7cf8d08915535d679885981a7db8dc89d) jq ft cz cy)&&(a5 (a6 sx) kh mn dh cz)))))=AC:=by decide +kernel
abbrev qq:=G c9
abbrev qr:=J c9
abbrev qw:=I c9
abbrev q12:=O (G (G qr))
abbrev q13:=U (H (H qq))
abbrev q14:=H c9
abbrev kJ:=O (G (H qq))
abbrev kL:=H qw
abbrev lG:=J q14
abbrev lH:=G q14
abbrev lI:=I q14
abbrev lJ:=H q14
abbrev lX:=J qq
abbrev lY:=I qw
abbrev mK:=J qr
abbrev mL:=I qr
abbrev mM:=H qr
abbrev mO:=G qq
abbrev mP:=I qq
abbrev mQ:=J qw
abbrev mR:=G qw
abbrev nR:=G qr
abbrev oB:=U (I kL)
abbrev oE:=H qq
lemma d5:(((((((((((a5 (a6 0x6006416c270368474524828960c64d70e68f6d07515545958608a1) uk gq dh cy)&&(a5 (a6 0x6406c16826037447056c660768864970a74b4cc54d50e48f5d05916126536946d57567176d86d975c7de85f8e2) zl gx dh cy))&&((a5 (a6 0x6006416c270368474524828960c64d70e68f6d07517927d38548958168d78a08a1) jr gq dh cy)&&(a5 (a6 0x6406c16826037447051c62472ca4cc54d50e48f5d05915525536d86d97de85f8e2) kv ft dh cy)))&&((a5 (a6 0x5c04c14825035845455464c75c848958a50b8cc7cd78e80f8908517526536146957166d785e8e0) 49085337600 ff df cy)&&(a5 (a6 0x2801014027038845851c68873486497ca4cb64c70d3ce6cf8505518927d36546157968977d87997da75b8dc89d8de85f8a0) uc mx c5 c5)))&&((a5 (a6 0x7c08818c27838048458868078487c98ca78b4cc58d5ce48f5105518128d37948958567d785879989a8db7dc81d) po kw df cz)&&(a5 (a6 lc) ff ff df cy)))&&(((((a5 (a6 gw) ii fc c5 c5)&&(a5 (a6 0x3003c13424433844053064473c840934a38b48c54d4ce5cf5105915135945955d67988597da8db81c89d8df8608a18e2) wl fc c5 c5))&&((a5 (a6 ko) 9850917 vb c5 c5)&&(a5 (a6 0x4804c15425835c45052482892ca3ce40f4505945d56da71b75c8608a18e2) 7518056455 wu df cy)))&&((a5 (a6 lc) jo jo df cy)&&(a5 (a6 0x5c07412c21434448c54c664764874934a7cb48c60d4ce5cf4907915126936547d569681769871979b89d7de8a08e1) jh fc dj cy)))&&((a5 (a6 0x3803013c23434444053c638734830940a44b80c78d84e7cf8d08917927d38148558968d781879985a7db8dc89d85e81f) pn gx cz cy)&&(a5 (a6 0x20008168250380438520760848978a30b38d74e5cf8d06126936546957d67576da85c81f860) pu gx c5 c5))))&&(((((a5 (a6 ka) 13578291 oj cz cz)&&(a5 (a6 0x10210328828940e40f7927d38948158568d77987d985a89b81c8dd) 53687296050 nh cz cz))&&((a5 (a6 0x48118260330478550768938a80b58d70f8916557d785d) ix ix dc cz)&&(a5 (a6 sy) ia fg c5 c5)))&&((a5 (a6 0x5c08c17424431442c550680768838974a68b48c78d60e48f5d05114d27d36547958d68177988596da7db85c79d8de89f860) ro pv c5 c5)&&(a5 (a6 0x3803013c24434043452062072482c968c60d6ce74f7106517526d365461571669781879985a8db89c7dd) lq mx c5 c5)))&&((a5 (a6 fk) jh fc c5 c5)&&(a5 (a6 0x5c02c18c24437444c67c834964a54c84e6d079461689a) nx gh dj cy))))&&(((((a5 (a6 ol) 3221237763 gm cz cy)&&(a5 (a6 ss) 2662410 ga cz cy))&&((a5 (a6 0x3003c13823434044453063473883c940a44b48c54d50e4cf5905d179885981a7db89c8dd) 10740080640 ga cz cy)&&(a5 (a6 ij) jz fc cz cy)))&&((a5 (a6 nk) mo ji cz cy)&&(a5 (a6 iz) 7188507 pv cz cz)))&&((a5 (a6 kr) mz je dj cz)&&(ee.all (fun a=>dj.contains a)))))&&((((((((a5 (a6 fx) 143395 vc de da)&&(a5 (a6 kz) 41449684992 9318435 dm de))&&((a5 (a6 iz) 6553625 vc da da)&&(a5 (a6 0x4805415825034c45c54865074c858954a5cb48c58d54e4cf5105d179885989a81b7dc8dd81f8a1) 119304192 xg dm da)))&&((a5 (a6 0x8000812025033846857c62074c934a64b8cc68d64e5cf4507518525135d66d77988197da85b8dc79d89e81f) 39738146816 gm dq cy)&&(a5 (a6 0x8000812025033846858465072485493ca6cb7cc54d50e4cf55065189251359571779881985a89b7dc79d8de85f8a0) 7518027776 gm dq cy)))&&((a5 (a6 0x4813021837846054864c73484c97ca64b50d50f8106916125d36946558d675775b85c8df8e1) 630607872 nh dq cz)&&(a5 (a6 kz) 42540466176 oj dm de)))&&(((((a5 (a6 0x3403013c23834444051c62482ca7cc78d84e80f8d08917d27938548158d68977987d981a85b89c8dd7de8608e2) 26843648025 nh dw cz)&&(a5 (a6 kr) nn tx dq dw))&&((a5 (a6 0x808012025033846858067c77c84c934a64b7cc78d80e48f7d06115128538548566d781889979a85b7dc7dd8df8a0) rc gx dq cy)&&(dm.all (fun a=>dq.contains a))))&&((a5 (a6 0x4c01c26437c434550668980a38b5cc74f8d061579685c) 596520995 yr du db)&&(a5 (a6 0x4c07c17c23431c46455068077c83897ca68b48c78d4ce48f5106115d28d365461569675785979a75b8dc89f) ro yr du db)))&&((a5 (a6 lc) jo jo ec db)&&(a5 (a6 0x4c05414825035845c55465074c848958a5cb7cc84d78e80f8908d16526d361469571675785e81f) rc gq df cy))))&&(((((a5 (a6 0x4804c15425035845c524848c4cd50e54f5905d15547987d985a81b89c8dd) 5370019845 gm df cy)&&(a5 (a6 fx) kl fc c5 c5))&&((a5 (a6 mb) sl fc c5 c5)&&(a5 (a6 0x8c07c18027838448858867c78088c978a84b5cc4cd50e48f5505917526536946156d67176d871b75c85e8a18e2) 40359055360 jf c5 c5)))&&((df.all (fun a=>a==et||ec.contains a))&&([et,ey,ev,ek].all (fun r=>(et::[ey,ev,ek]).contains r))))&&((df.all (fun a=>a==ey||du.contains a))&&([ey,ev,ek].all (fun r=>(ey::[ev,ek]).contains r)))))&&(((((df.all (fun a=>a==ev||dm.contains a))&&([ev,ek].all (fun r=>(ev::[ek]).contains r)))&&((df.all (fun a=>a==ek||ee.contains a))&&(a5 (a6 ni) jx ff ee db)))&&((a5 (a6 0x3c00c12425436c48454066c728858970a88b3cd40e48f6107917928538945d57568d77988d96da85b8dc7dd8e08a1) po kw eb da)&&(a5 (a6 0x817868077c884988a8cb38d7927d38148558968d77988197da85b89c8dd) sd rk c5 c5)))&&((a5 (a6 ks) pb gx dg cy)&&(a5 (a6 ks) 47244820524 ft dg cy)))))&&((((((((a5 (a6 me) mr gx dg cy)&&(a5 (a6 nj) ma ff dm da))&&((a5 (a6 0x4c01c26433447c54864c748860930a78b5cc7cd78e74f4508d15927d35d47158d689771871a75c85d89e8e0) uf ib du db)&&(a5 (a6 0x4c07c17c23431c464558688788840970b48c78d4ce48f5906115d28d365461571675785979a75b85e81f8e1) sc ib du db)))&&((a5 (a6 0x401c14c26433447c51c648860930a78b64c60d54e6cf6d08514d269569681771b89d7de8a1) 238551040 gq dl cy)&&(a5 (a6 0x4c01c23436447c550638968a80b48c4cd50e48f61079159265369461571689771b85d89e8a1) 2928640 gm dl cy)))&&((a5 (a6 la) ue ji df cy)&&(du.all (fun a=>dl.contains a))))&&(((((du.all (fun a=>df.contains a))&&(a5 (a6 lc) ff ff ec db))&&((a5 (a6 0x4c05014825435845c55064874c854958a5cb64c68d60e6cf7107517d28137948558968d77d881979a85b89c8dd) 9817030656 gq df cy)&&(a5 (a6 0x4804c15025435845c54864c750854958a5cb) 187478016 fc df cy)))&&((a5 (a6 lz) ug fc df cy)&&(a5 (a6 0x4805015c25834c45454865c75484c950a58b48c54d58e50f5d04d15935945d55d67988198da89b7dc85d8df8608e18e2) 732868608 gh df cy)))&&((a5 (a6 nj) ma ff df cy)&&(a5 (a6 0x401021431c62882c94cc48d58e5cf5105517d27938948d581685765871a75b7de8a08e1) py kw df cz))))&&(((((a5 (a6 ni) jx ff df cy)&&(a5 (a6 0x20008138268380450520730860978a48b60c68d3ce6cf8505516126d36946557d66d769975b8dc81f8608e1) uf mx c5 c5))&&((a5 (a6 kn) 46182346795 pp c5 c5)&&(a5 (a6 0x5c04c14825435045852c62c82ca74c64d60e6cf6907118d27d379485581689771875a81e8a08e2) gc pp c5 c5)))&&(([et,ey,ev,em,ek].all (fun r=>(et::[ey,ev,em,ek]).contains r))&&([ey,ev,em,ek].all (fun r=>(ey::[ev,em,ek]).contains r))))&&((df.all (fun a=>a==em||eb.contains a))&&(a5 (a6 ij) ex ex cz cy))))&&(((((a5 (a6 jl) jn ex cz cy)&&(a5 (a6 0x3403013824433c440530634738840944a3cb64c60d68e74f6d07116126536947556d671765871b75c7de8e18e2) 822284288 gx cz cy))&&((a5 (a6 0x3003413824033c44452895957987d981a89b85c8dd) sg lp dn da)&&(a5 (a6 vf) 52613550129 lp dn da)))&&((a5 (a6 0x801411421432062c72c82c938c44d44e44f6927536546157166d76586d975a75b81e8df8e08e1) wc tq cz cz)&&(a5 (a6 0x1c04c26437c43452064c750868980a38b38c5ce74f8d051261579669885c81e) 637689894 174762 c5 c5)))&&((a5 (a6 0x10210328828940e40f7927d38948158568d771a71b8608a1) wd jm cz cz)&&(dn.all (fun a=>cz.contains a))))))&&((((((((a5 (a6 ol) lq kf dz da)&&(a5 (a6 0x3003813c23434044453063c734838940a44b51355479881985a7db89c8dd85f860) 38168309760 gi dy db))&&((cz.all (fun a=>a==et||dy.contains a))&&([et,ey,el].all (fun r=>(et::[ey,el]).contains r))))&&((cz.all (fun a=>a==ey||dz.contains a))&&([ey,el].all (fun r=>(ey::[el]).contains r))))&&((cz.all (fun a=>a==el||dn.contains a))&&(a5 (a6 0x8c07412c21435c44458066872c950a38b7cc64d68e74f4d06518927135d571779879981a8db89c7dd85e8df) ex ex dj cy)))&&(((((a5 (a6 0x2805811028837044051c64c75887c964a34b34c5cd40e8cf7507d25538948556d68d76d889971a81b85e8a0) vw nt dt da)&&(a5 (a6 0x6c06417427036846052462c82892ca84c7cd8ce88f8107918927d37948158d685771871a71b75c81e8608e18e2) pw jx dr da))&&((a5 (a6 0x4804c15c25835045452c82892ca48c4cd54e50f5d05915945d55d67987d98da89b81c85d8608e2) mw nt dv da)&&(a5 (a6 0x28058110240370488548728830960a78b54d40e6d08517925d38948557568d789971a81d8df) ox nt dn da)))&&((a5 (a6 0x28010158288370440528748878960a30b40d5ce8cf7506127137147d565675771a81b89f8a0) ke gx dc cy)&&(a5 (a6 0x28040110288358470530728878948a60b60c44d70e8cf5d07517928d38948558566d77596da7db8dc8df860) ri gq dc cy)))&&((a5 (a6 0x2406c13c284454560730878a48b78c70d40e84f8905917535948d671a7dc8a0) mw ps dc cz)&&(a5 (a6 0xc06c13c224354484524660730848a78b54c70d40e48f5908918527538947955d68d76d871a75c7dd85e8e0) 63250341888 jm dc cz))))&&(((((a5 (a6 0x48048118260330478550650768938a80b5cc78d80e74f4508d14d26557967d765875c85d8e2) zb tx dc dw)&&(a5 (a6 0x1407418c22c35c44457466477c86494ca34b5cc70d88e4cf5905917126d38546556566d765879a75b8de8df8e18e2) rg jm dc cz))&&((a5 (a6 0x1405c18c22c37444455c64c77c84c964a34b74c58d88e64f7107117127137945d561675775985a71b8de8df8e18e2) 61218459648 jm dc cz)&&(a5 (a6 0xc06c13c224384454524660730878a48b84c70d40e78f8905915527535948d66d871a7dc8a0) 988520448 jm dc cz)))&&((a5 (a6 0x2406c13c254484560730848a78b48c70d40e54f5908917927538948555d68d771a75c7dd8e0) oy ps dc cz)&&(a5 (a6 kn) ua ly eb da)))&&((a5 (a6 0x3003413c24433844052482c92ca48c4cd54e5cf5105915945955d67987d985a8db81c89d8e08a1) nv jf ed di)&&(a5 (a6 0x2403c16c284454530760878a48b78c40d70e84f8905917928936548557d689771981c81d8e2) uz gx dg cy))))&&(((((a5 (a6 0xc02413c25436c484554654730848960a78b84c78d44e5cf7508d16d26137545957168976d871979a7dd89e85f8e0) 14909440 gq dg cy)&&(a5 (a6 0x2403c15426c484530748860a78b60c40d58e6cf7108916127137146d56567d771a81d89f8a0) jj gx dg cy))&&((a5 (a6 0xc02413c28435446c584684730878948a60b6cc60d44e8cf5d07515525535d489571779885979a7db89c85d8de860) rh gq dg cy)&&(a5 (a6 0x1804811823036047851c64c748834964a7cb34c54d54e6d08517d25d37948557568d77d87998da85b8dc81d81f8e2) 44034162729 nh dg cz)))&&((a5 (a6 0x2c05c18c24437441c64c77c834964a5cb34c54d84e6d04d279461665889a7de) ji jm dg cz)&&(a5 (a6 0x2c07415c24438c460748830978a6cd54e8507927135948558968d771a7dc8a0) 60144451640 15974460 dg cz)))&&((dg.all (fun a=>a==63||da.contains a))&&([63,ig,fd].all (fun r=>(63::[ig,fd]).contains r))))))=AC:=by decide +kernel
abbrev qs:=G d5
abbrev qt:=I d5
abbrev qy:=H d5
abbrev q15:=J d5
abbrev kK:=O (G (G qs))
abbrev kN:=H qt
abbrev kP:=J qy
abbrev kX:=I qs
abbrev kY:=H qs
abbrev kZ:=J qt
abbrev lA:=G qt
abbrev lK:=J q15
abbrev lL:=G q15
abbrev lM:=I q15
abbrev lN:=H q15
abbrev mU:=J qs
abbrev mX:=I qt
abbrev mY:=G qy
abbrev mZ:=I qy
abbrev nE:=H qy
abbrev nS:=G qs
abbrev nX:=O (H kN)
abbrev oP:=O (H kZ)
abbrev oQ:=U (J lA)
lemma c8:(((((((((((dg.all (fun a=>a==ig||ed.contains a))&&([ig,fd].all (fun r=>(ig::[fd]).contains r)))&&((dg.all (fun a=>a==fd||eb.contains a))&&([fd].all (fun r=>(fd::[]).contains r))))&&((a5 (a6 vf) fh fh dc dg)&&(a5 (a6 lh) 63250104378 kf dt da)))&&((dr.all (fun a=>dh.contains a))&&(a5 (a6 0x1002814025838847052863484c97ca64b88c7cd88e48f7906117927d389489581669771871a71b8dc81e8a1) uc kf dv da)))&&(((((a5 (a6 0x28010140270388458528730860978a48b60c70d3ce6cf8505517928937146557d68977987d97da75b8dc89d85f8a0) lk ft dc cy)&&(a5 (a6 0x28010140270358488528730860948a78b60c70d3ce6cf5508515937146557d779889985a75b7dc8dd89f8e0) io ft dc cy))&&((dc.all (fun a=>a==fd||dv.contains a))&&([63,fd,fb,ep].all (fun r=>(fd::[63,fb,ep]).contains r))))&&((dc.all (fun a=>a==63||dd.contains a))&&([63,fb,ep].all (fun r=>(63::[fb,ep]).contains r))))&&((dc.all (fun a=>a==fb||dr.contains a))&&([fb,ep].all (fun r=>(fb::[ep]).contains r)))))&&(((((dc.all (fun a=>a==ep||dt.contains a))&&([ep].all (fun r=>(ep::[]).contains r)))&&((a5 (a6 0x7406416c26837046056066476886c970a74b8cc7cd84e80f8907917526536d4695716617) 40349356032 lp ea da)&&(a5 (a6 0x8407c18028838c47858867c78088c978a84b6cc64d68e70f7506115525955d671875b8de8e18e2) 7635496960 jm dh cz)))&&((ea.all (fun a=>dq.contains a))&&(ea.all (fun a=>dh.contains a))))&&((a5 (a6 0x3805018022036848054465c78c82c974a80b3cc54d84e80f6d08d18128137948d56168576d86d989a75b89d8de81f) je mh dt ea)&&(a5 (a6 0x1011021432872882c978c88d7ce8cf8108517928138948557d68d77987d981a8db89c85d89f8a0) ri gx cy cy))))&&(((((a5 (a6 la) ue ji dm da)&&(a5 (a6 0x2001c12822432c41858067c78888498ca78b68c64d70e6cf7506115125945d671875a8de8e08e2) 460173339 wh dv dm))&&((a5 (a6 nk) mo ji dn da)&&(a5 (a6 0x48130218360478530650738838968a80b60c58d40e68f7108915945956567d771b85d8a08a1) xo nh dc cz)))&&((a5 (a6 0x3014821837846053063474c83497ca64b78c40d58e7cf8907117927d35548958566d779885989a7db81c89d81f8e2) 426086400 nh dc cz)&&(a5 (a6 0xc03c16c22438445456c638768868980a50b84c40d70e80f8905916928536146d579669781889989a71b7dc85d7de8608e2) 460173312 jm dc cz)))&&((a5 (a6 ku) mo jm dc cz)&&([63,ig,fd,fb,ep].all (fun r=>(fb::[63,ig,fd,ep]).contains r)))))&&(((((((([63,ig,fd,ep].all (fun r=>(63::[ig,fd,ep]).contains r))&&(dc.all (fun a=>a==ig||dn.contains a)))&&(([ig,fd,ep].all (fun r=>(ig::[fd,ep]).contains r))&&([fd,ep].all (fun r=>(fd::[ep]).contains r))))&&((a5 (a6 0x6407416c26037046851c62c72482c934c44d3ce44f4d25d35545d575869975a75b7de8df8608e1) 620908581 ft dh cy)&&(a5 (a6 ka) ud mz dr ea)))&&((a5 (a6 0x2c05c17424438c448760830978a54d6ce8506547d681c) mr gx dj cy)&&(a5 (a6 0x2c08c15c24437441c67c74c834964a8cb34c84d54e6d04d28136967d879981a85b7dc8dd89f) lp ft dj cy)))&&(((((a5 (a6 lg) 54761041971 nv dt de)&&(a5 (a6 0x2c01c12822032441858c67c788880984a78b74c64d70e68f6d06115d25945956da71b8de) ud mh dv dm))&&((a5 (a6 0x28010158270388440528748860978a30b40d5ce74f8d07928938946557d68d77987d989a89b81c8dd81f8a1) os gx dc cy)&&(a5 (a6 0x4813021837846054864c73484c97ca64b78c58d40e7cf8907116125d37146558d675779871989a8db81c89d81f8a1) 835129344 nh dc cz)))&&(([63,ig,fd,fb,ep].all (fun r=>(63::[ig,fd,fb,ep]).contains r))&&([ig,fd,fb,ep].all (fun r=>(ig::[fd,fb,ep]).contains r))))&&(([fd,fb,ep].all (fun r=>(fd::[fb,ep]).contains r))&&([fb,ep].all (fun r=>(ep::[fb]).contains r)))))&&((((([fb].all (fun r=>(fb::[]).contains r))&&(a5 (a6 0x3c06c124254484538668750a80b60d4907917138977dd) ex ex dg cy))&&((a5 (a6 kt) jn ex dq cy)&&(a5 (a6 li) ex ex dl cy)))&&((a5 (a6 se) ex ex dp cy)&&(a5 (a6 0x10028158288370440558620750880968a38b68c50d4ce7cf6505117125937147956166976588db75c89e81f8a08e2) jy nv dn de)))&&((a5 (a6 kj) fg fo dg cy)&&(ed.all (fun a=>dg.contains a)))))&&(((((a5 (a6 ij) jz fc dz da)&&(a5 (a6 ij) ib ib dy db))&&(([et,ey,em,el].all (fun r=>(et::[ey,em,el]).contains r))&&([ey,em,el].all (fun r=>(ey::[em,el]).contains r))))&&((cz.all (fun a=>a==em||ed.contains a))&&(a5 (a6 gv) fo fg dp cz)))&&((dr.all (fun a=>dc.contains a))&&(a5 (a6 0x7406416c26036847052c62482c92ca5cc4cd54e48f5105918d27d385479581689771871a75b75c81e8e08a18e2) rj jf dh cy)))))&&((((((((a5 (a6 0x6007416c27036446852c72482892ca60c68d70e64f7506d17928d38548957d68176d96da75b75c81f8a08a18e2) io jk c5 c5)&&(eg.all (fun a=>dj.contains a)))&&((eg.all (fun a=>dh.contains a))&&(a5 (a6 0x6c06416827037446052462892ca3cc40f4508527d38148958d679771875b89e8e1) kv gi ef db)))&&((ei.all (fun a=>dp.contains a))&&(a5 (a6 0x6406816c26037047451c620724868c6cd60e64f7107517d28138547958968d76d86d96da81e85f) iw gq dh cy)))&&((a5 (a6 0x7406416826036c47052c62c92ca5cc4cd50e48f5505915925d571875b8de8e18e2) ll gm dh cy)&&(a5 (a6 0x7406c16426036847052c62472482c92ca5cc54d4ce48f5105915925935545d57187196da75b8de85f8608e18e2) 698613801 fc dh cy)))&&(((((dh.all (fun a=>a==et||ei.contains a))&&(dh.all (fun a=>a==em||ef.contains a)))&&((dh.all (fun a=>a==ek||eg.contains a))&&([el,ek].all (fun r=>(ek::[el]).contains r))))&&((dh.all (fun a=>a==el||dr.contains a))&&(a5 (a6 kj) fg fo dl dh)))&&((h5 ex 10 14 cy)&&(h5 pa 10 14 dx))))&&(((((h5 ex 10 14 cz)&&(h5 fz 12 14 df))&&((h5 ex 10 14 dh)&&(h5 ex 10 14 dw)))&&((h5 ex 10 14 dp)&&(h5 ex 10 14 dl)))&&((h5 jn 10 14 dq)&&(h5 ex 10 14 dg))))&&(((((h5 fj 12 14 dc)&&(h5 ex 10 14 dj))&&((h5 ma 10 14 db)&&(h5 wj 10 14 ej)))&&((h5 ex 10 14 dy)&&(dy.all (fun a=>cz.contains a))))&&((h5 ff 10 14 ec)&&(h5 ex 10 14 ei)))))&&((((((((ei.all (fun a=>dh.contains a))&&(h5 ex 10 14 (B 3999)))&&(((B 3999).all (fun a=>dw.contains a))&&(h5 ex 10 14 dk)))&&((h5 67628691328 12 14 (B 3965))&&((B 3965).all (fun a=>dx.contains a))))&&((h5 ex 10 14 dz)&&(dz.all (fun a=>cz.contains a))))&&(((((h5 fz 12 14 du)&&(h5 ex 10 14 (B 3951)))&&(((B 3951).all (fun a=>dh.contains a))&&(h5 ex 10 14 (B 3935))))&&(((B 3935).all (fun a=>dw.contains a))&&(h5 jn 10 14 di)))&&((h5 pa 10 14 (B 3837))&&((B 3837).all (fun a=>dx.contains a)))))&&(((((h5 jn 10 14 (B 3835))&&((B 3835).all (fun a=>cz.contains a)))&&((h5 ma 10 14 dm)&&(h5 jn 10 14 ea)))&&((h5 jn 10 14 (B 3807))&&((B 3807).all (fun a=>dw.contains a))))&&((h5 nt 9 14 da)&&(h5 pa 10 14 (B 3581)))))&&((((((B 3581).all (fun a=>dx.contains a))&&(h5 ex 10 14 ed))&&((ed.all (fun a=>cz.contains a))&&(h5 po 10 14 eb)))&&((h5 ex 10 14 ef)&&(ef.all (fun a=>dh.contains a))))&&((h5 ex 10 14 (B 3551))&&((B 3551).all (fun a=>dw.contains a))))))=AC:=by decide +kernel
abbrev ql:=J c8
abbrev qu:=G c8
abbrev qz:=I c8
abbrev q17:=H c8
abbrev jR:=G ql
abbrev jU:=I ql
abbrev kO:=G qu
abbrev kQ:=J ql
abbrev lB:=J qu
abbrev lD:=J qz
abbrev lO:=H q17
abbrev lP:=I q17
abbrev lQ:=G q17
abbrev lR:=J q17
abbrev lZ:=H qu
abbrev nB:=H ql
abbrev nC:=I qu
abbrev nF:=G qz
abbrev nH:=H qz
abbrev nI:=I qz
abbrev nT:=U (H jR)
abbrev nV:=U (J jU)
abbrev nW:=U (G jR)
abbrev nY:=U (I jR)
abbrev oA:=U (H kQ)
abbrev oI:=I jU
abbrev oS:=O (J lB)
abbrev oT:=O (J jU)
lemma i8:((((((((h5 gg 11 14 dd)&&(h5 57811623232 11 14 (B 3069)))&&(((B 3069).all (fun a=>dx.contains a))&&((h5 ox 9 14 dn)&&(h5 mw 9 14 dv))))&&((h5 pw 10 14 dr)&&(h5 vw 9 14 dt)))&&((h5 ex 10 14 de)&&((h5 pa 10 14 (B 2045))&&((B 2045).all (fun a=>dx.contains a)))))&&(((((h5 ex 10 14 (B 2043))&&((B 2043).all (fun a=>cz.contains a)))&&((h5 jx 10 14 ee)&&((h5 ex 10 14 eg)&&(h5 ex 10 14 (B 2015)))))&&(((B 2015).all (fun a=>dw.contains a))&&((a5 (a6 0x401c14c23436447c54c620750838968a80b50c4cd48e50f61079165269359461571689769871b85d7de81f8a08a1) 45067 gm dl cy)&&(a5 (a6 0x1c03426434c47c530860948a78b60c64d3ce6cf5508516126536d46956d68177987d985a75b81c8dd8608e2) uh ga dl cy))))&&((a5 (a6 vg) zk jk c5 c5)&&((a5 (a6 0x401c14c23436447c51c648830960a78b4cc48d50e50f69081165261359469571689765871b85d7de8a08a1) 15441978 ki dl cy)&&(a5 (a6 0x401c17c23434c46451c678830948a60b7cc78d80e80f5106914d28948957177987d985a81b89c81d7de8e0) ox ki dl cy)))))&&(((((a5 (a6 iz) 15708219 12513327 dl dl)&&(h5 fj 13 14 (B 3964)))&&(((B 3964).all (fun a=>dk.contains a))&&((a5 (a6 kq) sh gi di db)&&(a5 (a6 0x800811431442062072c92ca80c78d7ce8cf8508915125135d55d669869975b75c7de81f8a18e2) 40349356069 ib di db))))&&((a5 (a6 kt) mg ib di db)&&((a5 (a6 oi) pr jy dq cz)&&(a5 (a6 0x8008c17c27838448852062c72c82c92ca7cc88d8ce80f7908515125d35d45d55d68d885989a7db81c79d89e89f8608e1) 39728599077 fc c5 c5))))&&((h5 mf 13 14 (B 3836))&&(((B 3836).all (fun a=>di.contains a))&&(a5 (a6 0x1001011021432862872882c958c48d4ce5cf5105518927937d48d581685771871971a75b7de81f8a08e1) 939753528 gi dd db)))))&&(((((a5 (a6 0x1c07c26434c434578860948a30b60c64d84e6cf5506d18947157178da75b8e1) xa mn dc df)&&(a5 (a6 nm) mq nl dd di))&&((a5 (a6 iu) 32220119070 ts dd dd)&&((a5 (a6 lg) ry nf dd db)&&(a5 (a6 0x400811021031c62072882894cc50d58e48f5505d17d28138947958568d789885979a81b7dc8dd85e85f8608a1) 23628087318 nl dd di))))&&((a5 (a6 ka) va nl dd di)&&((a5 (a6 ja) 402751512 ga cy cy)&&(h5 vp 14 14 (B 3068)))))&&(((B 3068).all (fun a=>dd.contains a))&&((h5 jw 11 14 (B 2044))&&((B 2044).all (fun a=>de.contains a))))))=AC:=by decide +kernel
abbrev kR:=G i8
abbrev kS:=H i8
abbrev kT:=I i8
abbrev lE:=J i8
lemma l4:((((((((e7 gq 3162120 32772 255 0 0 4 Wb)&&(e7 ft 33693736 671121410 gl 32 33 6 Wc))&&((e7 vm 70402088 679510020 ez fq 0x8e38618e3 8 Wd)&&(e7 ga 33562632 134250498 511 0 0 4 Ur)))&&((e7 oz 18576572448 37053267987 eo fq 0x9228a28a2 9 Us)&&(e7 gm 16777224 134254593 255 0 0 4 Ut)))&&((e7 mj s7 wt it 0 0 7 Uv)&&(e7 ly um 8421380 it 32 34 7 Vb)))&&(((((e7 ln um 8687621 gj 32 32 8 Vc)&&(e7 gx 139304 32770 255 0 0 3 Ve))&&((e7 nf 2228264 8687617 gl 32 33 5 Vf)&&(e7 ln um 8687621 gj 32 34 8 Vg)))&&((e7 gx 139304 32770 255 0 0 4 Vi)&&(e7 jk yg 557062 gl 0 0 5 Vo)))&&((e7 mx 35790888 680034306 gj jd 0x861861 7 Vq)&&(e7 xd 27128823816 134254609 ez 32 32 8 Vu))))&&(((((e7 ib 9714016264 2281738243 gj jt 0x23863 8 Vw)&&(e7 nl 1073152 790535 it 0 0 3 Kr))&&((e7 js xt ym ez 2080 2210 6 Ks)&&(e7 mz zq zi eu ic 0x248a3962 9 Kt)))&&((e7 je xh yl eu ic 0x228e1923 8 Kv)&&(e7 nn 118644736 546050048 ez 0 0 5 Kx)))&&((e7 ki 9750708232 4429447173 ez 2080 2210 7 Ky)&&(e7 rk 8712 32898 511 0 0 3 Kz))))&&(((((e7 lp 9663807528 34359775233 gl 32 33 6 La)&&(e7 kf 9680584744 35030863873 gj jd 0x8618e3 8 Lb))&&((e7 gi 9680453672 35030827009 gl jt 0x228a2 7 Le)&&(e7 vc 3145736 262149 511 0 0 3 Li)))&&((e7 jy xk yn gj fq 0x8638e3923 8 Lj)&&(e7 kw xf wx eo ic 0x22863962 10 Ln)))&&((e7 ma 87179304 679776261 eu fl 0x258669a38e5961 10 Lp)&&(e7 sj 19005480 679776257 ez jt 0x238a2 7 Lv))))=AC:=by decide +kernel
abbrev mC:=J l4
abbrev mE:=G l4
abbrev mF:=I l4
abbrev mG:=H l4
lemma l5:((((((((e7 vb 3162120 299013 gl 32 32 4 Lw)&&(e7 jw xp wr eu iv vi 11 Lz))&&((e7 ly um 8421380 it 0 0 5 Mb)&&(e7 pk 27135049736 134479889 ms 32 32 6 Mc)))&&((e7 ph 27203207176 4429447189 iq fl 0x218628a28a28e2 8 Md)&&(e7 wk 9666822184 wt gj jt 0x248e3 8 Mf)))&&((e7 ps 3301416 8945670 ez gb 0x8618e38e38e3 8 Mg)&&(e7 jx 9750708264 39334445061 eu fl 0x258618e39a5965 10 Mh)))&&(((((e7 jw xp wr eu gb 0x9638e38a3966 10 Mj)&&(e7 nx 1158676512 39200227333 ez fq 0x8e18e38e1 8 Mm))&&((e7 zf 117596192 536875015 ez 2080 2144 6 Mp)&&(e7 mn xl yk eo jd 0x8618e3 8 Mq)))&&((e7 py 103964712 680034310 eo fl 0x258e59668e2964 10 Mt)&&(e7 jm zr zj ez 32 32 7 Mv)))&&((e7 tb 26112901160 39334215700 km lj 0x238e39219a69a69a6 11 Mw)&&(e7 wg 8693899304 41482223622 fa gb 0x8638e39a69a5 11 Nd))))&&(((((e7 lu xq s4 eo 32 33 8 No)&&(e7 xm 18644819968 s4 en 32 32 9 Np))&&((e7 pv yg 823303 ez jt 0x22860 6 Nq)&&(e7 zm 120610824 135041031 eu ic 0x228e2962 9 Nr)))&&((e7 pp 9666846728 6443274247 eo fq 0x8229228a1 8 Ns)&&(e7 wz 26850975752 6443274263 fa fq 0x8638638e1 10 Nt)))&&((e7 ob xe yj ew kb 0x8628a59a58e78e3 12 Nu)&&(e7 vu 26843750440 36507258899 ju ic 0x21865962 10 Nw))))&&(((((e7 ji xi wy ez jt 0x228a0 7 Ny)&&(e7 tq 25777233920 6443008000 ms jd 0x8228a2 7 Nz))&&((e7 kw xf wx eo fl 0x21862924924924 9 Oa)&&(e7 zn 103833608 134774790 ez ic 0x208a28a0 6 Ob)))&&((e7 mn xl yk eo fq 0x8a28a4862 9 Od)&&(e7 wu 1073881120 36516401155 ms 32 32 6 Oe)))&&((e7 jo s7 wo vo 2080 2145 6 Of)&&(e7 nh yh 8912902 gl 32 33 5 Og))))=AC:=by decide +kernel
abbrev mJ:=J l5
abbrev mN:=G l5
abbrev mS:=I l5
abbrev mT:=H l5
lemma l6:((((((((e7 oj yh 9179143 ez 2080 2081 6 Oh)&&(e7 pv yg 823303 ez 32 32 7 Oj))&&((e7 je xh yl eu kb 0x8618a4924924922 9 Ok)&&(e7 9318435 139296 9179139 it 32 32 4 Om)))&&((e7 xg xj 262161 it 32 32 4 On)&&(e7 oj yh 9179143 ez jt 0x238a2 7 Oo)))&&((e7 tx 26849902600 299025 ez 32 33 7 Op)&&(e7 mh yq wn eu gb 0x921863924924 9 Oq)))&&(((((e7 yr 2236456 9211907 ez 32 33 7 Ot)&&(e7 tj 1124212768 37053272067 0x3fffffffffffff 2080 2145 9 Ou))&&((e7 jo s7 wo vo 32 32 8 Ow)&&(e7 nt 8593227816 38663127044 ez gb 0x922925924921 9 Pb)))&&((e7 174762 141864 32898 it 32 32 4 Ph)&&(e7 jm zr zj ez 2080 2209 7 Pi)))&&((e7 15974460 7553064 8421396 ms jd 0x861821 6 Pv)&&(e7 mh yq wn eu jd 0x862921 9 Qb))))&&(((((e7 ji xi wy ez jd 0x8e48e3 8 Qd)&&(e7 wh 8693899264 41482223616 eu 32 32 9 Qe))&&((e7 mz zq zi eu jd 0x8a38e1 9 Qj)&&(e7 nv 9665904680 34368425985 gj jd 0x8638e3 8 Ql)))&&((e7 vt 26850041896 36516433939 fa lj 0x238e49a68a58a1964 11 Jk)&&(e7 12513327 3301416 9211911 ju 32 32 8 Jl)))&&((e7 jy xk yn gj 2080 2080 7 Jn)&&(e7 mf tw wq ew ir ve 13 Jo))))&&(((((e7 nl 1073152 790535 it 0 0 4 Jp)&&(e7 ts xj 2148270099 gj 32 32 5 Jq))&&((e7 tp 27236761608 6577455127 en gb 0x924861924921 10 Jr)&&(e7 js xt ym ez jt 0x228a1 7 Js)))&&((e7 lu xq s4 eo ik 0x219248e3923 9 Jt)&&(e7 vz 18259075104 40811368471 en fl 0x219668a49a2966 11 Ju)))&&((e7 ob xe yj ew fl 0x278a19639e78e6 12 Jv)&&(e7 vp 27236982824 41482489879 ow nd za 14 Jw))))=AC:=by decide +kernel
abbrev mV:=J l6
abbrev mW:=G l6
abbrev nA:=I l6
abbrev nG:=H l6
lemma e5:(((((((n3 fc 50339848 zp gl)&&(n3 gh tz ti ez))&&(n3 jf 87048200 zo gj))&&((n3 fh oe oa eo)&&(n3 ff oq ny eu)))&&((((n3 fe ky lx en)&&((n3 fg od ot eo)&&(n3 ex s3 rr eu)))&&(n3 gy rv rs en))&&((n3 fo rx rt eo)&&(n3 ip uw tn ju))))&&((((n3 fu pl pf en)&&((n3 fy pm pe ew)&&(n3 gp ru rp fa)))&&(n3 gc s2 rq eo))&&((n3 gg rz rn en)&&(n3 c7 tv wm fi))))&&((((n3 ix xr wv eo)&&((n3 gu s6 rl en)&&(n3 fz rb pc er)))&&(n3 ia ty tm eo))&&((n3 fm og nz fa)&&(n3 fj kx lr er))))=AC:=by decide +kernel
abbrev qx:=G e5
abbrev q16:=H e5
abbrev q18:=H (J e5)
abbrev q1a:=I e5
abbrev jT:=H q16
abbrev kF:=G q1a
abbrev kG:=G q16
abbrev kI:=U (G qx)
abbrev kU:=J e5
abbrev kW:=U (H q1a)
abbrev lC:=J qx
abbrev lU:=O (G qx)
abbrev lV:=U (H qx)
abbrev mA:=U q18
abbrev mB:=O q18
abbrev nN:=J q1a
abbrev nQ:=O (H qx)
abbrev nU:=U jT
abbrev nZ:=O jT
abbrev oF:=I q1a
abbrev oG:=U kF
abbrev oH:=O kG
abbrev oN:=I qx
abbrev oO:=O kF
abbrev oR:=U kG
abbrev oU:=I q16
lemma g6:((((((((((d8 fc 0 0 6 Uq)&&(d8 gh jt 0x218e1 8 Uu))&&(d8 gh 32 32 8 Uw))&&(d8 gh 32 32 8 Ux))&&((((d8 gh jd 0x8e3861 8 Uy)&&(d8 jf jt 0x238e1 8 Uz))&&(d8 fh 32 32 9 Va))&&(d8 fh 32 32 9 Vd)))&&((((d8 fh 32 32 9 Vh)&&(d8 fh gb 0x924924924922 9 Vj))&&(d8 ff 32 32 9 Vk))&&(d8 ff 32 33 9 Vl)))&&((((d8 ff 32 33 9 Vm)&&(d8 ff 32 32 9 Vn))&&(d8 fc 0 0 5 Vp))&&(d8 ff fq 0x864924924 9 Vr)))&&(((((((d8 fe 32 33 10 Vs)&&(d8 fc 2080 2210 7 Vt))&&(d8 fe 32 33 10 Vv))&&(d8 fg 32 32 9 Vx))&&((((d8 fe 32 32 10 Kq)&&(d8 fe 32 32 10 Ku))&&(d8 fe ic 0x218e5963 10 Kw))&&(d8 ex ik 0x218668a5963 10 Lc)))&&((((d8 ex ik 0x218a18e3965 10 Ld)&&(d8 ex fq 0x8a18658e3 10 Lf))&&(d8 ex fq 0x8618e3962 10 Lg))&&(d8 ex ye yd 10 Lh)))&&((((d8 fg ic 0x218e58a2 10 Lk)&&(d8 gy 32 32 11 Ll))&&(d8 gy fq 0x8a38a19a6 11 Lm))&&(d8 gy 32 32 11 Lo))))&&(((((((d8 gy 32 32 11 Lq)&&(d8 fo gb 0x8a28a2924922 9 Lr))&&(d8 ip 32 32 9 Ls))&&(d8 ip 32 33 9 Lt))&&((((d8 ip 32 32 9 Lu)&&(d8 ip ik 0x24864924922 9 Lx))&&(d8 gy yv yu 11 Ly))&&(d8 fu 32 32 12 Ma)))&&((((d8 fu kb 0x9a68a39628e49a6 11 Me)&&(d8 fu 32 32 11 Mi))&&(d8 fu 32 32 11 Mk))&&(d8 fu 32 32 11 Ml)))&&((((d8 fu iv vk 11 Mn)&&(d8 fy 32 33 12 Mo))&&(d8 gp lj 0x268a68e49248639a6 11 Mr))&&(d8 fy 32 32 12 Ms))))&&(((((((d8 fy 32 33 12 Mu)&&(d8 fy 32 32 12 Mx))&&(d8 gc 32 33 9 My))&&(d8 gc jt 0x228e2 9 Mz))&&((((d8 gc jd 0x8a3922 9 Na)&&(d8 gc 32 33 9 Nb))&&(d8 gc ik 0x229249248e2 9 Nc))&&(d8 fy 32 32 12 Nf)))&&((((d8 fy xw xv 12 Ng)&&(d8 gg 32 32 12 Nh))&&(d8 gg gb 0x9258a68a59a6 11 Ni))&&(d8 gg 32 32 11 Nj)))&&((((d8 gg 32 32 11 Nk)&&(d8 jf 2080 2080 6 Nl))&&(d8 gg nd yz 11 Nm))&&(d8 ff ik 0x23862865925 10 Nn))))=AC:=by decide +kernel
abbrev jV:=J g6
abbrev jW:=G g6
abbrev jX:=I g6
abbrev jY:=H g6
lemma g9:((((((((d8 c7 fq 0x8638e38a2 14 Nv)&&((d8 c7 jd 0x8e38e3 14 Nx)&&(d8 fg ik 0x218218a28a4 8 Oc)))&&((((d8 ix ic 0x228638a3 8 Oi)&&(d8 gu 2080 2081 10 Ol))&&(d8 gu 32 32 10 Os))&&(d8 gu 32 32 10 Ov)))&&((d8 gu 32 33 10 Ox)&&((d8 gu fl 0x238e49259638e4 10 Oy)&&(d8 fz 32 33 12 Oz))))&&((((d8 fz 32 33 12 Pa)&&(d8 ff 32 32 10 Pc))&&(d8 fz 32 33 12 Pd))&&(d8 fz fl 0x249e78e38a79a5 12 Pe)))&&(((((d8 fz 32 33 12 Pf)&&((d8 fz iv vj 12 Pg)&&(d8 ia ic 0x218628a4 9 Pj)))&&((((d8 ia 32 32 9 Pk)&&(d8 ia 32 33 9 Pl))&&(d8 ia fl 0x219219249238e1 9 Pm))&&(d8 fm 32 32 10 Pn)))&&((d8 fj 32 34 12 Po)&&((d8 fj 32 33 12 Pp)&&(d8 fj 32 34 12 Pq))))&&((((d8 fj 32 34 12 Pr)&&(d8 fj 32 32 12 Ps))&&(d8 fh 32 33 9 Pt))&&(d8 fh 32 32 9 Pu))))&&(((((d8 fh kb 0x8a18e4924924923 9 Pw)&&((d8 gp 32 33 10 Px)&&(d8 gp 32 32 10 Py)))&&((((d8 gp 32 33 10 Pz)&&(d8 gp fq 0x8e3865924 10 Qa))&&(d8 fe 32 32 10 Qc))&&(d8 fe 32 32 10 Qf)))&&((d8 fe 32 33 10 Qg)&&((d8 fe 32 32 10 Qh)&&(d8 fe fq 0x8a2924861 10 Qi))))&&((((d8 fm 32 32 10 Qk)&&(d8 ix 32 32 9 Qm))&&(d8 fm 32 32 10 Qn))&&(d8 fm 32 32 10 Qo))))&&(((((d8 fm 32 32 10 Qp)&&((d8 fm gb 0x9258a1865964 10 Qq)&&(d8 fj gf uy 12 Qr)))&&((((d8 fg 32 32 9 Qs)&&(d8 fg 32 33 9 Qt))&&(d8 fg 32 32 9 Qu))&&(d8 fg fq 0x9249228e2 9 Qv)))&&((((d8 fo ic 0x248a28a3 9 Qw)&&(d8 jf 32 32 7 Qx))&&(d8 fo ic 0x23864962 9 Qy))&&(d8 fo 32 33 9 Qz)))&&((((d8 fo ik 0x22924924922 9 Ra)&&(d8 ix jt 0x21862 8 Ji))&&(d8 fm fl 0x22866924922925 11 Jj))&&(d8 fj gf ux 13 Jm))))=AC:=by decide +kernel
abbrev kA:=H g9
abbrev kB:=J g9
abbrev kC:=G g9
abbrev kD:=I g9
set_option maxHeartbeats 0 in
lemma r4:(((((((b9 gq 3162120 32772 255 0 0 4 [] Wb cy)&&(b9 ft 33693736 671121410 gl 32 33 6 [] Wc cy))&&(b9 vm 70402088 679510020 ez fq 0x8e38618e3 8 [] Wd cy))&&(b9 fc 50339848 zp gl 0 0 6 [] Uq cy))&&((((b9 ga 33562632 134250498 511 0 0 4 [] Ur cy)&&(b9 oz 18576572448 37053267987 eo fq 0x9228a28a2 9 [] Us cy))&&(b9 gm 16777224 134254593 255 0 0 4 [] Ut cy))&&(b9 gh tz ti ez jt 0x218e1 8 [] Uu dd)))&&((((b9 mj s7 wt it 0 0 7 [] Uv db)&&(b9 gh tz ti ez 32 32 8 [el] Uw di))&&(b9 gh tz ti ez 32 32 8 [ev,el] Ux db))&&(b9 gh tz ti ez jd 0x8e3861 8 [et,ev,el] Uy cy)))&&((((b9 jf 87048200 zo gj jt 0x238e1 8 [] Uz di)&&(b9 fh oe oa eo 32 32 9 [] Va dd))&&(b9 ly um 8421380 it 32 34 7 [] Vb da))&&(b9 ln um 8687621 gj 32 32 8 [] Vc da)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((b9 fh oe oa eo 32 32 9 [el] Vd da)&&(b9 gx 139304 32770 255 0 0 3 [] Ve c5))&&(b9 nf 2228264 8687617 gl 32 33 5 [] Vf db))&&(b9 fh oe oa eo 32 32 9 [em,el] Vh db))&&((((b9 gx 139304 32770 255 0 0 4 [] Vi cy)&&(b9 ff oq ny eu 32 32 9 [] Vk de))&&(b9 ff oq ny eu 32 33 9 [ek] Vl da))&&(b9 ff oq ny eu 32 33 9 [em,ek] Vm di)))&&((((b9 ff oq ny eu 32 32 9 [ev,em,ek] Vn db)&&(b9 jk yg 557062 gl 0 0 5 [] Vo c5))&&(b9 fc 50339848 zp gl 0 0 5 [] Vp c5))&&(b9 mx 35790888 680034306 gj jd 0x861861 7 [] Vq c5)))&&((((b9 fe ky lx en 32 33 10 [] Vs dd)&&(b9 fc 50339848 zp gl 2080 2210 7 [] Vt da))&&(b9 xd 27128823816 134254609 ez 32 32 8 [] Vu da))&&(b9 fe ky lx en 32 33 10 [el] Vv da)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((b9 ib 9714016264 2281738243 gj jt 0x23863 8 [] Vw db)&&(b9 fg od ot eo 32 32 9 [] Vx db))&&(b9 fe ky lx en 32 32 10 [em,el] Kq db))&&(b9 nl 1073152 790535 it 0 0 3 [] Kr c5))&&((((b9 js xt ym ez 2080 2210 6 [] Ks cy)&&(b9 fe ky lx en 32 32 10 [et,em,el] Ku dk))&&(b9 je xh yl eu ic 0x228e1923 8 [] Kv cy))&&(b9 fe ky lx en ic 0x218e5963 10 [et,ey,em,el] Kw cy)))&&((((b9 nn 118644736 546050048 ez 0 0 5 [] Kx c5)&&(b9 ki 9750708232 4429447173 ez 2080 2210 7 [] Ky cy))&&(b9 rk 8712 32898 511 0 0 3 [] Kz c5))&&(b9 lp 9663807528 34359775233 gl 32 33 6 [] La da)))&&((((b9 kf 9680584744 35030863873 gj jd 0x8618e3 8 [] Lb da)&&(b9 ex s3 rr eu ik 0x218668a5963 10 [] Lc de))&&(b9 ex s3 rr eu ik 0x218a18e3965 10 [ek] Ld da))&&(b9 gi 9680453672 35030827009 gl jt 0x228a2 7 [] Le db)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((b9 ex s3 rr eu fq 0x8a18658e3 10 [em,ek] Lf dk)&&(b9 ex s3 rr eu fq 0x8618e3962 10 [ey,em,ek] Lg db))&&(b9 vc 3145736 262149 511 0 0 3 [] Li da))&&(b9 jy xk yn gj fq 0x8638e3923 8 [] Lj da))&&((((b9 fg od ot eo ic 0x218e58a2 10 [] Lk da)&&(b9 gy rv rs en 32 32 11 [] Ll de))&&(b9 gy rv rs en fq 0x8a38a19a6 11 [ek] Lm dd))&&(b9 kw xf wx eo ic 0x22863962 10 [] Ln da)))&&((((b9 gy rv rs en 32 32 11 [el,ek] Lo da)&&(b9 ma 87179304 679776261 eu fl 0x258669a38e5961 10 [] Lp db))&&(b9 gy rv rs en 32 32 11 [em,el,ek] Lq db))&&(b9 fo rx rt eo gb 0x8a28a2924922 9 [] Lr cy)))&&((((b9 ip uw tn ju 32 32 9 [] Ls de)&&(b9 ip uw tn ju 32 33 9 [ek] Lt db))&&(b9 ip uw tn ju 32 32 9 [et,ek] Lu da))&&(b9 sj 19005480 679776257 ez jt 0x238a2 7 [] Lv cy)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma y3:(((((b9 vb 3162120 299013 gl 32 32 4 [] Lw c5)&&((b9 fu pl pf en 32 32 12 [] Ma de)&&(b9 ly um 8421380 it 0 0 5 [] Mb c5)))&&((b9 pk 27135049736 134479889 ms 32 32 6 [] Mc c5)&&((b9 fu pl pf en kb 0x9a68a39628e49a6 11 [ek] Me dd)&&(b9 wk 9666822184 wt gj jt 0x248e3 8 [] Mf da))))&&((b9 jx 9750708264 39334445061 eu fl 0x258618e39a5965 10 [] Mh da)&&((b9 fu pl pf en 32 32 11 [el,ek] Mi da)&&(b9 fu pl pf en 32 32 11 [em,el,ek] Mk di))))&&((((b9 fu pl pf en 32 32 11 [ev,em,el,ek] Ml db)&&(b9 nx 1158676512 39200227333 ez fq 0x8e18e38e1 8 [] Mm cy))&&(b9 fy pm pe ew 32 33 12 [] Mo de))&&(b9 zf 117596192 536875015 ez 2080 2144 6 [] Mp cz)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((b9 mn xl yk eo jd 0x8618e3 8 [] Mq df)&&(b9 fy pm pe ew 32 32 12 [ek] Ms dd))&&(b9 py 103964712 680034310 eo fl 0x258e59668e2964 10 [] Mt da))&&(b9 fy pm pe ew 32 33 12 [el,ek] Mu da))&&((((b9 jm zr zj ez 32 32 7 [] Mv cy)&&(b9 fy pm pe ew 32 32 12 [em,el,ek] Mx di))&&(b9 gc s2 rq eo 32 33 9 [] My de))&&(b9 gc s2 rq eo jt 0x228e2 9 [ek] Mz dk)))&&((((b9 gc s2 rq eo jd 0x8a3922 9 [ey,ek] Na da)&&(b9 gc s2 rq eo 32 33 9 [ey,em,ek] Nb db))&&(b9 gc s2 rq eo ik 0x229249248e2 9 [et,ey,em,ek] Nc cy))&&(b9 fy pm pe ew 32 32 12 [ev,em,el,ek] Nf dk)))&&((((b9 gg rz rn en 32 32 12 [] Nh de)&&(b9 gg rz rn en 32 32 11 [el,ek] Nj di))&&(b9 gg rz rn en 32 32 11 [ev,el,ek] Nk db))&&(b9 jf 87048200 zo gj 2080 2080 6 [] Nl c5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma s9:(((((((b9 lu xq s4 eo 32 33 8 [] No dp)&&(b9 xm 18644819968 s4 en 32 32 9 [] Np db))&&(b9 pv yg 823303 ez jt 0x22860 6 [] Nq c5))&&(b9 pp 9666846728 6443274247 eo fq 0x8229228a1 8 [] Ns c5))&&((((b9 vu 26843750440 36507258899 ju ic 0x21865962 10 [] Nw da)&&(b9 ji xi wy ez jt 0x228a0 7 [] Ny cy))&&(b9 tq 25777233920 6443008000 ms jd 0x8228a2 7 [] Nz cz))&&(b9 zn 103833608 134774790 ez ic 0x208a28a0 6 [] Ob c5)))&&((((b9 fg od ot eo ik 0x218218a28a4 8 [] Oc c5)&&(b9 mn xl yk eo fq 0x8a28a4862 9 [] Od cz))&&(b9 wu 1073881120 36516401155 ms 32 32 6 [] Oe cy))&&(b9 jo s7 wo vo 2080 2145 6 [] Of cy)))&&((((b9 nh yh 8912902 gl 32 33 5 [] Og cz)&&(b9 oj yh 9179143 ez 2080 2081 6 [] Oh cz))&&(b9 ix xr wv eo ic 0x228638a3 8 [] Oi cz))&&(b9 pv yg 823303 ez 32 32 7 [] Oj cz)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((b9 je xh yl eu kb 0x8618a4924924922 9 [] Ok cz)&&(b9 gu s6 rl en 2080 2081 10 [] Ol dj))&&(b9 9318435 139296 9179139 it 32 32 4 [] Om de))&&(b9 xg xj 262161 it 32 32 4 [] On da))&&((((b9 oj yh 9179143 ez jt 0x238a2 7 [] Oo de)&&(b9 gu s6 rl en 32 32 10 [ek] Os dm))&&(b9 yr 2236456 9211907 ez 32 33 7 [] Ot db))&&(b9 gu s6 rl en 32 32 10 [ev,ek] Ov du)))&&((((b9 jo s7 wo vo 32 32 8 [] Ow db)&&(b9 gu s6 rl en 32 33 10 [ey,ev,ek] Ox ec))&&(b9 fz rb pc er 32 33 12 [] Oz ee))&&(b9 fz rb pc er 32 33 12 [ek] Pa eb)))&&((((b9 ff oq ny eu 32 32 10 [] Pc da)&&(b9 fz rb pc er 32 33 12 [em,ek] Pd dm))&&(b9 fz rb pc er fl 0x249e78e38a79a5 12 [ev,em,ek] Pe du))&&(b9 fz rb pc er 32 33 12 [ey,ev,em,ek] Pf ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((b9 174762 141864 32898 it 32 32 4 [] Ph c5)&&(b9 jm zr zj ez 2080 2209 7 [] Pi cz))&&(b9 ia ty tm eo ic 0x218628a4 9 [] Pj dn))&&(b9 ia ty tm eo 32 32 9 [el] Pk dz))&&((((b9 ia ty tm eo 32 33 9 [ey,el] Pl dy)&&(b9 fm og nz fa 32 32 10 [] Pn cz))&&(b9 fj kx lr er 32 34 12 [] Po dt))&&(b9 fj kx lr er 32 33 12 [ep] Pp dr)))&&((((b9 fj kx lr er 32 34 12 [fb,ep] Pq dv)&&(b9 fj kx lr er 32 34 12 [fd,fb,ep] Pr dn))&&(b9 fj kx lr er 32 32 12 [ig,fd,fb,ep] Ps dd))&&(b9 fh oe oa eo 32 33 9 [] Pt eb)))&&((((b9 fh oe oa eo 32 32 9 [fd] Pu ed)&&(b9 15974460 7553064 8421396 ms jd 0x861821 6 [] Pv cz))&&(b9 gp ru rp fa 32 33 10 [] Px dt))&&(b9 gp ru rp fa 32 32 10 [ep] Py dr)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((b9 gp ru rp fa 32 33 10 [63,fb,ep] Pz dv)&&(b9 fe ky lx en 32 32 10 [] Qc dt))&&(b9 ji xi wy ez jd 0x8e48e3 8 [] Qd da))&&(b9 wh 8693899264 41482223616 eu 32 32 9 [] Qe dm))&&((((b9 fe ky lx en 32 32 10 [ep] Qf dv)&&(b9 fe ky lx en 32 33 10 [fd,ep] Qg dn))&&(b9 fe ky lx en 32 32 10 [63,ig,fd,ep] Qh dr))&&(b9 mz zq zi eu jd 0x8a38e1 9 [] Qj ea)))&&((((b9 fm og nz fa 32 32 10 [] Qk dr)&&(b9 nv 9665904680 34368425985 gj jd 0x8638e3 8 [] Ql de))&&(b9 ix xr wv eo 32 32 9 [] Qm dt))&&(b9 fm og nz fa 32 32 10 [fb] Qn dt)))&&((((b9 fm og nz fa 32 32 10 [fb,ep] Qo dv)&&(b9 fm og nz fa 32 32 10 [] Qp cy))&&(b9 fg od ot eo 32 32 9 [] Qs dn))&&(b9 fg od ot eo 32 33 9 [em,el] Qt dz)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma A9:(((((b9 fg od ot eo 32 32 9 [ey,em,el] Qu dy)&&(b9 fo rx rt eo ic 0x248a28a3 9 [] Qw dr))&&((b9 jf 87048200 zo gj 32 32 7 [] Qx cy)&&((b9 fo rx rt eo ic 0x23864962 9 [el] Qy eg)&&(b9 fo rx rt eo 32 33 9 [el,ek] Qz ef))))&&((b9 ix xr wv eo jt 0x21862 8 [] Ji cy)&&((b9 12513327 3301416 9211911 ju 32 32 8 [] Jl dl)&&(b9 jy xk yn gj 2080 2080 7 [] Jn cz))))&&((b9 nl 1073152 790535 it 0 0 4 [] Jp di)&&((b9 ts xj 2148270099 gj 32 32 5 [] Jq dd)&&(b9 js xt ym ez jt 0x228a1 7 [] Js dd))))=AC:=by decide +kernel
lemma s0:V gq cy 4:=e9 (U (J mC)) b7 (J (J r4))
lemma s1:V pu cy 4:=a7 (U (J mD)) s0
lemma i4:V sn cy 4:=a7 (O (J mD)) s0
lemma k8:V ft cy 6:=e9 (O (J mC)) (F i4 b7) (G (J r4))
lemma Wf:V sh cy 6:=a7 (U (G mD)) k8
lemma K3:V ov cy 4:=a7 (U (I mD)) s0
lemma Ap:V ui cy 4:=a7 (O (I mD)) s0
lemma Wg:V vm cy 8:=e9 (U (G mC)) (F s1 (F s0 (F Wf (F (a7 (O (G mD)) k8) (F K3 (F Ap b7)))))) (I (J r4))
lemma m6:V fc cy 6:=e9 (e6 (J kU) (J (J jV))) b7 (H (J r4))
lemma O4:V nr cy 6:=a7 (U (H mD)) m6
lemma O5:V jh cy 6:=a7 (O (H mD)) m6
lemma T7:V sf cy 6:=a7 (U (J oC)) m6
lemma O6:V kg cy 6:=a7 (O (J oC)) m6
lemma z7:V ii cy 6:=a7 (U (G oC)) m6
lemma m3:V ga cy 4:=e9 (O (G mC)) b7 (J (G r4))
lemma z8:V jp cy 4:=a7 (O (G oC)) m3
lemma Ai:V oz cy 9:=e9 (U (I mC)) (F O4 (F O5 (F T7 (F O6 (F z7 (F z8 b7)))))) (G (G r4))
lemma m4:V gm cy 4:=e9 (O (I mC)) b7 (I (G r4))
lemma Fj:V nq dc 4:=a7 (U (I oC)) m4
lemma K1:V kd cy 6:=a7 (O (I oC)) m6
lemma T8:V mj db 7:=e9 (U (H mC)) b7 (J (I r4))
lemma Fk:V mj di 7:=a7 (U (J oJ)) T8
lemma T9:V pg cy 4:=a7 (O (J oJ)) m4
lemma K2:V mm cy 4:=a7 (U (G oJ)) m4
lemma H8:V gh cy 8:=o5 (f6 el q1c (f3 (e6 (G kU) (G (J jV))) (F (b5 q1g z7) (F (b5 qv Fj) (F (b5 q1g K1) b7))) (H (G r4))) (f5 q1f (f6 ev kH (f3 (e6 (G kU) (I (J jV))) (F Fk b7) (G (I r4))) (f5 (U (H oJ)) (f6 et q11 (f3 (e6 (G kU) (H (J jV))) (F T8 b7) (I (I r4))) (f5 (U (I oJ)) (f3 (e6 (G kU) (J (G jV))) (F z7 (F K1 (F T9 (F K2 b7)))) (H (I r4)))))))))
lemma Aj:V ou cy 6:=a7 (O (J oK)) m6
lemma O7:V kl cy 6:=a7 (U (G oK)) m6
lemma U0:V jf di 8:=e9 (e6 (I kU) (G (G jV))) (F (b5 qk Aj) (F (b5 qk K3) (F (b5 qk s0) b7))) (J (H r4))
lemma Vy:V we dd 8:=a7 (U (I oK)) U0
lemma O8:V ly da 7:=e9 (O (H mC)) (F (b5 qh s0) b7) (I (H r4))
lemma Vz:V ln da 8:=e9 (U (J mE)) (F O8 b7) (H (H r4))
lemma Fl:f2 gx 3:=p9 (O (J mE)) b7 (G (J r6))
lemma O9:V nf db 5:=e9 (U (G mE)) (F (f1 4030 (g2 (a7 (O (H oK)) (g3 Fl)))) b7) (I (J r6))
set_option maxHeartbeats 0 in
lemma qe:b9 ln um 8687621 gj 32 34 8 [] Vg db=AC:=by decide +kernel
lemma Ak:V ln db 8:=e9 (O (G mE)) (F O9 b7) qe
lemma U1:V jj cy 4:=a7 (O (J lS)) s0
lemma Fm:V yp cy 4:=a7 (U (G lS)) s0
lemma P0:V ke cy 4:=a7 (O (G lS)) s0
lemma Wa:V wf cy 4:=a7 (U (I lS)) m3
lemma j9:V gx cy 4:=e9 (U (I mE)) b7 (J (G r6))
lemma q5:V il cy 4:=a7 (U (H lS)) j9
set_option maxHeartbeats 0 in
lemma qf:b9 fh oe oa eo gb 0x924924924922 9 [et,em,el] Vj cy=AC:=by decide +kernel
lemma Fn:V fh cy 9:=o5 (f6 el q1c (f3 (e6 mA (I (G jV))) (F Vy b7) (G (H r4))) (f5 q1f (f6 em q10 (f3 (e6 mA (H (G jV))) (F (a7 (U (H oK)) Vz) b7) (J (J r6))) (f5 oL (f6 et q11 (f3 (e6 mA (J (I jV))) (F (a7 (U (J lS)) Ak) b7) (H (J r6))) (f5 (O (H lS)) (f3 (e6 mA (G (I jV))) (F z7 (F K2 (F U1 (F Fm (F P0 (F Wa (F (a7 (O (I lS)) j9) (F q5 b7)))))))) qf)))))))
lemma P1:V sq cy 4:=a7 (O (G lT)) j9
lemma U2:V s5 cy 4:=a7 (U (I lT)) j9
lemma p8:f2 jk 5:=p9 (O (I mE)) b7 (G (I r6))
lemma Al:f2 rd 5:=g2 (a7 (U (H lT)) (g3 p8))
lemma v8:f2 fc 5:=p9 (e6 (J kU) (I (H jV))) b7 (I (I r6))
lemma Am:f2 my 5:=g2 (a7 (U (J qo)) (g3 v8))
lemma H9:f2 mx 7:=p9 (U (H mE)) (F (g2 (a7 (O (I lT)) (g3 p8))) (F Al (F (g2 (a7 (O (H lT)) (g3 v8))) (F Am b7)))) (H (I r6))
set_option maxHeartbeats 0 in
lemma qg:b9 ff oq ny eu fq 0x864924924 9 [et,ev,em,ek] Vr cy=AC:=by decide +kernel
lemma An:V ff cy 9:=o5 (f6 ek jZ (f3 (e6 mB (I (I jV))) (F (a7 (U (G lT)) Vz) b7) (G (G r6))) (f5 q1e (f6 em q10 (f3 (e6 mB (H (I jV))) (F O8 b7) (I (G r6))) (f5 oM (f6 ev kH (f3 (e6 mB (J (H jV))) (F Fk b7) (H (G r6))) (f5 (O (G qo)) (f6 et q11 (f3 (e6 mB (G (H jV))) (F Ak b7) (J (I r6))) (f5 (U (G qo)) (f3 (e6 mB (H (H jV))) (F q5 (F T9 (F s1 (F P1 (F U2 (F (f1 4094 (g2 (a7 (O (J qo)) (g3 H9)))) b7)))))) qg)))))))))
lemma Fo:V vn dd 8:=a7 (O (H qo)) U0
lemma B3:V fc da 7:=e9 (e6 (J kU) (G (J jW))) (F (b5 qh m3) (F (b5 qh m4) b7)) (G (H r6))
lemma Fp:V lm da 7:=a7 (U (J oD)) B3
lemma Fq:V iw dp 4:=a7 (O (J oD)) j9
lemma y4:V ib db 8:=e9 (U (J mF)) (F (b5 q1b m4) (F (b5 q1b m6) (F (b5 kV Fq) b7))) (J (J r7))
lemma S8:f2 nl 3:=p9 (O (J mF)) b7 (H (J r7))
lemma Z1:f2 uj 5:=g2 (a7 (U (I oD)) (g3 p8))
lemma Rc:f2 mq 3:=g2 (a7 (O (I oD)) (g3 S8))
lemma J8:V js cy 6:=e9 (U (G mF)) (F (f1 4094 Rc) (F (f1 4094 (g2 (a7 (U (H oD)) (g3 S8)))) b7)) (J (G r7))
lemma H6:V ll cy 4:=a7 (U (J kE)) m4
set_option maxHeartbeats 0 in
lemma iD:b9 mz zq zi eu ic 0x248a3962 9 [] Kt db=AC:=by decide +kernel
lemma Rd:V je dk 9:=a7 (O (J kE)) (e9 (O (G mF)) (F (b5 q1b O7) (F (f1 4030 S8) (F (f1 4030 Z1) (F (b5 kV (a7 (O (H oD)) J8)) (F (b5 q1b H6) b7))))) iD)
lemma E5:V iw cy 4:=a7 (U (G kE)) s0
lemma E6:V jr cy 4:=a7 (O (G kE)) s0
lemma Dy:V lm cy 6:=a7 (U (I kE)) m6
lemma Re:V uz cy 4:=a7 (O (I kE)) s0
lemma Dz:f2 jz 5:=g2 (a7 (U (H kE)) (g3 v8))
lemma Rf:V je cy 8:=e9 (U (I mF)) (F U1 (F (f1 4094 Rc) (F J8 (F Re (F (f1 4094 Dz) b7))))) (I (G r7))
lemma Rg:f2 nn 5:=p9 (O (I mF)) b7 (J (I r7))
lemma N8:V ki cy 7:=e9 (U (H mF)) (F K3 (F E5 b7)) (G (I r7))
lemma Rh:V kg de 7:=a7 (O (G lF)) B3
lemma x8:f2 rk 3:=p9 (O (H mF)) b7 (I (I r7))
lemma Ri:f2 sk 3:=g2 (a7 (U (I lF)) (g3 x8))
lemma E7:V gi cy 6:=a7 (O (I lF)) k8
lemma Z2:V lp da 6:=e9 (U (J mG)) (F (b5 qh q5) b7) (H (I r7))
lemma E8:V kf da 8:=e9 (O (J mG)) (F (b5 qh E5) (F (b5 qh m4) (F (b5 qh E7) (F Z2 b7)))) (J (H r7))
lemma Rj:V iy da 8:=a7 (O (J nM)) E8
lemma Rk:V iy dk 8:=a7 (U (G nM)) y4
lemma Rl:V lq dk 8:=a7 (O (G nM)) y4
lemma B1:V gi db 7:=e9 (U (G mG)) (F (b5 q1b q5) (F (b5 q1b z8) (F (b5 kV Fq) b7))) (H (H r7))
lemma Ea:V ft dk 7:=a7 (U (I nM)) B1
lemma Eb:V tk cy 4:=a7 (O (H nM)) m4
lemma Ec:f2 oh 5:=g2 (a7 (U (J kM)) (g3 p8))
lemma J9:f2 ml 5:=g2 (a7 (O (J kM)) (g3 v8))
set_option maxHeartbeats 0 in
lemma iE:b9 ex s3 rr eu ye yd 10 [et,ey,em,ek] Lh cy=AC:=by decide +kernel
lemma r3:V ex cy 10:=o5 (f6 ek jZ (f3 (e6 lU (H (G jW))) (F (b5 qp k8) (F (b5 qp z8) (F (b5 qp j9) (F Rh (F (f1 2046 Ri) (F (a7 (U (H lF)) E8) (F (a7 (O (H lF)) E8) b7))))))) (G (H r7))) (f5 q1e (f6 em q10 (f3 (e6 lU (J (I jW))) (F (b5 qh m3) (F (b5 qh q5) (F (b5 qh k8) (F (b5 qh E7) (F E8 (F B3 (F Rj b7))))))) (I (H r7))) (f5 oM (f6 ey nO (f3 (e6 lU (G (I jW))) (F (b5 qi O6) (F (b5 qi m6) (F (b5 qi m3) (F Rk (F Rl (F Ea b7)))))) (J (J r8))) (f5 (U (I kM)) (f6 et q11 (f3 (e6 lU (I (I jW))) (F B1 (F (b5 q1b z8) (F (b5 q1b m6) (F (b5 q1b O6) (F y4 (F (a7 (U (H nM)) y4) b7)))))) (G (J r8))) (f5 (O (G kM)) (f3 (e6 lU (H (I jW))) (F O6 (F j9 (F m4 (F m3 (F i4 (F E5 (F z8 (F q5 (F (f1 4094 Dz) (F (f1 4094 Z1) (F E7 (F m6 (F k8 (F Eb (F (f1 4094 Ec) (F (f1 4094 J9) (F (f1 4094 (g2 (a7 (U (G kM)) (g3 H9)))) b7))))))))))))))))) iE)))))))))
lemma Z3:V vc da 3:=e9 (O (G mG)) b7 (I (J r8))
lemma Rm:V 102425 dg 4:=a7 (O (J nP)) m4
lemma Ed:V jy da 8:=e9 (U (I mG)) (F (b5 qh U1) (F (a7 (O (H kM)) Z3) (F (b5 qm (a7 (U (J nP)) m4)) (F (b5 qm Rm) (F (b5 qm (a7 (U (G nP)) m3)) (F (b5 qm (a7 (O (G nP)) k8)) b7)))))) (H (J r8))
lemma Rn:V fg da 10:=e9 (e6 kI (J (H jW))) (F B3 (F Fp (F (b5 qh U1) (F (b5 qm (a7 (U (H kM)) k8)) (F Ed b7))))) (J (G r8))
lemma Z4:V io dd 7:=a7 (U (H nP)) B1
lemma Ee:V vl dd 8:=a7 (O (H nP)) U0
lemma Ro:V vy da 7:=a7 (U (J mH)) O8
lemma Ef:V kw da 10:=e9 (O (I mG)) (F Fp (F (b5 qh q5) (F (b5 qh E7) (F E8 (F Ro b7))))) (H (G r8))
lemma Rp:f2 zg 3:=g2 (a7 (U (G mH)) (g3 x8))
lemma Rq:V ma db 10:=e9 (U (H mG)) (F Ak (F (b5 q1b m4) (F (b5 q1b H6) (F (b5 q1b O7) (F (b5 q1b Aj) (F (f1 4030 (g2 (a7 (O (J mH)) (g3 x8)))) (F (f1 4030 Rp) (F (b5 kV (a7 (O (G mH)) H8)) (F (b5 kV (a7 (U (I mH)) m3)) b7))))))))) (G (I r8))
lemma Rr:V pw db 10:=a7 (O (I mH)) Rq
lemma Eg:V ns cy 4:=a7 (U (H mH)) m3
lemma Z5:V os cy 4:=a7 (O (H mH)) s0
lemma Eh:V io cy 6:=a7 (U (J mI)) k8
lemma Rs:V mw cy 8:=a7 (O (J mI)) Wg
lemma Rt:V oy cy 8:=a7 (U (G mI)) Wg
lemma Ru:V lk cy 6:=a7 (O (G mI)) k8
lemma Z6:V fo cy 9:=e9 (e6 lV (G (J jX))) (F Eh (F E5 (F E6 (F z8 (F O5 (F E7 (F z7 (F Ru b7)))))))) (H (I r8))
lemma Z7:f2 vb 4:=p9 (U (J mJ)) (F (g2 (a7 (U (H mI)) (g3 Fl))) b7) (U (J y3))
set_option maxHeartbeats 0 in
lemma iF:b9 ip uw tn ju ik 0x24864924922 9 [et,em,ek] Lx cy=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iG:b9 gy rv rs en yv yu 11 [et,em,el,ek] Ly cy=AC:=by decide +kernel
lemma lW:V gy cy 11:=o5 (f6 ek jZ (f3 (e6 oN (G (H jW))) (F (a7 (O (I nP)) Rn) b7) (G (G r8))) (f5 q1e (f6 el q1c (f3 (e6 oN (I (H jW))) (F (b5 q1g P0) (F (b5 q1g E6) (F (b5 q1g Fn) (F Fo (F Z4 (F Ee b7)))))) (I (G r8))) (f5 nJ (f6 em q10 (f3 (e6 oN (H (H jW))) (F Ef b7) (J (I r8))) (f5 nL (f6 et q11 (f3 (e6 oN (J (J jX))) (F Rr b7) (I (I r8))) (f5 (U (G q19)) (f3 (e6 oN (I (G jX))) (F H6 (F P0 (F Dy (F O5 (F z8 (F z7 (F E6 (F Fn (F E5 (F Eg (F Z5 (F Eh (F Rs (F Rt (F Z6 (F (o5 (f6 ek jZ (f3 (e6 nQ (I (J jX))) (F (a7 (U (I mI)) Ed) b7) (J (H r8))) (f5 q1e (f6 et q11 (f3 (e6 nQ (H (J jX))) (F B1 b7) (G (H r8))) (f5 (O (J q19)) (f6 em q10 (f3 (e6 nQ (J (G jX))) (F E8 b7) (I (H r8))) (f5 (U (J q19)) (f3 (e6 nQ (G (G jX))) (F E7 (F H6 (F E5 (F z8 (F q5 (F (e9 (O (H mG)) (F H6 (F m4 (F (f1 4094 (g2 (a7 (O (I mI)) (g3 x8)))) b7))) (H (H r8))) (F (f1 4094 (g2 (a7 (O (H mI)) (g3 Z7)))) b7))))))) iF)))))))) b7)))))))))))))))) iG)))))))))
lemma Rv:V 9699365 dj 4:=a7 (O (I mK)) m4
lemma Rw:V zh cy 4:=a7 (O (J nR)) m3
lemma Rx:V zd dj 4:=a7 (U (G nR)) m3
set_option maxHeartbeats 0 in
lemma iH:b9 jw xp wr eu iv vi 11 [] Lz de=AC:=by decide +kernel
lemma Ei:V jw de 11:=e9 (O (J mJ)) (F (b5 qp H6) (F (b5 qp K2) (F (b5 qp z8) (F (b5 qp T9) (F (b5 qp Eg) (F (a7 (O (I q19)) B3) (F (a7 (U (H q19)) B3) (F (a7 (O (H q19)) B3) (F (a7 (U (J mK)) B3) (F (a7 (O (J mK)) B3) (F (a7 (U (G mK)) B3) (F (b5 q12 (a7 (O (G mK)) m4)) (F (b5 q12 (a7 (U (I mK)) m4)) (F (b5 q12 Rv) (F (b5 q12 (a7 (U (H mK)) m4)) (F (b5 q12 (a7 (O (H mK)) m3)) (F (b5 q12 (a7 (U (J nR)) m3)) (F (b5 qp Rw) (F (b5 q12 Rx) b7))))))))))))))))))) iH
lemma S9:V lv dd 5:=a7 (U (I nR)) O9
lemma Ej:V lk dd 7:=a7 (O (I nR)) B1
lemma Ry:f2 xb 5:=g2 (a7 (O (H nR)) (g3 p8))
lemma Z8:f2 uo 5:=g2 (a7 (U (J mL)) (g3 p8))
lemma T0:f2 kv 5:=g2 (a7 (O (J mL)) (g3 p8))
lemma Rz:f2 xu 5:=g2 (a7 (U (G mL)) (g3 p8))
lemma Sa:f2 ly 5:=p9 (U (G mJ)) b7 (O (O (J y3)))
lemma Z9:f2 pk 6:=p9 (O (G mJ)) (F T0 b7) (U (G y3))
set_option maxHeartbeats 0 in
lemma iI:b9 ph 27203207176 4429447189 iq fl 0x218628a28a28e2 8 [] Md c5=AC:=by decide +kernel
lemma Aa:f2 ph 8:=p9 (U (I mJ)) (F (g2 (a7 (U (G lF)) (g3 Rg))) (F (g2 (a7 (U (H nR)) (g3 Z7))) (F Ry (F Z8 (F T0 (F Rz (F (g2 (a7 (O (G mL)) (g3 Sa))) (F Z9 (F (g2 (a7 (U (I mL)) (g3 Z9))) b7))))))))) iI
lemma Sb:V ze cy 4:=a7 (O (I mL)) m3
lemma Sc:V 11714560 cz 4:=a7 (U (H mL)) j9
lemma Sd:V gq cz 4:=a7 (O (J mM)) s0
lemma Se:V s5 cz 4:=a7 (U (G mM)) j9
lemma Ek:V jk cz 6:=a7 (U (I mM)) k8
lemma iJ:b9 ps 3301416 8945670 ez gb 0x8618e38e38e3 8 [] Mg cz=AC:=by decide +kernel
lemma El:V ps cz 8:=e9 (U (H mJ)) (F Sc (F (a7 (O (H mL)) s0) (F (a7 (U (J mM)) j9) (F Sd (F Se (F (a7 (O (G mM)) j9) (F Ek (F (a7 (O (I mM)) k8) b7)))))))) iJ
lemma Em:V jx da 10:=e9 (O (H mJ)) (F (b5 qh K3) (F (b5 qh E5) (F (b5 qh q5) (F (f1 3582 Ri) (F (b5 qh Wf) (F (b5 qh E7) (F (e9 (O (I mJ)) (F (b5 qh q5) (F (b5 qh P1) (F Z3 b7))) (O (O (G y3)))) (F (b5 qm (a7 (U (H mM)) El)) (F (b5 qm (a7 (O (H mM)) m3)) b7))))))))) (U (I y3))
lemma Ab:V mi cy 6:=a7 (U (J lX)) m6
set_option maxHeartbeats 0 in
lemma iK:b9 jw xp wr eu gb 0x9638e38a3966 10 [] Mj db=AC:=by decide +kernel
lemma En:V jw db 10:=e9 (U (J mN)) (F (f1 4030 Rp) (F (b5 q1b z8) (F (b5 q1b z7) (F T8 (F (b5 q1b O5) (F (b5 q1b O7) (F (b5 q1b Ab) (F (b5 kV (a7 (O (J lX)) m4)) b7)))))))) iK
lemma Eo:V jw di 10:=a7 (U (G lX)) En
lemma Sf:V vq cy 9:=a7 (U (I lX)) Z6
lemma Sg:V nx cy 8:=e9 (O (J mN)) (F O7 (F T9 (F K2 (F H6 (F Ab (F (a7 (O (I lX)) m4) b7)))))) (G (H y3))
set_option maxHeartbeats 0 in
lemma iL:b9 fu pl pf en iv vk 11 [et,ev,em,el,ek] Mn cy=AC:=by decide +kernel
lemma Sh:V fu cy 11:=o5 (f6 ek jZ (B0 [] (Fr (by decide) ((e9 (e6 nN (H (G jX))) (F Ei b7) (U (O (J y3))))))) (f5 q1e (f6 el q1c (f3 (e6 nN (J (I jX))) (F (b5 q1g E6) (F (b5 q1g Eg) (F (b5 q1g O5) (F Z4 (F (b5 q1g H8) (F S9 (F Ej (F (f1 3070 Aa) (F (b5 qv Fj) (F (b5 q1g Sb) b7)))))))))) (U (O (G y3)))) (f5 nJ (f6 em q10 (f3 (e6 nN (G (I jX))) (F Em b7) (U (O (I y3)))) (f5 nL (f6 ev kH (f3 (e6 nN (I (I jX))) (F Eo b7) (O (O (I y3)))) (f5 (O (H lX)) (f6 et q11 (f3 (e6 nN (H (I jX))) (F En b7) (J (H y3))) (f5 (U (H lX)) (f3 (e6 nN (J (H jX))) (F (f1 4094 Z8) (F O7 (F Ru (F Eh (F Z6 (F H8 (F Ab (F Rw (F E6 (F z8 (F q5 (F P1 (F (f1 4094 Ry) (F (f1 4094 Rz) (F (f1 4094 T0) (F N8 (F (a7 (O (G lX)) s0) (F Sf (F Sg b7))))))))))))))))))) iL)))))))))))
lemma Ep:V td dc 4:=a7 (O (J mO)) m4
lemma Eq:V ul df 4:=a7 (U (G mO)) j9
lemma Si:f2 xc 6:=g2 (a7 (U (I mO)) (g3 Z9))
lemma Sj:V mn df 8:=e9 (O (G mN)) (F Eq (F (a7 (O (G mO)) j9) (F (f1 4087 Si) (F (a7 (U (H mO)) (e9 (U (G mN)) (F (f1 4091 Z1) (F (a7 (O (I mO)) j9) b7)) (H (H y3)))) b7)))) (J (J r9))
lemma N9:V kh dc 8:=a7 (O (H mO)) Sj
lemma Er:V yo dc 4:=a7 (U (J mP)) m4
set_option maxHeartbeats 0 in
lemma iM:b9 gp ru rp fa lj 0x268a68e49248639a6 11 [] Mr dd=AC:=by decide +kernel
lemma Sk:V gp dd 11:=e9 (e6 oO (I (H jX))) (F (b5 q1g Wa) (F (b5 q1g E6) (F Ej (F (b5 q1g Ai) (F (b5 q1g T7) (F (b5 q1g z7) (F (b5 q1g O4) (F Z4 (F (b5 qv Ep) (F (b5 qv N9) (F (b5 qv Er) b7))))))))))) iM
lemma Sl:V py da 10:=e9 (U (I mN)) (F (f1 3582 Am) (F (b5 qh m3) (F O8 (F (b5 qh k8) (F (f1 3582 (g2 (a7 (U (G mP)) (g3 x8)))) (F (b5 qh (a7 (O (G mP)) m3)) (F (b5 qm (a7 (U (I mP)) m3)) (F (b5 qm (a7 (O (I mP)) k8)) (F (b5 qm (a7 (U (H mP)) m3)) b7))))))))) (I (J r9))
lemma Sm:V si di 7:=a7 (O (H mP)) B1
lemma Es:V jm cy 7:=e9 (O (I mN)) (F (a7 (U (J oE)) m6) b7) (J (G r9))
lemma Sn:V vr dq 7:=a7 (U (G oE)) N8
set_option maxHeartbeats 0 in
lemma iN:b9 tb 26112901160 39334215700 km lj 0x238e39219a69a69a6 11 [] Mw di=AC:=by decide +kernel
lemma So:V tb di 11:=e9 (U (H mN)) (F (b5 qk Ap) (F (b5 qk K3) (F (b5 qk P1) (F (b5 qk s1) (F (b5 qk s0) (F (b5 qk U2) (F (b5 qk Sf) (F (b5 qk K1) (F Sm (F (b5 qk (a7 (O (J oE)) Es)) (F (b5 kJ Sn) b7))))))))))) iN
lemma Sp:V ps dl 7:=a7 (U (I oE)) N8
lemma Et:V my dl 6:=a7 (O (I oE)) m6
lemma Sq:V gc cy 9:=o5 (f6 ek jZ (f3 (e6 oF (I (J jY))) (F Rh b7) (I (G r9))) (f5 q1e (f6 ey nO (f3 (e6 oF (H (J jY))) (F (b5 qi O6) (F (f1 3966 Ec) (F (b5 q13 Et) b7))) (H (G r9))) (f5 (O (J mQ)) (f6 em q10 (f3 (e6 oF (J (G jY))) (F (b5 qh E7) (F (b5 qh q5) (F (f1 3582 Am) (F (b5 qm (a7 (O (H oE)) k8)) b7)))) (J (I r9))) (f5 (U (J mQ)) (f6 et q11 (f3 (e6 oF (G (G jY))) (F B1 b7) (G (I r9))) (f5 (O (G kM)) (f3 (e6 oF (I (G jY))) (F O6 (F (f1 4094 Am) (F H6 (F E5 (F Eb (F q5 (F E7 b7))))))) (I (I r9)))))))))))
lemma Sr:V wi cy 9:=a7 (U (G mQ)) Sq
set_option maxHeartbeats 0 in
lemma iO:b9 wg 8693899304 41482223622 fa gb 0x8638e39a69a5 11 [] Nd dk=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iP:b9 fy pm pe ew xw xv 12 [ey,ev,em,el,ek] Ng cy=AC:=by decide +kernel
lemma Ss:V fy cy 12:=o5 (f6 ek jZ (f3 (e6 oG (G (H jX))) (F (a7 (U (J mO)) Ef) b7) (I (H y3))) (f5 q1e (f6 el q1c (f3 (e6 oG (H (H jX))) (F (a7 (O (J mP)) Sk) b7) (G (J r9))) (f5 nJ (f6 em q10 (f3 (e6 oG (J (J jY))) (F Sl b7) (H (J r9))) (f5 nL (f6 ev kH (f3 (e6 oG (G (J jY))) (F So b7) (G (G r9))) (f5 (O (H lX)) (f6 ey nO (f3 (e6 oG (H (G jY))) (F (e9 (O (H mN)) (F (f1 3966 p8) (F (b5 qi j9) (F (b5 qi m3) (F (b5 qi i4) (F Ea (F (b5 qi Es) (F (b5 q13 Sp) (F (b5 qi Sr) b7)))))))) iO) b7) (H (I r9))) (f5 (U (I mQ)) (f3 (e6 oG (J (I jY))) (F K3 (F Rt (F O4 (F Sr (F K1 (F m3 (F s1 (F Re (F Rs (F (f1 4094 Al) (F (f1 4094 Si) (F U2 (F Es (F P0 (F Z5 (F i4 (F E6 (F (a7 (O (G mQ)) Ai) b7)))))))))))))))))) iP)))))))))))
lemma Su:V xn dd 5:=a7 (U (H mQ)) O9
lemma Eu:V np cy 6:=a7 (O (H mQ)) m6
set_option maxHeartbeats 0 in
lemma iQ:b9 gg rz rn en gb 0x9258a68a59a6 11 [ek] Ni dd=AC:=by decide +kernel
lemma Ac:f2 jf 6:=p9 (e6 (I kU) (G (H jY))) (F Z8 (F (g2 (a7 (U (J mR)) (g3 v8))) b7)) (H (H r9))
lemma Sv:f2 sg 5:=g2 (a7 (U (G mR)) (g3 p8))
set_option maxHeartbeats 0 in
lemma iR:b9 gg rz rn en nd yz 11 [et,ev,el,ek] Nm cy=AC:=by decide +kernel
lemma Ev:V gg cy 11:=o5 (f6 ek jZ (B0 [] (Fr (by decide) ((e9 (e6 kW (G (I jY))) (F Ei b7) (J (H r9)))))) (f5 q1e (f6 el q1c (f3 (e6 kW (I (I jY))) (F (b5 q1g P0) (F (b5 q1g Z5) (F S9 (F (b5 q1g H8) (F (b5 qv Fj) (F Ee (F Su (F (b5 q1g Eu) b7)))))))) iQ) (f5 nJ (f6 ev kH (f3 (e6 kW (H (I jY))) (F Eo b7) (G (H r9))) (f5 (U (I mR)) (f6 et q11 (f3 (e6 kW (J (H jY))) (F En b7) (I (H r9))) (f5 (O (G mR)) (f3 (e6 kW (I (H jY))) (F Z5 (F P0 (F z8 (F Sb (F Sg (F Ap (F Fm (F Eu (F K1 (F Ab (F O5 (F H8 (F O7 (F (f1 4094 (g2 (a7 (O (J mR)) (g3 Ac)))) (F (f1 4094 Sv) b7))))))))))))))) iR)))))))))
lemma T1:V pa dx 10:=a7 (U (H mR)) r3
lemma Sw:f2 pr 6:=g2 (a7 (U (J lY)) (g3 Ac))
set_option maxHeartbeats 0 in
lemma iS:b9 ff oq ny eu ik 0x23862865925 10 [] Nn db=AC:=by decide +kernel
lemma Ew:V ff db 10:=e9 (e6 mB (H (H jY))) (F (b5 q1b K2) (F O9 (F (b5 q1b q5) (F Ak (F T8 (F (a7 (O (H mR)) y4) (F (f1 4030 Sw) b7))))))) iS
lemma Sx:V wj ej 10:=a7 (O (J lY)) Ew
lemma Sy:V yi dp 6:=a7 (U (G lY)) m6
lemma Sz:V lu dp 8:=e9 (U (J mS)) (F Sy b7) (J (J s9))
lemma Ad:f2 pv 6:=p9 (U (G mS)) (F p8 (F Z7 (F S8 b7))) (I (J s9))
set_option maxHeartbeats 0 in
lemma iT:b9 zm 120610824 135041031 eu ic 0x228e2962 9 [] Nr db=AC:=by decide +kernel
lemma Ae:f2 pp 8:=p9 (U (I mS)) (F Ad (F p8 (F Dz (F (g2 (a7 (U (I lY)) (g3 x8))) (F (g2 (a7 (O (I lY)) (g3 v8))) (F (g2 (a7 (U (H lY)) (g3 H9))) b7)))))) (H (J s9))
set_option maxHeartbeats 0 in
lemma iU:b9 wz 26850975752 6443274263 fa fq 0x8638638e1 10 [] Nt db=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iV:b9 ob xe yj ew kb 0x8628a59a58e78e3 12 [] Nu db=AC:=by decide +kernel
abbrev Ko:=m5 c7 tv Nv eh
abbrev hZ:=R9 c7 tv wm fi fq
abbrev jO:List j1:=[⟨0,Nat.sub 0x8638e38a2 (i3 Ko),Ko⟩]
lemma iW:jO.all (hZ 14)=AC:=by decide +kernel
abbrev Kp:=m5 c7 tv Nx (B 3580)
abbrev iA:=R9 c7 tv wm fi jd
abbrev jP:List j1:=[⟨0,Nat.sub 0x8e38e3 (i3 Kp),Kp⟩]
lemma iX:jP.all (iA 14)=AC:=by decide +kernel
lemma T2:V ex dw 10:=a7 (O (I kL)) r3
lemma Ta:V 14680120 cy 4:=a7 (U (H kL)) j9
lemma Af:V ji cy 7:=e9 (U (J mT)) (F z7 (F q5 (F Ta b7))) (G (G s9))
lemma Ey:V tu cz 4:=a7 (U (J lG)) j9
lemma Tb:V tq cz 7:=e9 (O (J mT)) (F (a7 (O (H kL)) j9) (F Ey (F (a7 (O (J lG)) j9) (F (a7 (U (G lG)) k8) b7)))) (I (G s9))
lemma Tc:f2 ua 5:=g2 (a7 (O (G lG)) (g3 Sa))
lemma Ez:V jj cz 4:=a7 (O (I lG)) s0
lemma Td:V ww cz 4:=a7 (U (H lG)) m3
lemma Fa:V tf cz 4:=a7 (U (J lH)) j9
set_option maxHeartbeats 0 in
lemma iY:b9 kw xf wx eo fl 0x21862924924924 9 [] Oa cz=AC:=by decide +kernel
lemma Te:V kw cz 9:=e9 (U (G mT)) (F (a7 (U (I lG)) j9) (F Ez (F Td (F (a7 (O (H lG)) s0) (F Fa (F (a7 (O (J lH)) j9) (F (a7 (U (G lH)) m6) (F (a7 (O (G lH)) Af) (F (f1 4091 (g2 (a7 (U (I lH)) (g3 H9)))) b7))))))))) iY
lemma Fb:f2 oc 5:=g2 (a7 (U (H lH)) (g3 p8))
lemma Fc:f2 jq 5:=g2 (a7 (U (J lI)) (g3 p8))
lemma Tf:f2 sp 5:=g2 (a7 (U (H lI)) (g3 p8))
lemma Tg:f2 fg 8:=p9 (e6 kI (O (O (J kB)))) (F (g2 (a7 (O (I lH)) (g3 x8))) (F Fb (F (g2 (a7 (O (H lH)) (g3 v8))) (F Fc (F (g2 (a7 (O (J lI)) (g3 Z9))) (F (g2 (a7 (U (G lI)) (g3 H9))) (F (g2 (a7 (O (H lI)) (g3 (p9 (O (G mT)) (F p8 (F (g2 (a7 (O (G lI)) (g3 x8))) (F (g2 (a7 (U (I lI)) (g3 x8))) (F (g2 (a7 (O (I lI)) (g3 x8))) (F Tf b7))))) (H (G s9)))))) b7))))))) (J (I s9))
lemma T3:V ex dh 10:=a7 (O (J lJ)) r3
lemma Ag:V jq cz 6:=a7 (U (H lJ)) k8
lemma Th:V kh dh 9:=a7 (O (H lJ)) (e9 (U (I mT)) (F Ek (F Tb (F (a7 (O (G lJ)) m3) (F (a7 (U (I lJ)) k8) (F (a7 (O (I lJ)) k8) (F Ag b7)))))) (G (I s9)))
lemma Ti:V zl dh 4:=a7 (O (J lK)) j9
lemma Tj:V kv dh 6:=a7 (O (G lK)) k8
lemma Tk:f2 wl 5:=g2 (a7 (O (J lL)) (g3 v8))
lemma T4:V pn cz 4:=a7 (U (H lL)) j9
lemma E9:V nh cz 5:=e9 (O (H mT)) (F (f1 4091 (g2 (a7 (O (H lL)) (g3 Fl)))) b7) (J (H s9))
lemma Tl:f2 ia 8:=g2 (a7 (O (G lM)) (g3 Tg))
lemma Fd:f2 jh 5:=g2 (a7 (U (H lM)) (g3 v8))
lemma Fe:V jz cz 6:=a7 (O (G lN)) m6
lemma Tm:V 143395 de 3:=a7 (U (J mU)) Z3
lemma Tn:V 6553625 da 3:=a7 (U (G mU)) Z3
set_option maxHeartbeats 0 in
lemma iZ:b9 tx 26849902600 299025 ez 32 33 7 [] Op dw=AC:=by decide +kernel
lemma To:V tx dw 7:=e9 (U (H mV)) (F (a7 (U (J nS)) E9) b7) iZ
lemma Ff:V nn dq 7:=a7 (O (J nS)) To
lemma Tp:V rc dq 4:=a7 (U (G nS)) j9
set_option maxHeartbeats 0 in
lemma jA:b9 mh yq wn eu gb 0x921863924924 9 [] Oq dm=AC:=by decide +kernel
lemma Tq:V mh dm 9:=e9 (O (H mV)) (F (a7 (O (J mU)) (e9 (O (G mV)) (F Tm b7) (I (J t1)))) (F (a7 (O (G mU)) (e9 (U (I mV)) (F Tn b7) (H (J t1)))) (F (b5 kK (a7 (U (I mU)) m4)) (F (b5 kK (a7 (O (I mU)) m4)) (F (b5 kK (a7 (U (H mU)) E9)) (F (a7 (O (H mU)) (e9 (O (I mV)) (F (b5 q12 Rv) (F (b5 qp s1) (F Tm b7))) (J (G t1)))) (F (b5 kK Ff) (F (b5 kK Tp) b7)))))))) jA
lemma Tr:V yr db 7:=e9 (U (J mW)) (F O9 b7) (I (G t1))
set_option maxHeartbeats 0 in
lemma jB:b9 tj 1124212768 37053272067 0x3fffffffffffff 2080 2145 9 [] Ou du=AC:=by decide +kernel
lemma Ts:V tj du 9:=e9 (O (J mW)) (F (a7 (U (I nS)) Tr) (F (a7 (O (I nS)) Tr) b7)) jB
lemma Tt:f2 kl 5:=g2 (a7 (O (J kX)) (g3 v8))
lemma Tu:f2 sl 5:=g2 (a7 (U (G kX)) (g3 v8))
set_option maxHeartbeats 0 in
lemma jC:b9 gu s6 rl en fl 0x238e49259638e4 10 [et,ey,ev,ek] Oy df=AC:=by decide +kernel
lemma Tv:V jx ee 10:=a7 (O (G kY)) Ew
lemma Tw:V po eb 10:=a7 (U (I kY)) Ef
lemma Tx:V pb dg 4:=a7 (U (H kY)) j9
lemma Ty:V mr dg 4:=a7 (U (J kZ)) j9
set_option maxHeartbeats 0 in
lemma jD:b9 nt 8593227816 38663127044 ez gb 0x922925924921 9 [] Pb da=AC:=by decide +kernel
lemma T5:V nt da 9:=e9 (O (G mW)) (F O8 (F (b5 qh P1) (F (b5 qh s0) (F (b5 qh U2) (F (f1 3582 (g2 (a7 (O (I kY)) (g3 x8)))) (F (b5 qm Tx) (F (b5 qm (a7 (O (H kY)) k8)) (F (b5 qm Ty) b7)))))))) jD
lemma Tz:V ma dm 10:=a7 (O (J kZ)) (e9 (e6 mB (G (H kB))) (F T5 b7) (J (H t1)))
lemma Ua:V ff ec 10:=a7 (O (J lA)) Ew
set_option maxHeartbeats 0 in
lemma jE:b9 fz rb pc er iv vj 12 [et,ey,ev,em,ek] Pg df=AC:=by decide +kernel
lemma tZ:b6 fz df 12 [ek]:=f6 em (U (H mX)) (f3 (e6 oH (J (H kB))) (F Tw b7) (H (I t1))) (f5 oM (f6 ev (U (J kY)) (f3 (e6 oH (I (H kB))) (F Tz b7) (G (H t1))) (f5 (O (G qo)) (f6 ey (U (H kX)) (f3 (e6 oH (H (H kB))) (F (b5 oP Et) (F (f1 3959 Al) (F (b5 oQ Eq) (F Ts (F (a7 (U (G kZ)) y4) (F (a7 (O (G kZ)) y4) (F (b5 oP (a7 (U (I kZ)) s0)) (F (b5 oP (a7 (O (I kZ)) m4)) (F (b5 oQ (a7 (U (H kZ)) Af)) b7))))))))) (I (H t1))) (f5 (O (I mX)) (f6 et (U (I kX)) (f3 (e6 oH (U (J kC))) (F Ua b7) (H (H t1))) (f5 (U (I mX)) (f3 (e6 oH (U (O (J kC)))) (F (f1 4087 Ae) (F Eq (F (f1 4087 Tf) (F (f1 4087 Tk) (F (a7 (U (I lK)) An) (F (a7 (O (H lK)) An) (F (a7 (U (H lK)) Te) (F (o5 (f6 ek (U (G kY)) (B0 [] (b5 (O (H lN)) (e9 (e6 oR (G (G kB))) (F (a7 (O (H lM)) H8) (F (a7 (U (H lN)) (e9 (U (G mV)) (F Ag (F Ey (F Ez (F T4 (F (a7 (U (J lN)) m4) (F (a7 (O (J lN)) m3) (F (a7 (U (G lN)) m3) (F Fe (F (a7 (U (I lN)) Af) (F (a7 (O (I lN)) (e9 (O (J mV)) (F Ek b7) (H (H s9)))) b7)))))))))) (J (J t1)))) b7)) (G (J t1))))) (f5 q1e (f6 ev (U (J kY)) (f3 (e6 oR (I (G kB))) (F Tq b7) (G (G t1))) (f5 (O (J kY)) (f6 ey (U (H kX)) (f3 (e6 oR (H (G kB))) (F Ts b7) (H (G t1))) (f5 (O (H kX)) (f6 et (U (I kX)) (f3 (e6 oR (U (I kB))) (F (a7 (U (H nS)) (e9 (U (G mW)) (F T8 b7) (J (I t1)))) b7) (G (I t1))) (f5 (O (I kX)) (f3 (e6 oR (U (O (I kB)))) (F (f1 4087 Rg) (F (f1 4087 (g2 (a7 (U (I lM)) (g3 Ad)))) (F (a7 (U (I lL)) (e9 (U (H mT)) (F T9 (F K2 b7)) (H (I s9)))) (F (a7 (O (H nS)) s0) (F (a7 (U (J kX)) m4) (F (f1 4087 Tt) (F (f1 4087 Tu) (F (a7 (O (G lL)) (e9 (O (I mT)) (F (f1 4094 J9) b7) (I (I s9)))) (F (f1 4087 (g2 (a7 (O (G kX)) (g3 Ac)))) b7))))))))) jC)))))))))) (F (f1 4087 Al) (F (a7 (U (G lA)) s0) (F (a7 (O (G lA)) m6) (F (a7 (U (I lA)) m6) (F (a7 (O (I lA)) H8) (F (a7 (U (H lA)) An) (F (a7 (O (H lA)) Te) (F (a7 (U (J mX)) An) (F (f1 4087 (g2 (a7 (O (J mX)) (g3 H9)))) (F (f1 4087 (g2 (a7 (U (G mX)) (g3 Ae)))) (F (f1 4087 (g2 (a7 (O (G mX)) (g3 Ae)))) b7))))))))))))))))))) jE))))))))
lemma Ub:V fz df 12:=o5 (f6 ek (U (G kY)) (f3 (e6 oH (O (O (I kB)))) (F Tv b7) (I (I t1))) (f5 q1e tZ))
lemma T6:V ex cz 10:=a7 (O (H mX)) r3
lemma Uc:V wc cz 7:=a7 (U (I kN)) Tb
lemma F0:V jm cz 7:=e9 (O (I mW)) (F E9 (F (f1 4091 (g2 (a7 (O (I kN)) (g3 (p9 (U (I mW)) (F x8 b7) (J (J t4))))))) b7)) (G (J t4))
lemma Ud:V wd cz 7:=a7 (U (H kN)) F0
set_option maxHeartbeats 0 in
lemma jF:b9 ia ty tm eo fl 0x219219249238e1 9 [et,ey,el] Pm cz=AC:=by decide +kernel
lemma Ue:V vw dt 9:=a7 (U (J mY)) T5
lemma Uf:V pw dr 10:=a7 (O (J mY)) Em
lemma Ug:V mw dv 9:=a7 (U (G mY)) T5
lemma Uh:V ox dn 9:=a7 (O (G mY)) T5
lemma Ui:V ke dc 4:=a7 (U (I mY)) j9
lemma Uj:V zb dc 7:=a7 (U (J mZ)) To
set_option maxHeartbeats 0 in
lemma jG:b9 fh oe oa eo kb 0x8a18e4924924923 9 [63,ig,fd] Pw dg=AC:=by decide +kernel
lemma Uk:V lk dc 6:=a7 (U (J jR)) k8
lemma Ul:V io dc 6:=a7 (O (J jR)) k8
lemma jH:b9 gp ru rp fa fq 0x8e3865924 10 [63,fd,fb,ep] Qa dc=AC:=by decide +kernel
lemma jI:b9 mh yq wn eu jd 0x862921 9 [] Qb ea=AC:=by decide +kernel
lemma Um:V ji da 8:=e9 (U (J nA)) (F (b5 qh q5) (F (b5 qh Ta) (F Tn (F (b5 qh (a7 (O (H jU)) j9)) b7)))) (I (J t5))
lemma Un:V xo dc 5:=a7 (O (G nB)) E9
set_option maxHeartbeats 0 in
lemma jJ:b9 fe ky lx en fq 0x8a2924861 10 [63,ig,fd,fb,ep] Qi dc=AC:=by decide +kernel
lemma Uo:V nv de 8:=e9 (O (G nA)) (F (b5 qp q5) (F (b5 qp K2) (F (b5 q12 (a7 (U (H lB)) j9)) (F (b5 q12 (a7 (O (H lB)) k8)) b7)))) (G (I t5))
set_option maxHeartbeats 0 in
lemma jK:b9 fm og nz fa gb 0x9258a1865964 10 [63,ig,fd,fb,ep] Qq dc=AC:=by decide +kernel
lemma yH:V fm dc 10:=o5 (f6 fb nT (B0 [] (e9 (e6 nU (J (H kD))) (F (a7 (O (I lB)) (e9 (U (G nA)) (F (b5 (U oI) Ff) (F (f1 3823 Tt) (F (f1 3823 Tu) (F (b5 (O oI) (a7 (U (I lB)) k8)) b7)))) (H (G t5)))) b7) (J (I t5)))) (f5 (U (J nC)) (f6 ep nV (f3 (e6 nU (I (H kD))) (F (e9 (e6 (J q16) (G (H kD))) (F (a7 (U (J kO)) Uo) b7) (I (I t5))) b7) (H (I t5))) (f5 (O (H kO)) (f6 fd nW (f3 (e6 nU (H (H kD))) (F (a7 (O (J kO)) Tq) b7) (J (H t5))) (f5 (U (H kO)) (f6 ig oS (B0 [fd,fb,ep] (b5 nX (e9 (e6 nU (H (G kC))) (F (o5 (f6 el (U (H kP)) (f3 (e6 oU (O (O (J kC)))) (F (b5 nX T4) (F (a7 (U (G kN)) Z2) (F (a7 (O (G kN)) Z2) (F (b5 nX Uc) (F (b5 nX Ud) b7))))) (I (J t4))) (f5 q1f (f6 ey (U (I kP)) (f3 (e6 oU (J (G kC))) (F (a7 (U (J kP)) E8) b7) (H (J t4))) (f5 (O (I kP)) (f6 et (U (G kP)) (f3 (e6 oU (G (G kC))) (F (a7 (O (J kP)) B1) b7) (J (G t4))) (f5 (O (G kP)) (f3 (e6 oU (I (G kC))) (F Uc (F (f1 4091 Z1) (F (f1 4091 J9) (F (a7 (O (J kN)) j9) (F T4 (F Td (F Ud (F Fa (F (f1 4091 (g2 (a7 (O (I lM)) (g3 H9)))) b7))))))))) jF)))))))) b7) (G (G t4))))) (f5 (O (I kO)) (f6 63 nY (B0 [ig,fd,fb,ep] (b5 q1g (e9 (e6 nU (U (J kA))) (F Ai b7) (G (H t5))))) (f5 (U (I kO)) (f3 (e6 nU (U (O (J kA)))) (F Un (F Er (F Ui (F (a7 (U (G lM)) (e9 (e6 (J q16) (J (G kB))) (F Fa (F (f1 4091 J9) (F T4 (F (a7 (U (J lM)) (e9 (U (J mV)) (F (f1 4091 (g2 (a7 (U (G lL)) (g3 Z7)))) (F E9 b7)) (G (H s9)))) (F (a7 (O (J lM)) E9) b7))))) (I (H s9)))) (F (f1 3071 Tl) (F Uj (F (a7 (U (G kO)) j9) (F (a7 (O (G kO)) E9) b7)))))))) jK)))))))))))
set_option maxHeartbeats 0 in
lemma jL:b9 fj kx lr er gf uy 12 [63,ig,fd,fb,ep] Qr dc=AC:=by decide +kernel
lemma yI:b6 fj dc 12 [63,ig,fd,fb,ep]:=f3 (e6 nZ (O (O (J kA)))) (F (f1 3071 (g2 (a7 (O (I lK)) (g3 H9)))) (F (f1 3071 T0) (F (f1 3071 Sv) (F (f1 3071 Fd) (F (f1 3071 Fc) (F (f1 3071 Tl) (F N9 (F (f1 3071 Tc) (F Ui (F (a7 (O (I mY)) s0) (F (a7 (U (H mY)) El) (F (a7 (O (H mY)) F0) (F Uj (F (a7 (O (J mZ)) F0) (F (a7 (U (G mZ)) F0) (F (a7 (O (G mZ)) F0) (F (a7 (U (I mZ)) El) (F (a7 (U (I kQ)) (o5 (f6 fd (U (G kQ)) (f3 (e6 mA (I (H kC))) (F (a7 (O (I mZ)) O8) b7) (H (I t4))) (f5 (O (G kQ)) (f6 ig (U (J kQ)) (f3 (e6 mA (H (H kC))) (F (a7 (U (H mZ)) U0) b7) (J (H t4))) (f5 (O (J kQ)) (f6 63 (U (H nE)) (B0 [ig,fd] (b5 qh Fn)) (f5 (O (H nE)) (f3 (e6 mA (U (J kD))) (F (f1 3583 Tk) (F Ty (F Tx (F (a7 (O (H mZ)) j9) (F (a7 (U (J nE)) s0) (F (a7 (O (J nE)) j9) (F (a7 (U (G nE)) s0) (F (a7 (O (G nE)) E9) (F (a7 (U (I nE)) F0) (F (a7 (O (I nE)) (e9 (U (H mW)) (F Sc (F (f1 4091 Tc) (F Se (F Sd b7)))) (G (H t4)))) b7)))))))))) jG))))))))) (F (o5 (f6 ep nV (f3 (e6 oO (U (O (J kD)))) (F (a7 (O (I kQ)) E8) b7) (I (H t4))) (f5 oT (f6 fb nT (f3 (e6 oO (O (O (J kD)))) (F (b5 oA Th) b7) (H (H t4))) (f5 (O (H jR)) (f6 63 nY (B0 [fb,ep] (Fr (by decide) (Sk))) (f5 (O (I jR)) (f6 fd nW (f3 (e6 oO (J (G kD))) (F (a7 (O (H kQ)) E8) b7) (J (J t5))) (f5 (O (G jR)) (f3 (e6 oO (G (G kD))) (F (f1 3071 Fd) (F (f1 3071 (g2 (a7 (U (J lL)) (g3 v8)))) (F Ep (F N9 (F Uk (F Ul b7)))))) jH)))))))))) (F (o5 (f6 ep nV (f3 (e6 lC (I (G kD))) (F (a7 (U (H jU)) (e9 (O (H mW)) (F (b5 (U oI) Ff) (F (b5 (U oI) Tp) (F (a7 (U (G jU)) Z2) (F (b5 (O oI) (a7 (O (G jU)) F0)) b7)))) jI)) b7) (G (J t5))) (f5 oT (f6 fd nW (f3 (e6 lC (H (G kD))) (F (a7 (O (J nB)) (e9 (O (J nA)) (F (a7 (U (J nB)) Um) b7) (H (J t5)))) b7) (J (G t5))) (f5 (O (G lB)) (f6 ig oS (f3 (e6 lC (U (I kD))) (F (a7 (U (G nB)) Um) b7) (G (G t5))) (f5 (U (G lB)) (f6 63 nY (B0 [ig,fd,ep] (b5 q1g (o5 (f6 el q1c (f3 (e6 lC (J (J jW))) (F Fo b7) (J (H r6))) (f5 q1f (f6 em q10 (f3 (e6 lC (I (J jW))) (F (e9 (O (H mE)) (F Fp b7) (I (H r6))) b7) (H (H r6))) (f5 oL (f6 et q11 (f3 (e6 lC (J (G jW))) (F (e9 (e6 kI (H (J jW))) (F y4 b7) (G (J r7))) b7) (I (J r7))) (f5 (O (H lS)) (f6 ey nO (f3 (e6 lC (G (G jW))) (F Rd b7) (G (G r7))) (f5 (U (J lF)) (f3 (e6 lC (I (G jW))) (F m6 (F E5 (F E6 (F Dy (F Rf b7))))) (H (G r7)))))))))))))) (f5 (U (J lB)) (f6 fb nT (f3 (e6 lC (U (O (I kD)))) (F (b5 oA Th) b7) (I (G t5))) (f5 (O (H nB)) (f3 (e6 lC (O (O (I kD)))) (F (f1 3071 Tg) (F N9 (F Un (F (a7 (U (I nB)) E9) (F (a7 (O (I nB)) F0) (F (a7 (U (H nB)) F0) b7)))))) jJ)))))))))))) (F yH b7))))))))))))))))))))) jL
lemma Up:V fj dc 12:=o5 (f6 ep nV (f3 (e6 nZ (U (I kC))) (F Ue b7) (I (G t4))) (f5 oT (f6 fb nT (f3 (e6 nZ (U (O (I kC)))) (F Uf b7) (H (G t4))) (f5 (O (H jR)) (f6 fd nW (f3 (e6 nZ (O (O (I kC)))) (F Ug b7) (J (I t4))) (f5 (U (H kO)) (f6 ig oS (f3 (e6 nZ (J (H kC))) (F Uh b7) (G (I t4))) (f5 (O (I kO)) (f6 63 nY (f3 (e6 nZ (G (H kC))) (F (b5 q1g lW) b7) (I (I t4))) (f5 (U (I kO)) yI))))))))))
lemma Fg:V jn dq 10:=a7 (U (G nC)) r3
set_option maxHeartbeats 0 in
lemma jM:b9 fg od ot eo fq 0x9249228e2 9 [et,ey,em,el] Qv cz=AC:=by decide +kernel
lemma jN:b9 fo rx rt eo ik 0x22924924922 9 [et,em,el,ek] Ra dh=AC:=by decide +kernel
lemma zV:b6 fo dh 9 []:=f6 el (U (I nF)) (f3 (e6 lV (J (I kA))) (F (f1 3055 Fd) (F (b5 (U (H lZ)) Uk) (F (b5 oA Tj) (F (b5 (U (H lZ)) Ul) (F (b5 oA Ti) b7))))) (O (J A9))) (f5 q1f (f6 ek (U (G nF)) (f3 (e6 lV (I (I kA))) (F (b5 (O (J lD)) (a7 (O (I lL)) m6)) (F (f1 2031 (g2 (a7 (U (J lJ)) (g3 x8)))) (F (b5 (O (J lD)) Rx) (F (b5 (U (G lD)) (a7 (O (H lZ)) (e9 (e6 (I kU) (G (I kA))) (F Aj b7) (U (G A9))))) (F (f1 2031 (g2 (a7 (U (J lD)) (g3 p8)))) b7))))) (U (O (G A9)))) (f5 (O (G nF)) (f6 em (O (J nF)) (f3 (e6 lV (H (I kA))) (F (a7 (O (G lD)) B1) b7) (O (O (G A9)))) (f5 nL (f6 et (U (J nF)) (B0 [em,el,ek] (b5 (U (I lD)) (a7 (O (I lZ)) (o5 (f6 el (U (H kP)) (f3 (e6 kI (J (G kA))) (F (a7 (O (I nC)) Uo) b7) (I (H t5))) (f5 q1f (f6 em (U (I lZ)) (B0 [el] (b5 (O (H nC)) (a7 (U (H nC)) Z6))) (f5 oL (f6 ey (U (I kP)) (f3 (e6 kI (G (G kA))) (F (a7 (U (J lZ)) B3) b7) (H (H t5))) (f5 (O (G lZ)) (f6 et (U (G kP)) (f3 (e6 kI (I (G kA))) (F (a7 (O (J lZ)) y4) b7) (U (J A9))) (f5 (U (G lZ)) (f3 (e6 kI (H (G kA))) (F Ag (F (f1 4091 v8) (F Fe (F Ey (F T4 (F Ez b7)))))) jM))))))))))))) (f5 (U (G q19)) (f3 (e6 lV (J (H kA))) (F Tj (F (a7 (U (J lK)) s0) (F Ti (F (a7 (U (G lK)) s0) (F (a7 (O (I lD)) s0) (F (a7 (U (H lD)) m4) (F (a7 (O (H lD)) m6) b7))))))) jN))))))))
lemma Jx:V 45067 dl 4:=a7 (U (O (I kR))) m4
lemma Jy:f2 zk 5:=g2 (a7 (U (H kR)) (g3 p8))
lemma Jz:V ix cy 8:=e9 (e6 (J q16) (G (H kA))) (F (f1 4094 J9) (F z7 (F J8 b7))) (U (I A9))
set_option maxHeartbeats 0 in
lemma dB:b9 fm og nz fa fl 0x22866924922925 11 [] Jj dk=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dC:b9 vt 26850041896 36516433939 fa lj 0x238e49a68a58a1964 11 [] Jk dk=AC:=by decide +kernel
abbrev cS:=m5 fj kx Jm dk
abbrev cV:=R9 fj kx lr er gf
abbrev Dp:=q3 er gf ux 13 [] fj cS
abbrev Dn:=Dp.flatMap (fun s=>C2 fj er gf 12 (AC,s))
abbrev Dc:=Iu fj kx lr er gf 12
set_option maxHeartbeats 0 in
lemma bN:(Dn.take 23).all (Dc)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bO:(Dn.drop 23).all (Dc)=AC:=by decide +kernel
lemma cB:Dn.all (Dc)=AC:=We bN bO
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:Dp.all (cV 13)=AC:=Go fj kx lr er gf 10 Dp (by decide +kernel) cB
abbrev cT:=m5 mf tw Jo di
abbrev cW:=R9 mf tw wq ew ir
abbrev Dq:=q3 ew ir ve 13 [] mf cT
abbrev Do:=Dq.flatMap (fun s=>C2 mf ew ir 12 (AC,s))
abbrev Dd:=Iu mf tw wq ew ir 12
set_option maxHeartbeats 0 in
lemma bP:(Do.take 13).all (Dd)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bQ:(Do.drop 13).all (Dd)=AC:=by decide +kernel
lemma cC:Do.all (Dd)=AC:=We bP bQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:Dq.all (cW 13)=AC:=Go mf tw wq ew ir 10 Dq (by decide +kernel) cC
lemma Ka:V xa dc 8:=a7 (U (J kS)) Sj
lemma Dr:V nl di 4:=e9 (U (J nG)) b7 (U (H A9))
lemma Ds:V mq dd 4:=a7 (O (J kS)) Dr
lemma Kb:V ts dd 5:=e9 (O (J nG)) (F Ds b7) (U (O (H A9)))
set_option maxHeartbeats 0 in
lemma dF:b9 tp 27236761608 6577455127 en gb 0x924861924921 10 [] Jr dd=AC:=by decide +kernel
lemma Kc:V tp dd 10:=e9 (U (G nG)) (F (f1 3070 Aa) (F (f1 3070 Fb) (F S9 (F (f1 3070 Jy) (F (b5 qv N9) (F (b5 qv Ka) (F (a7 (U (G kS)) Kb) (F Kb b7)))))))) dF
lemma Y1:V ry dd 5:=a7 (U (O (G kS))) O9
lemma Kd:V va dd 4:=a7 (U (I kS)) Dr
set_option maxHeartbeats 0 in
lemma dG:b9 lu xq s4 eo ik 0x219248e3923 9 [] Jt dd=AC:=by decide +kernel
lemma Ke:V lu dd 9:=e9 (U (I nG)) (F S9 (F Ds (F Y1 (F Su (F (a7 (O (O (G kS))) Dr) (F Kd (F (e9 (O (G nG)) (F Y1 (F Ds (F Kd b7))) (O (O (H A9)))) b7))))))) dG
set_option maxHeartbeats 0 in
lemma dH:b9 vz 18259075104 40811368471 en fl 0x219668a49a2966 11 [] Ju dd=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dI:b9 ob xe yj ew fl 0x278a19639e78e6 12 [] Jv dd=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dJ:b9 vp 27236982824 41482489879 ow nd za 14 [] Jw dd=AC:=by decide +kernel
abbrev aU:List ℕ:=[2015,2031,2039,2043,2044,2045,2046,2047,3039,3055,3063,3067,3068,3069,3070,3071,3551,3567,3575,3579,3580,3581,3582,3583,3807,3823,3831,3835,3836,3837,3838,3839,3935,3951,3959,3963,3964,3965,3966,3967,3999,4015,4023,4027,4028,4029,4030,4031,4063,4079,4087,4091,4092,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aX:e7 c7 i5 wm fi 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zm:(q3 fi 0 0 14 [] c7 (m5 c7 i5 [] c5)).all (fun s=>aU.any (fun m=>s.ws.map N.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:f2 c7 14:=Zp aX h6 Zm (F (h7 h6 h8 (O (O (G kR))) (b5 (U (I kR)) T2)) (F (h7 h6 h8 (U (O (G kR))) (b5 (U (G lD)) T3)) (F (h7 h6 h8 (U (G kR)) Tv) (F (h7 h6 h8 (U (J kR)) (b5 (O (J kR)) T6)) (F (h7 h6 h8 (U (O (H kS))) (b5 (O (O (H kS))) Ei)) (F (h7 h6 h8 (U (O (H lE))) (b5 (O (O (H lE))) T1)) (F (h7 h6 h8 (U (H lE)) (b5 qp r3)) (F (h7 h6 h8 (O (J nH)) (a7 (O (H kP)) r3)) (F (h7 h6 h8 (O (I lE)) Ue) (F (h7 h6 h8 (U (I lE)) Uf) (F (h7 h6 h8 (O (O (G lE))) Ug) (F (h7 h6 h8 (U (O (G lE))) Uh) (F (h7 h6 h8 (O (O (I kS))) (b5 (U (H kS)) (e9 (O (H nG)) (F (b5 q1g T7) (F (b5 q1g O4) (F (b5 q1g Eu) (F (b5 qv N9) (F (f1 3070 Aa) (F (b5 q1g Sh) (F (b5 q1g Ss) (F Ee (F (b5 qv Up) (F Z4 (F Ej (F (a7 (O (O (H kT))) B1) (F Kc (F (e9 (O (I nG)) (F (b5 q1g Fm) (F S9 (F Vy (F (b5 qv Er) (F (b5 q1g K1) (F (b5 q1g H8) (F (b5 qv Ep) (F Y1 (F Ke b7))))))))) dH) (F (e9 (U (H nG)) (F Y1 (F Fo (F (b5 q1g U1) (F (b5 q1g E6) (F (b5 qv Ka) (F (b5 q1g Dy) (F Kc (F Ke (F (b5 q1g (a7 (U (O (I kS))) m3)) b7))))))))) dI) b7))))))))))))))) dJ))) (F (h7 h6 h8 (O (J lE)) (b5 (U (G lE)) (a7 (O (I mR)) Ev))) (F (h7 h6 h8 (U (J lE)) (b5 q1g Ev)) (F (h7 h6 h8 (U (J nH)) Up) (F (h7 h6 h8 (U (H lO)) (b5 (O (H lO)) T2)) (F (h7 h6 h8 (U (I lO)) (b5 (O (I lO)) T3)) (F (h7 h6 h8 (O (G lO)) Tw) (F (h7 h6 h8 (O (J lO)) (b5 (U (G lO)) T6)) (F (Gd (e6 (O (H q1a)) (U (O (J kB)))) (F (b5 oB Sl) (F (b5 oB Rn) (F (b5 oB Em) (F (b5 oB (a7 (O (G kL)) (e9 (O (H mS)) (F Ro (F (b5 qm Rm) (F (b5 qh j9) (F Rj (F Ed b7))))) (J (G s9))))) b7)))) iX) (F (h7 h6 h8 (O (H lP)) (b5 (U (J lO)) T1)) (F (h7 h6 h8 (U (H lP)) T5) (F (h7 h6 h8 (O (H nI)) (a7 (O (J nC)) r3)) (F (h7 h6 h8 (U (I lP)) (b5 (O (I lP)) (a7 (O (I kM)) r3))) (F (h7 h6 h8 (O (G lP)) (b5 (O oI) (a7 (U (G lJ)) r3))) (F (h7 h6 h8 (U (G lP)) Tz) (F (h7 h6 h8 (U (J lP)) (b5 (O (J lP)) (a7 (U (J kN)) r3))) (F (h7 h6 h8 (U (H kT)) (b5 (U (O (H kT))) (e9 (O (H nA)) (F (b5 qk s0) (F So (F (b5 kJ Fg) (F U0 (F Sm (F (b5 qk K1) (F Fk (F Eo (F (b5 kJ Sn) (F (b5 qk N8) (F (b5 qk Ap) (F (b5 qk K3) (F (b5 qk P1) (F (b5 qk s1) (F (b5 qk U2) (F (a7 (U (O (G kT))) B1) (F (a7 (O (O (G kT))) y4) (F (a7 (U (I kT)) y4) (F (b5 kJ (a7 (U (O (I kT))) (e9 (U (H nA)) (F Ag (F Fe b7)) (O (O (I A9)))))) (F (f1 3838 (g2 (a7 (O (O (I kT))) (g3 v8)))) b7)))))))))))))))))))) dE))) (F (h7 h6 h8 (U (H lQ)) (b5 (O (H lQ)) T1)) (F (h7 h6 h8 (O (I lQ)) (b5 kJ Fg)) (F (h7 h6 h8 (U (H nI)) Fg) (F (h7 h6 h8 (O (G lQ)) (b5 (U (I lQ)) T2)) (F (h7 h6 h8 (O (J lQ)) (b5 (U (G lQ)) T3)) (F (h7 h6 h8 (U (J lQ)) (b5 oQ Ub)) (F (h7 h6 h8 (U (H lR)) (b5 (O (H lR)) T6)) (F (h7 h6 h8 (O (J kT)) (b5 (U (G kT)) (e9 (e6 nZ (H (H kA))) (F (f1 3966 Ec) (F (b5 qi Af) (F (b5 qi Eb) (F (b5 qi m3) (F (b5 qi j9) (F (b5 qi m6) (F (f1 3966 Fb) (F (b5 qi Sq) (F (b5 qi r3) (F Ea (F (b5 q13 (a7 (O (I nF)) (o5 zV))) (F (b5 q13 Et) (F (b5 qi T7) (F (b5 qi O4) (F (b5 qi J8) (F (b5 q13 Jx) (F (b5 q13 (a7 (O (O (I kR))) m3)) (F (f1 3966 Jy) (F (e9 (e6 nU (I (H kA))) (F (f1 3966 J9) (F (b5 qi J8) (F Rl (F (b5 qi z7) (F (b5 qi T7) (F (b5 qi O4) (F (b5 qi i4) (F (b5 qi Ai) (F (b5 qi Jz) b7))))))))) dB) (F (e9 (U (I nA)) (F (b5 qi J8) (F (f1 3966 Fc) (F Rd (F Rk (F (f1 3966 J9) (F (b5 qi Jz) (F (b5 qi j9) (F (b5 q13 Jx) (F (b5 qi z7) (F (b5 q13 (a7 (U (O (H kR))) N8)) (F (b5 q13 (a7 (O (O (H kR))) N8)) b7))))))))))) dC) (F (b5 q13 (a7 (U (J kT)) (e9 (O (I nA)) (F Sp b7) (U (O (I A9)))))) b7))))))))))))))))))))) dD))) (F (h7 h6 h8 (U (I lR)) (b5 (O (I lR)) (a7 (O (I mQ)) Ss))) (F (h7 h6 h8 (O (G lR)) (b5 qi r3)) (F (h7 h6 h8 (O (I nI)) (a7 (O (G nC)) r3)) (F (h7 h6 h8 (O (J lR)) (b5 (U (G lR)) T2)) (F (h7 h6 h8 (O (H nH)) (b5 (U (J lR)) T3)) (F (h7 h6 h8 (U (H nH)) Ua) (F (h7 h6 h8 (U (I nH)) (b5 (O (I nH)) T6)) (F (Gd (e6 (O (H q1a)) (U (J kB))) (F (b5 (O (H lY)) Ev) (F (b5 (O (H lY)) Sh) (F (b5 (U (J kL)) T1) (F (b5 (O (J kL)) Rr) (F (b5 (U (G kL)) Sx) (F (b5 (O (J kL)) (e9 (U (H mS)) (F (a7 (O (J lF)) y4) (F (f1 4030 Aa) (F (b5 kV Fq) (F y4 (F (b5 q1b J8) (F (f1 4030 T0) (F (b5 kV Sy) (F (e9 (O (J mS)) (F (b5 kV Sz) b7) (G (J s9))) (F (e9 (O (G mS)) (F (b5 q1b m6) (F (f1 4030 S8) (F (b5 q1b Aj) (F (f1 4030 Z8) (F (f1 4030 Ad) b7))))) iT) (F (e9 (O (I mS)) (F (b5 kV Sz) (F (f1 4030 Ad) (F (f1 4030 Sw) (F (b5 q1b Rf) (F (f1 4030 (g2 (a7 (O (G lY)) (g3 Ac)))) (F (f1 4030 Ae) b7)))))) iU) b7)))))))))) iV)) b7)))))) iW) (F (h7 h6 h8 (O (G nH)) Sx) (F (h7 h6 h8 (U (G nH)) Rq) (F (h7 h6 h8 (U (I nI)) (a7 (U (I nC)) r3)) (F (h7 h6 h8 (O (G nI)) T2) (F (h7 h6 h8 (U (G nI)) T3) (F (h7 h6 h8 (O (J nI)) Ub) (F (h7 h6 h8 (U (J nI)) T6) (F bW (F (h7 h6 h8 (O (H nF)) T1) (F (h7 h6 h8 (U (H nF)) r3) (F bX b7))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev W5:List (Nat×Nat):=[(6,18),(30,24),(24,11),(18,35),(12,17),(0,5),(6,23),(24,29),(23,10),(11,34),(17,16),(5,4),(11,22),(18,28),(17,9),(16,33),(9,21),(12,27),(11,7),(10,31),(9,13),(5,1),(7,19),(6,25),(5,8),(4,32),(3,14),(1,20),(0,26)]
abbrev G1:Nat:=18999108171
lemma Hm:G1≠0/\G1≠c7:=by decide +kernel
lemma Ys:B2 (Ip.map (fun p=>(G1:ℕ).testBit (6*p.1.val+p.2.val)))=G1:=by decide +kernel
lemma aE:m8 W5 c7=c7:=by decide +kernel
lemma Zk:m8 W5 G1=i5&&&c7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:(O0 c7).image (m8 W5)=O0 c7:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Cv g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(18999108171:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j8 c7 (O0 c7) (i6 D9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aY i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,BF] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:i6 D9 i=0
      . exact Or.inl hx0
      . by_cases hx1:i6 D9 i=c7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (aA Is (Nat.le_of_not_lt h))
 have hfin:i6 (R7 C.gates D9) C.output=G1:=by
  rw [← Ys,i6,aH,List.map_map]
  congr 1;unfold D9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=L6 (nu2:=1) (aI G1 C.gates hF Hm.1 Hm.2 12 D9 (O0 c7) Is bZ hinv C.output hfin) hs (by rw [Wo];exact hN)
 have moved:=Av W5 c7 G1 14 1 (O0 c7) hb
 rw [aE,Zk,Zj] at moved
 exact Zs moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cX (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (18999108171:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124962__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cx:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,9]⟩,⟨.or,[2,7]⟩,⟨.or,[10,13]⟩,⟨.or,[5,6]⟩,⟨.or,[3,15]⟩,⟨.and,[14,16]⟩,⟨.or,[1,12]⟩,⟨.and,[14,18]⟩,⟨.or,[15,19]⟩,⟨.or,[12,13]⟩,⟨.and,[20,21]⟩,⟨.not,[22]⟩,⟨.or,[17,21]⟩,⟨.or,[6,24]⟩,⟨.and,[23,25]⟩],26⟩
theorem cU:PEqualNP.MetaComplexity.FanInTwo Cx:=by
 intro g hg
 simp only [Cx,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124962__k15_aux
open PEqualNP.Outside.V_meta_124962__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124962__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18999108171 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18999108171 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cx, cU, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cX C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
