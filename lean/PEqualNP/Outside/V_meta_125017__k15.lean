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
namespace PEqualNP.Outside.V_meta_125017__k15_aux
open Bool renaming rec → AA, false_and → BF, noConfusion → BM, or_eq_false_iff → BN, toNat_true → BO, or_false → CB, and_true → CC, and_self → CD
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BE, and_zero → BT, le_succ_of_le → BX, zero_or → BY, xor_assoc → CA, mul → CE, beq_refl → CF, pow → CG
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, mem_flatMap → AZ, getD_cons_zero → BA, getD_cons_succ → BB, filter_sublist → BC, append_of_mem → BD, any_eq_false → BG, length_pos_of_mem → BH, getElem?_eq_none → BI, mem_append_right → BJ, reverse_nil → BK, perm_middle → BL, toFinset_cons → BV, mem_singleton → BW, getElem?_map → BZ
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BP, notMem_empty → BQ, empty_subset → BR, image_insert → BS, insert_comm → BU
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
def h8:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>h8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,h8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,h8 k (nu - 1) (insert z av))
def j9:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>j9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,j9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,j9 u (un - 1) (insert z d) av)
def An (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def m5 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,An bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def f9:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (m5 bop uop false s z s'/\f9 nu zs s') \/
   (0 < nu/\m5 bop uop true s z s'/\f9 (nu - 1) zs s')
variable {bop uop goal}
lemma H2 {k e d:ℕ} {o:ab α} (h:h8 bop uop goal k e o) (g:e<=d):h8 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma L9 {k n c nu2:ℕ} {f:ab α} (h:h8 bop uop goal k c f) (e:k<=n) (d:c<=nu2):h8 bop uop goal n nu2 f:=by
 have i:h8 bop uop goal k nu2 f:=H2 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma R6 {k nu:ℕ} {f e:ab α} (h:h8 bop uop goal k nu f) (c:f ⊆ e):h8 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bw z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bw z c)⟩)
lemma En {u un:ℕ} {d j i:ab α} (h:j9 bop uop u un d j) (f:i ⊆ j):j9 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Pb {u un m f:ℕ} {d r:ab α} (p:j9 bop uop u un d r) (s:h8 bop uop goal m f r):h8 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using H2 (R6 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Ok {u un:ℕ} {c d:ab α} (h:j9 bop uop u un c d):j9 bop uop (u+1) un c d:=inl h
lemma Oo {u un:ℕ} {d g:ab α} (h:j9 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):j9 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bw z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Op {u un:ℕ} {d m:ab α} (h:j9 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):j9 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bw z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Oe {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:j9 bop uop u un h s) (p:m5 bop uop e s z m):j9 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cj;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using En (Oo o l q j i) (bw z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using En (Op o l i) (bw z d)
lemma Of {d c:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal d g s) (i:d<=c):f9 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Ox {k nu:ℕ} {l:ab α} (h:h8 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,f9 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BX d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,g⟩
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
      simpa[c,BP f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,Of g (by omega)⟩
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
      simpa[c,BP f] using g
lemma Nx {nu:ℕ} {j:W α} {s:ab α} (h:f9 bop uop goal nu j s):h8 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cu goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,R6 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,R6 m e⟩)
lemma l9 {nu:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a,b}:ab α) c;have o:=cm a {b};simp only[bv] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a}:ab α) c;simp only[bv,aF] at m ⊢;omega
lemma aY (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:f9 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma aZ (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:f9 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Er (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=l9 f;rw[bm e] at l;have o:=bx ({a,b}:ab α) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases aN.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=l9 f;rw[bm e] at l;have o:=bx ({a}:ab α) c;simp only[bv,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def R9 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,An bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (R9 bop uop false ls s z s'/\i9 nu z zs s') \/
   (0 < nu/\R9 bop uop true ls s z s'/\i9 (nu - 1) z zs s')
variable {bop uop goal}
lemma j7 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:i9 bop uop goal nu p j s):f9 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma bH {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:i9 bop uop goal nu m i s) (l:s.card=i.length+1):i9 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=l9 (j7 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bx ({a,b}:ab ℕ) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=l9 (j7 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bx ({a}:ab ℕ) c;rw[j] at l;simp only[bv,aF] at t l;omega
lemma cL {o m:aa} {s0 s1 f4:ab ℕ} {c j:ℕ} (h1:m5 bop uop o s0 c s1) (h2:m5 bop uop m s1 j f4) (b2:¬ R9 bop uop m c s1 j f4):(∃ d2 ⊆ s0,m5 bop uop o d2 c f4)\/(j < c/\∃ sm,m5 bop uop m s0 j sm/\m5 bop uop o sm c f4):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bz _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cp (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bz _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BP z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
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
   . rw[b1,e,BU]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases aN.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ cj)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BU]
def N0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\N0 xs ys)
 | _,_=>False
lemma bG (c:W ℕ) {e d:W ℕ} (h:N0 e d):N0 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma cZ:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ N0 m h:=by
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
def o4 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (m5 bop uop false s0 z sm/\o4 bop uop un zs sm s) \/
   (0 < un/\m5 bop uop true s0 z sm/\o4 bop uop (un - 1) zs sm s)
lemma bS {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:o4 bop uop d p f l) (s:o4 bop uop e q l j):o4 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma cM {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:o4 bop uop un p f e) (g:m5 bop uop c e z d):o4 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply bS h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma aR {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:o4 bop uop d p f j) (r:f9 bop uop goal e q j):f9 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma bC {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:o4 bop uop un p r s):j9 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   j9 bop uop u d f o->o4 bop uop c p o l ->
   j9 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Oe q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Oe q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma aV:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),o4 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\o4 bop uop c L e d/\m5 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ci] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨false,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨true,0,e,by simp only[BO];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma bQ {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ f9 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,f9 bop uop goal o ys l3)->¬ N0 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->o4 bop uop h m s0 s->f9 bop uop goal f l s->i9 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    m5 bop uop p s z2 c ->
    f9 bop uop goal i l c ->
    R9 bop uop p (m.getLastD 0) s z2 c /\
    i9 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:R9 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,f4,hz,hs,s1⟩;exact ⟨A,m0,f4,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      aV d.reverse h z1 s0 s (hp ▸ b0)
     rcases cL o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:j9 bop uop d.reverse.length e1 d3 l3 :=
        En (bC p0 a0) e4
       have a2:f9 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BO];omega,q,by simpa using e⟩⟩
       have l1:h8 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Nx a2
       have h0:h8 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        H2 (Pb k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Ox h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:f9 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:f9 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BO];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BO];omega,d1,by simpa using h1⟩⟩
       have e3:f9 bop uop goal o ys s0 :=
        Of (aR a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:N0 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact bG d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':o4 bop uop (h+p.toNat) (m++[z2]) s0 c:=cM b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y false f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y true (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma Oy {k nu:ℕ} {g:ab ℕ} (h:h8 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,i9 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Ox h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,f9 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,f9 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ f9 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  cZ t (fun xs=>∃ s ⊆ g,f9 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=bQ y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma eW {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma fG {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma Ej {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true :=
 eW L f c e d
lemma v4 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=true) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true :=
 fG L f s c e d
lemma g6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma eX {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma Y8 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=br g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma fE {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aw] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BD e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BD i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma f7 (a b:ℕ):land a b=a&&&b:=rfl
lemma g2 (a b:ℕ):lor a b=a|||b:=rfl
lemma n6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma k5 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Ab (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma m8 (x:ℕ):c7 x 0=x % 64:=by rw[Ab];simp
lemma m7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by rw[Ab,Ab,Nat.div_div_eq_div_mul,cf,cg]
lemma v8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by unfold c7;apply ao;intro r;simp only[al,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma t9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by unfold c7;apply ao;intro r;simp only[al,an,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ep:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 x l+c7 y l < 64)->x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using o);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using j);have h0:x % 64+y % 64 < 64:=by simpa[m8] using c 0 (AH L)
  have d:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l h=>by
   simpa[m7] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cf,cg]
    omega
  . cases l with
    | zero=>rw[m8,m8,m8,f]
    | succ l=>rw[m7,m7,m7,g];exact e l (ct h)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 y l<=c7 x l)->x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using m);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using q);have h0:y % 64<=x % 64:=by simpa[m8] using g 0 (AH L)
  have c:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l e=>by
   simpa[m7] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cd (by simpa[cf,cg] using v);have hb':b/64 < 64^k:=cd (by simpa[cf,cg] using t);have hhd:b % 64<=a % 64:=by simpa[m8] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[m7] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[m8,m8,m8,f]
  | succ l=>rw[m7,m7,m7,j];exact d l (ct e)
def g8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g8 L
def i1 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*i1 K rest
lemma y6:∀ (L x:ℕ),x < 64^L->(x&&&g8 L=g8 L<->∀ l < L,32<=c7 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g8]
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
  rw[d];unfold g8;have t:(32+64*g8 L) % 64=32:=by omega
  have y:(32+64*g8 L)/64=g8 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[m8];exact z
    | succ l=>rw[m7];exact m l (ct p)
  . intro h;exact ⟨by simpa[m8] using h 0 (AH L),
     fun l p=>by simpa[m7] using h (l+1) (AY p)⟩
lemma L1 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):i1 K c < 64^c.length/\∀ l < c.length,c7 (i1 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[i1],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (ca _ m));have i:32+K - p.2 < 64:=by omega
  unfold i1;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,cf,cg];omega
  . cases l with
    | zero=>rw[m8];simp only[BA];omega
    | succ l =>
     rw[m7];have f:((32+K - p.2)+64*i1 K d)/64=i1 K d:=by omega
     rw[f];simpa[BB] using e l (ct h)
lemma q6 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Gf {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Ad {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma dK {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma bY {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma cN {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma dL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dP {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma p4 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def n1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n1 n
lemma Nw (L l:ℕ) (e:l < L):c7 (n1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold n1;cases l with
  | zero=>rw[m8];omega
  | succ l =>
   rw[m7];have c:(1+64*n1 L)/64=n1 L:=by omega
   rw[c];exact d l (ct e)
lemma aU (L:ℕ):g8 L=32*n1 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g8 n1;rw[c];omega
lemma cE (L:ℕ):shiftRight (g8 L) 5=n1 L:=by
 change (g8 L)>>>5=n1 L;rw[Nat.shiftRight_eq_div_pow,aU];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Py (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by unfold c7;apply ao;intro r;simp only[al,aq,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma bZ:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using e);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using d);have h0:x % 64=y % 64:=by simpa[m8] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[m7] using c (l+1) (AY h))
  omega
lemma dQ {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma eA {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Z6 (a b:ℕ):a<=a|||b:=by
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
lemma L2 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z6 (a&&&b) a
lemma Es (a b:ℕ):a&&&b<=b:=by rw[bf];exact L2 b a
lemma Fw {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Z6 a b
end BitPacked
section MaskOps
def d6 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def e5 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma eZ (M a b:ℕ):d6 M a b=d6 M b a:=by simp[d6,bf,bd,Finset.pair_comm]
lemma y9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma D7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L8 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma S2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Oq {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:g7 c o (a&&&c)) (p:g7 c o (b&&&c)) (q:z ∈ d6 M a b):g7 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ d6 c t s):=by
 simp only[d6,ba,aN,bb] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[y9] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bf,y9];simpa[ce] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,be,ce];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,ce];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
     . rw[D7] at l f ⊢;rcases r with j | i | e
       . left;rw[j,BY];exact p
       . rw[i,bd,S2 (by rw[be,ce])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,cl];exact inr (inr e)
         . rw[g,S2 (by rw[be,ce])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
lemma Os {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:g7 c h (a&&&c)) (i:z ∈ e5 M a):g7 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ e5 c o):=by
 simp only[e5,ba,bb] at i;rcases i with ⟨rfl,_⟩;rw[L8 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,ba.mpr ⟨cu _,l,j⟩⟩
def f3 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma y8 (c w:ℕ):f3 c w=true<->(w&&&c=0\/w&&&c=c):=by unfold f3;simp
lemma Fm {d x y:ℕ} {c:ab ℕ} (h:g7 d c y):g7 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma Z1 {c a b z:ℕ} {h:ab ℕ} (d:f3 c a=true) (e:g7 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):g7 c h (z&&&c):=by
 rcases (y8 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[y9,g];exact inl (by simp)
 . rw[D7,g,BY];exact e
 . rw[y9,f,bf,be,ce];exact e
 . rw[D7,f,bd,S2 (by rw[be,ce])];exact inr (inl rfl)
lemma El {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),f9 (d6 M) (e5 M) f nu zs s->(∀ w ∈ s,g7 d t (w&&&d))->∃ m,m+(s.filter (fun w=>f3 d w=true)).card<=zs.length/\h8 (d6 d) (e5 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:f3 d f=false:=by cases h:f3 d f;rfl;exact ((y8 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>f3 d w=true)=∅:=by ext x;simp only[ba,bb,BQ,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cu _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,g7 d t (w&&&d))->∀ w ∈ insert z c,g7 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (aN.mp hw).elim (fun he=>he ▸ inr (inr (bz _ _))) (fun k1=>Fm (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>f3 d w=true)).card <= (c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0)+(if f3 d b=true then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bx (({a,b}:ab ℕ).filter (fun w=>f3 d w=true)) (c.filter (fun w=>f3 d w=true))
     have k2:(({a,b}:ab ℕ).filter (fun w=>f3 d w=true)).card <= (if f3 d a=true then 1 else 0)+(if f3 d b=true then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cm _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>f3 d w=true)).card=(c.filter (fun w=>f3 d w=true)).card+(if f3 d z=true then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[d6] using (ba.mp hz).1
    have v:f3 d a=true->f3 d b=true->f3 d z=true:=fun j l=>by
     rw[y8] at j l ⊢;rcases d3 with rfl | rfl
     . rw[y9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[D7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:f3 d a=true\/f3 d b=true\/f3 d z=true
    . have i:g7 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact Z1 j a1 d3
       . exact Z1 l o (d3.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd])))
       . exact ((y8 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:f3 d a<;>cases l:f3 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cw.mpr j,cw.mpr l,cw.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Oq t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bb.mp (ba.mp hz).1
    have q:f3 d z=f3 d a:=by
     rw[e3,Bool.eq_iff_iff,y8,y8,L8 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>f3 d w=true)).card <= (c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bx (if f3 d a=true then {a} else ∅) (c.filter (fun w=>f3 d w=true));split_ifs at hu ⊢<;>simp only[bv,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>f3 d w=true)).card=(c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    by_cases j:f3 d a=true
    . have i:g7 d t (z&&&d):=((y8 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,H2 r (by omega)⟩
    . rcases Os c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,H2 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def u9:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*u9 l
lemma Fs (l:W aa) (i:ℕ):(u9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[u9]
 | cons b l c =>
  cases i with
  | zero=>simp only[u9,Nat.testBit_zero,BA];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BB,<- c i];congr 1;simp only[u9];cases b
   . simp
   . simp;omega
lemma Bu (w p:ℕ):beq (land w (CG 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def o2 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CE 2 ih)) (CE 2 ih) (beq (land w (CG 2 pq.1)) 0)) d
def n9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CE 2 ih)) (CE 2 ih) (beq (land w (CG 2 pq.2)) 0)) d
lemma oQ (c:W (ℕ×ℕ)) (w:ℕ):o2 c w=u9 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CE 2 (o2 e w))) (CE 2 (o2 e w)) (beq (land w (CG 2 d.1)) 0)=_;rw[Bu,f,bq,u9];cases w.testBit d.1<;>simp
lemma oP (c:W (ℕ×ℕ)) (w:ℕ):n9 c w=u9 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CE 2 (n9 e w))) (CE 2 (n9 e w)) (beq (land w (CG 2 d.2)) 0)=_;rw[Bu,f,bq,u9];cases w.testBit d.2<;>simp
lemma Pl {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r false=if h:r < l.length then f l[r] else false:=by simp only[cn,BZ];by_cases h:r < l.length<;>simp[h]
lemma p6 (c:W (ℕ×ℕ)) (w r:ℕ):(o2 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else false:=by rw[oQ,Fs,Pl]
lemma p5 (c:W (ℕ×ℕ)) (w r:ℕ):(n9 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else false:=by rw[oP,Fs,Pl]
lemma fN (c:W (ℕ×ℕ)) (a b:ℕ):o2 c (a&&&b)=o2 c a&&&o2 c b:=by apply ao;intro r;rw[al,p6,p6,p6];split_ifs<;>simp
lemma fY (c:W (ℕ×ℕ)) (a b:ℕ):o2 c (a|||b)=o2 c a|||o2 c b:=by apply ao;intro r;rw[an,p6,p6,p6];split_ifs<;>simp
lemma fL (c:W (ℕ×ℕ)) (a b:ℕ):n9 c (a&&&b)=n9 c a&&&n9 c b:=by apply ao;intro r;rw[al,p5,p5,p5];split_ifs<;>simp
lemma fX (c:W (ℕ×ℕ)) (a b:ℕ):n9 c (a|||b)=n9 c a|||n9 c b:=by apply ao;intro r;rw[an,p5,p5,p5];split_ifs<;>simp
lemma fP {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=true) (a:ℕ):o2 c (M^^^a)=(2^c.length - 1)^^^o2 c a:=by
 apply ao;intro r;rw[aq,ap,p6,p6];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
lemma fM {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=true) (a:ℕ):n9 c (M^^^a)=(2^c.length - 1)^^^n9 c a:=by
 apply ao;intro r;rw[aq,ap,p5,p5];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
def M5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Fy (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def n3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Fy (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Fy (p,q)).map fun q=>(p,q))
lemma Z4 (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ n3 M c d<->g ∈ M5 M c d:=by
 simp only[n3,M5,bg,AZ,ar,bs];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Fy (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma R8 (M c:ℕ) (e:W ℕ):∀ f ∈ n3 M c e,M.testBit f.1=true/\c.testBit f.1=true/\M.testBit f.2=true/\c.testBit f.2=false:=by intro f d;rw[Z4] at d;simp only[M5,AZ,ar,bs,af,cc] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g1 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive Z where
 | nil:Z
 | cons:H->ℕ->ℕ->ℕ->ℕ->Z->Z
section FastEval
lemma f8 {α}(a b:α):(if True then a else b)=a:=rfl
lemma h6 {α}(a b:α):(if false=true then a else b)=b:=rfl
def Y2 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Gx {α:Type}(n:ℕ)(f:ℕ->α):Y2 n f=f n:=rfl
lemma f2 (x y:aa):AA y true x=(x||y):=by cases x<;>rfl
lemma fW (x y:aa):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Fi {c t:aa}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma dR {c t:aa}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def i6 (a b c d:ℕ):aa:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def A5 (a b c:ℕ):aa:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma fQ (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):i6 c a b s=true:=by unfold i6;simp only[k5];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma fD (c a s:ℕ)(h:c=0\/c=a\/c < s):A5 c a s=true:=by unfold A5;simp only[k5];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Af (c a b s:ℕ):i6 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold i6;simp only[k5];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,h6];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,h6];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,h6];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def d8 (b:aa)(a:H):ℕ:=AA a.s0 a.s1 b
def a8 (c:aa)(b:W H):ℕ:=AG 0 (fun d _ a=>lor (d8 c d) a) b
lemma z6 (d:aa):a8 d []=0:=rfl
lemma o5 (d:aa)(w:H)(c:W H):a8 d (w::c)=(d8 d w)|||a8 d c:=rfl
lemma v9 (d:aa)(c e:W H):a8 d (c++e)=a8 d c|||a8 d e:=by induction c with | nil=>simp[z6] | cons x xs f=>simp[o5,f,bc]
lemma R7 (d:aa)(l:W H):a8 d l.reverse=a8 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,v9,c,o5,o5,z6,cl,bd]
lemma j3 (d:aa)(c:W H)(r:ℕ):(a8 d c).testBit r=c.any (fun w=>(d8 d w).testBit r):=by induction c with | nil=>simp[z6] | cons w c e=>simp[o5,e]
def a6 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def c6 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
def N2 (a:aa):W H->W ℕ | []=>[] | _::tl=>let d:=N2 a tl;match tl,d with | [],_=>[0] | w2::_,f4::_=>lor (d8 a w2) f4::d | _,[]=>[0]
lemma eF (d:aa):∀ c:W H,N2 d c=match c with | []=>[] | _::e=>a8 d e::N2 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold N2};simp only[f];rfl}}
lemma i7 (c:W H):a6 c=a8 false c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (a6 c)=lor w.s0 (a8 false c);rw[d]
lemma M6 (c:W H):c6 c=a8 true c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (c6 c)=lor w.s1 (a8 true c);rw[d]
def g4:W H->ℕ | []=>0 | w::tl=>lor w.tt (g4 tl)
lemma Q9 {w:H}{c:W H}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(g4 c).testBit r=true:=by induction c with | nil=>cases e | cons x tl f =>{simp only[g4,g2,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Pf {w:H}{e:W H}(d:w ∈ e):w.tt<=g4 e :=
 Fw (fun _ c=>Q9 d c)
lemma cP {x:ℕ}{w:H}{f:W H}(e:w ∈ f):lor x w.tt<=lor x (g4 f) :=
 Fw fun r h=>by
  simp only[g2,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (Q9 e d)
lemma cQ {a b:H}{g:W H}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=g4 g :=
 Fw fun r h=>by
  simp only[g2,an,ad] at h
  rcases h with f | e
  . exact Q9 d f
  . exact Q9 c e
def d9:W H->ℕ | []=>0 | w::tl=>w.s1|||d9 tl
def b9:W H->ℕ | []=>0 | w::tl=>(w.s1&&&d9 tl)|||b9 tl
lemma Z9 (c d:W H):d9 (c++d)=d9 c|||d9 d:=by induction c with | nil=>simp[d9] | cons w tl e=>simp[d9,e,bc]
lemma Fr (d c:W H):b9 (d++c)=(d9 d&&&d9 c)|||b9 d|||b9 c:=by induction d with | nil=>simp[d9,b9] | cons w e f=>simp only[cb,b9,d9,Z9,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 e).testBit r<;>cases (b9 c).testBit r<;>rfl
lemma Fl (l:W H):d9 l.reverse=d9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Z9,c];simp[d9,bd]
lemma v6 (c:W H):d9 c=c6 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||d9 d=lor w.s1 (c6 d);rw[e];rfl
lemma Ps (l:W H):b9 l.reverse=b9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Fr,Fl,c];simp only[d9,b9,cl,BT];rw[bf,bd]
lemma Fp (c:W H)(r:ℕ):(d9 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[d9] | cons w tl d=>simp[d9,d]
lemma L0 (i:W H)(r:ℕ):(b9 i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[b9,an,al,BN,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Fp,bp];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Fp,bp];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def r6 (d:W H)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma z3 (c:W H):∀ s d k,r6 c s d k=k (s|||d9 c) (d|||(s&&&d9 c)|||b9 c):=by induction c with | nil=>intro s d k;simp[r6,d9,b9] | cons w e f =>{intro s d k;change r6 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[d9,g2,bc]};{simp only[d9,b9,g2,f7];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>rfl}}
def h5 (a:ℕ)(b:H):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def w6 (a:ℕ)(b:H):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def j1 (d:ℕ):W H->ℕ | []=>0 | w::tl=>w6 d w|||j1 d tl
lemma Pe (c:ℕ)(d e:W H):j1 c (d++e)=j1 c d|||j1 c e:=by induction d with | nil=>simp[j1] | cons w tl f=>simp[j1,f,bc]
lemma cO (c:ℕ)(l:W H):j1 c l.reverse=j1 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Pe,d];simp[j1,bd]
lemma cT (c:ℕ)(d:W H)(r:ℕ):(j1 c d).testBit r=d.any (fun w=>(w6 c w).testBit r):=by induction d with | nil=>simp[j1] | cons w tl e=>simp[j1,e]
def i8 (b:ℕ)(e:W H)(a:ℕ)(f:ℕ->aa):aa:=AG f (fun d _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Fq (c:ℕ)(e:W H):∀ d k,i8 c e d k=(e.all (h5 c)&&k (d|||j1 c e)):=by induction e with | nil=>intro d k;simp[i8,j1] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (i8 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (i8 c f (lor d w.a0) k) (i8 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[k5,g,all_cons,h5,w6,j1,g2,bc];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def h7 (a:ℕ)(c:W H):aa:=r6 c 0 0 fun _ e=>let b:=xor a e;i8 b c 0 fun d=>beq d a
lemma M1 (c:ℕ)(d:W H):h7 c d=(d.all (h5 (c^^^b9 d))&&beq (j1 (c^^^b9 d) d) c):=by unfold h7;rw[z3,Fq];simp
def r8 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) true (beq (lor f d) b)) true (beq (lor e c) b)) true (beq (lor e d) b)
def b5 (c b a:W H):W H:=c.reverse++(b.reverse++a)
def J1 (d:ℕ)(b:W H):aa:=AG false (fun c _ a=>AA a true (beq d c.tt)) b
lemma Ak (z:ℕ)(c:W H):J1 z c=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (J1 z d) true (beq z x.tt)=_;rw[k5,e,bq,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def q1 (a b:ℕ)(c:W H):aa:=AA (AA (AA true false (J1 b c)) false (beq b a)) false (beq b 0)
def H5 (b:ℕ)(a:W H):aa:=AA (AA true false (J1 b a)) false (beq b 0)
def I0 (a c:ℕ)(b:W H):aa:=AA (AA true false (J1 c b)) false (beq c a)
lemma Pm {c z:ℕ}{d:W H}(g:z≠0)(f:z≠c)(e:z ∉ d.map H.tt):q1 c z d=true:=by unfold q1;simp only[k5,Ak];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map H.tt).contains z=false:=by{cases h:(d.map H.tt).contains z;{rfl};{exact absurd (bl.mp h) e}};simp only[l,j,i,h6]
lemma bE {c z:ℕ}{d:W H}(h:q1 c z d=true):H5 z d=true:=by unfold q1 at h;unfold H5;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
lemma bN {c z:ℕ}{d:W H}(h:q1 c z d=true):I0 c z d=true:=by unfold q1 at h;unfold I0;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
def Jb (c a:W H)(d:W H->aa):aa:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma fZ (d:W H):∀ c k,Jb d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Jb d (x::c) k=_;rw[e];simp
def j5 (a:ℕ)(b:W H):aa:=AG false (fun c d _=>AG (beq c.tt a) (fun _ _ _=>false) d) b
lemma H7 (c:ℕ)(d:W H):j5 c d=(d.map H.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[j5];rfl | cons _ _=>simp[j5]}
def u5 (d:aa)(a b:ℕ)(f:W H):aa:=AG false (fun c h _=>AG (AA (AA false (beq c.tt b) d) true (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) true (beq (land c.tt g.tt) a)) (fun _ _ _=>false) e) h) f
def q3 (k:aa)(g a b:ℕ)(n:W H):aa:=AG false (fun d o _=>AG (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _=>false) m) l) o) n
def Bv (b:W H):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma w8 (c:W H):Bv c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Bv _+1=_+1;rw[d]
def n5 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def n7 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def U:W H->Z | []=>.nil | w::tl=>.cons w (c6 tl) (a6 tl) (b9 tl) (lor w.tt (g4 tl)) (U tl)
def Gc (b:Z):W H:=Z.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Pc (c:W H):Gc (U c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Gc (U d)=w::d;rw[e]
def Ah (h:W H)(b c a f:ℕ)(d:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Gq (b:W H)(c:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Jb b [] fun a=>Ah a 0 0 0 0 .nil c
def z4 (j:ℕ)(h:W H)(b c a f:ℕ)(e:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) false (beq j d.tt)) h b c a f e
def T7 (a:ℕ)(c:Z):aa:=Z.rec false (fun e _ _ _ d _ b=>AA false (AA b true (beq a e.tt)) (beq (land a d) a)) c
def R3 (k:ℕ)(f e:W H)(c:Z)(m:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Z.rec (z4 k e 0 0 0 0 .nil fun h g a j b=>z4 k f h g a j b m) (fun l d i a j _ _=>z4 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>z4 k f h g a' j' b m) c
def q7 (b:ℕ)(e f:H)(d c:W H)(a:Z)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (R3 b d c a g) false (T7 b a)) false (beq b f.tt)) false (beq b e.tt)) false (beq b 0)
def q8 (b c:ℕ)(f g:H)(e d:W H)(a:Z)(h:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (R3 c e d a h) false (T7 c a)) false (beq c g.tt)) false (beq c f.tt)) false (beq c b)
lemma eJ (d:W H):∀ c k,Ah d (c6 c) (a6 c) (b9 c) (g4 c) (U c) k=k (c6 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (U (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by{rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change Ah e (c6 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c6 c))) (g4 (w::c)) (U (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma H8 (c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):Gq c k=k (c6 c) (a6 c) (b9 c) (g4 c) (U c):=by unfold Gq;rw[fZ];simp only[AE];change Ah c.reverse (c6 []) (a6 []) (b9 []) (g4 []) (U []) k=_;rw[eJ];simp only[List.reverse_reverse,AE]
lemma Ph (z:ℕ)(d:W H):∀ c k,z4 z d (c6 c) (a6 c) (b9 c) (g4 c) (U c) k=(!(d.map H.tt).contains z&&k (c6 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (U (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[z4] | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by{rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change AA (motive:=fun _=>aa) (z4 z e (c6 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c6 c))) (g4 (w::c)) (U (w::c)) k) false (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,bq,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Fz (z:ℕ)(c:W H):T7 z (U c)=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) false (AA (T7 z (U d)) true (beq z x.tt)) (beq (land z (lor x.tt (g4 d))) z)=_;rw[j,bq,AK];cases h:beq (land z (lor x.tt (g4 d))) z;{dsimp only;cases f:(List.map H.tt (x::d)).contains z;{simp only[bq,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bl.mp f);have m:land w.tt (lor x.tt (g4 d))=w.tt:=ao fun r=>by{rw[f7,al];cases e:w.tt.testBit r;{simp};{have i:=Q9 (c:=x::d) l e;simp only[g4,g2] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Eo (z:ℕ)(e f c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):R3 z e f (U c) k=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c6 (b5 e f c)) (a6 (b5 e f c)) (b9 (b5 e f c)) (g4 (b5 e f c)) (U (b5 e f c))):=by have p:∀ m o d q l,m=c6 c->o=a6 c->d=b9 c->q=g4 c->l=U c->(z4 z f m o d q l fun i j t r h=>z4 z e i j t r h k)=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c6 (b5 e f c)) (a6 (b5 e f c)) (b9 (b5 e f c)) (g4 (b5 e f c)) (U (b5 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Ph];simp only[Ph,b5];cases (e.map H.tt).contains z<;>cases (f.map H.tt).contains z<;>simp};unfold R3;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[U];have s:lor (b9 g) (land w.s1 (c6 g))=b9 (w::g):=by{rw[<- v6];change b9 g|||(w.s1&&&d9 g)=(w.s1&&&d9 g)|||b9 g;exact bd _ _};exact p (lor w.s1 (c6 g)) (lor w.s0 (a6 g)) (lor (b9 g) (land w.s1 (c6 g))) (lor w.tt (g4 g)) (U (w::g)) rfl rfl s rfl rfl}
lemma Oc (z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map H.tt).contains z=(beq z a.tt||beq z b.tt||(d.map H.tt).contains z||(e.map H.tt).contains z||(c.map H.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>rfl
lemma R1 (z:ℕ){f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):q7 z a b d e (U c) k=(H5 z f&&k (c6 (b5 d e c)) (a6 (b5 d e c)) (b9 (b5 d e c)) (g4 (b5 d e c)) (U (b5 d e c))):=by unfold q7 H5;rw[Fz,Eo,Ak,Oc z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
lemma R2 (f z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):q8 f z a b d e (U c) k=(I0 f z g&&k (c6 (b5 d e c)) (a6 (b5 d e c)) (b9 (b5 d e c)) (g4 (b5 d e c)) (U (b5 d e c))):=by unfold q8 I0;rw[Fz,Eo,Ak,Oc z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
def n2 (b:ℕ)(e:Z)(a:ℕ)(f:ℕ->aa):aa:=Z.rec f (fun d _ _ _ _ _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Pj (c:ℕ)(e:Z):∀ d k,n2 c e d k=i8 c (Gc e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (n2 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n2 c f (lor d w.a0) k) (n2 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def S5 (a:ℕ)(c:Z):aa:=Z.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (n2 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Od (c:ℕ)(d:W H)(h:b9 d=c):h7 c d=beq (c6 d) c:=by rw[M1,h,Nat.xor_self];have g:d.all (h5 0)=true:=bk.mpr fun w _=>by{simp[h5]};have f:∀ l:W H,j1 0 l=c6 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[j1,w6,f7,Nat.zero_and,CF,↓reduceIte,e];rfl};rw[g,f d];simp
lemma cY (c:ℕ)(e:W H):S5 c (U e)=h7 c e:=by cases e with | nil=>unfold S5 U;rw[M1];simp[j1] | cons w d =>{unfold S5;dsimp only[U];have h:lor (b9 d) (land w.s1 (c6 d))=b9 (w::d):=by{rw[<- v6];change b9 d|||(w.s1&&&d9 d)=(w.s1&&&d9 d)|||b9 d;exact bd _ _};rw[h];cases g:beq (b9 (w::d)) c;{change n2 (xor c (b9 (w::d))) (U (w::d)) 0 (fun f=>beq f c)=_;rw[Pj,Pc,Fq,M1];simp};{exact (Od c (w::d) (beq_eq.mp g)).symm}}
def R0 (d j e h:ℕ)(g f:W H)(i:Z):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=i8 a g p fun t=>i8 a f t fun u=>n2 a i u fun v=>beq v d;AA (AA false (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);Z.rec (r6 g e 0 fun n k=>r6 f n k fun o l=>b o l) (fun s c _ q _ _ _=>r6 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>r6 f n k fun o l=>b o l) i
lemma Qf (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,f7];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma r3 (w:H)(c:W H):lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _
lemma Pr (h f:ℕ)(d e c:W H)(g:ℕ):(i8 h d g fun l=>i8 h e l fun j=>n2 h (U c) j fun i=>beq i f)=((b5 d e c).all (h5 h)&&beq (g|||j1 h (b5 d e c)) f):=by simp only[b5,Pj,Pc,Fq,all_append,all_reverse,Pe,cO,bc,Bool.and_assoc]
lemma Z0 (c f e:ℕ)(d:W H)(g:ℕ->aa)(i:f=c6 d)(m:e=b9 d)(l:∀ h,h=c^^^b9 d->g h=(d.all (h5 h)&&beq (j1 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=h7 c d:=by subst i m;cases j:beq (b9 d) c;{rw[M1,n6,l _ rfl]};{exact (Od c d (beq_eq.mp j)).symm}
lemma Ns (g:ℕ)(f:H)(d e c:W H):R0 g f.s0 f.s1 f.a0 d e (U c)=h7 g (f::b5 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=i8 h d c0 fun c1=>i8 h e c1 fun z=>n2 h (U c) z fun y=>beq y g
  AA (AA false (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^b9 (f::b5 d e c)->i h=((f::b5 d e c).all (h5 h)&&beq (j1 h (f::b5 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Pr,Qf,h5,w6,all_cons,j1];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=d9 c->t=b9 c ->
   (((f.s1|||l)|||d9 d)|||d9 e)=c6 (f::b5 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&d9 d)|||b9 d)|||(((f.s1|||l)|||d9 d)&&&d9 e)|||b9 e)=b9 (f::b5 d e c):=by
  rintro _ _ rfl rfl;rw[<- v6];simp only[b5,b9,d9,Fr,Z9,Ps,Fl];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 c).testBit r<;>rfl
 unfold R0;cases c with
 | nil=>dsimp only[U];rw[z3,z3];have ⟨a,b⟩:=m 0 0 rfl rfl;exact Z0 g _ _ (f::b5 d e []) i (by simpa[cl] using a) (by simpa[cl,BT,BY] using b) o
 | cons w j=>dsimp only[U];rw[z3,z3];have v:lor w.s1 (c6 j)=d9 (w::j):=(v6 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (r3 w j);exact Z0 g _ _ (f::b5 d e (w::j)) i a b o
def Y6 (c o d n:ℕ)(b:H)(g f:W H)(e:Z):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA false (i8 a g (lor i b.s0) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (i8 a g (lor i b.a0) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (i8 a g (lor i b.s1) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA false (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);Z.rec (r6 g (lor d b.s1) (land d b.s1) fun s p=>r6 f s p fun t q=>h t q) (fun w j _ u _ _ _=>r6 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>r6 f s p fun t q=>h t q) e
lemma Nt (i:ℕ)(f c:H)(e g d:W H):Y6 i f.s0 f.s1 f.a0 c e g (U d)=h7 i (f::c::b5 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA false (i8 h e (lor c0 c.s0) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (i8 h e (lor c0 c.a0) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i)
    (i8 h e (lor c0 c.s1) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA false (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^b9 (f::c::b5 e g d)->j h=((f::c::b5 e g d).all (h5 h)&&beq (j1 h (f::c::b5 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Pr,Qf,h5,w6,all_cons,j1];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bc]
 have o:∀ m pd,m=d9 d->pd=b9 d ->
   ((((f.s1|||c.s1)|||m)|||d9 e)|||d9 g)=c6 (f::c::b5 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&d9 e)|||b9 e)|||((((f.s1|||c.s1)|||m)|||d9 e)&&&d9 g)|||b9 g)=b9 (f::c::b5 e g d):=by
  rintro _ _ rfl rfl;rw[<- v6];simp only[b5,b9,d9,Fr,Z9,Ps,Fl];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 g).testBit r<;>cases (d9 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 g).testBit r<;>cases (b9 g).testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>rfl
 unfold Y6;cases d with
 | nil=>dsimp only[U];rw[z3,z3];have ⟨a,b⟩:=o 0 0 rfl rfl;exact Z0 i _ _ (f::c::b5 e g []) j (by simpa[g2,cl] using a) (by simpa[g2,f7,cl,BT,BY] using b) p
 | cons w l=>dsimp only[U];rw[z3,z3];have hp:lor w.s1 (c6 l)=d9 (w::l):=(v6 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (r3 w l);exact Z0 i _ _ (f::c::b5 e g (w::l)) j a b p
def Y4 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:Z):aa:=Z.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def Y3 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:Z):aa:=Z.rec (e c) (fun d _ _ _ _ i b=>AA (AA (Y4 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Ei (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:Z):aa:=Z.rec d (fun c _ _ _ _ i b=>AA (AA (Y3 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma fS (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W H):Y4 c g d f e (U h)=match h.filter (fun w=>!h5 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (Y4 c g d f e (U i)) (beq (land c w.a0) 0)) (Y4 c g d f e (U i)) (beq (land c w.s0) 0)=_;have l:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma fR (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W H):Y3 c i g f e (U j)=match j.filter (fun w=>!h5 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (Y4 c g f e w.tt (U h)) (Y3 c i g f e (U h)) (beq (land c w.a0) 0)) (Y3 c i g f e (U h)) (beq (land c w.s0) 0)=_;have m:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,fS,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h5 c w)<;>rfl}
lemma Qk (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W H):Ei c i g f e (U l)=match l.filter (fun w=>!h5 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (Y3 c g f e w.tt (U h)) (Ei c i g f e (U h)) (beq (land c w.a0) 0)) (Ei c i g f e (U h)) (beq (land c w.s0) 0)=_;have p:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,fR,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h5 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def H6 (a:ℕ)(b:Z):aa:=Z.rec false (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma L6 (c:ℕ){d:W H}(h:d.length=1):H6 c (U d)=j5 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def D9 (k:aa)(g a b:ℕ)(l:Z):aa:=Z.rec false (fun d _ _ _ _ o _=>Z.rec (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e _ _ _ _ m _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h _ _ _ _ n _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _ _ _ _ _=>false) n) m) o) l
lemma S4 (h:aa)(f d e:ℕ)(g:W H):D9 h f d e (U g)=q3 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma dX (f d e:ℕ){g:W H}(h:g.length=3):q3 false f d e g=q3 true f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def Aa (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->Z->aa)(b:H)(t:W H)(q r:ℕ)(n:Z):aa:=let a:=xor m b.tt;AA false (let d:=sub y b.c;AA false (AA false (AA false (AA false (AA false (R3 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD false (fun a _=>AD false (fun v _=>AD false (fun u _=>let s:H:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA false (let j:=sub d b.c;AA false (AA false (AD false (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) true (AA false (AD false (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA true false (T7 a n))) (AA true false (beq a b.tt))) (AA true false (beq a m))) (AA true false (beq a 0))) (beq (land d c) c)) (A5 x b.tt a)
def M2 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->Z->aa)(q:Z)(a:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) true (Aa i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def q2 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=M2 f g e d h i a b c j [] 0
abbrev f1:=H->H->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev m6:=H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev E4:=H->H->W H->W H->Z->ℕ->aa
def C2 (i:ℕ)(m n:f1)(q:H)(h g f:ℕ)(j:W H)(l:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) true (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) true (AA false (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def O0 (k h:ℕ)(n:f1)(q:H)(d j i:ℕ)(l:W H)(m:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) true (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) false (ble (lor d r) h)) m o p
def Aj (j:ℕ)(m:f1)(p:H)(i h g:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) true (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def N9 (i l:ℕ)(p k:f1)(m:H)(f h g:ℕ)(j:W H)(o:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) true (AA (AA (AA false (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) false (ble (land f e.tt) l)) false (ble e.tt l))) (AA (Aj i k m f h g j d (e::c) (lor a e.s1)) (AA (Aj i k m f h g j d (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q26 (i l:ℕ)(o k:f1)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) true (AA (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) false (ble (lor e c.tt) l)) (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) true (AA false (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q25 (i k:ℕ)(l o:f1)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) true (AA false (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) true (AA (AA (AA (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) false (ble (land e c.tt) k)) false (ble c.tt k)) (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Iu (f:ℕ)(g h:f1)(k:Z)(c:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) true (C2 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Iv (e f:ℕ)(g h:f1)(l:Z)(i:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) true (AA (AA (q25 e f g h b b.tt b.lo b.hi d c [] a) (q26 e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (C2 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Iw (f e:ℕ)(i h:f1)(l:Z)(g:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) true (AA (N9 f e i h a a.tt a.lo a.hi d c [] b) (O0 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble m e)) l g k
def Aq (a e:ℕ)(c d:f1)(g:Z):aa:=AA (Z.rec false (fun f _ _ _ _ b _=>AA (Iv a e c d g [] 0) (AA (Iw a e c d b [f] f.s1) true (C2 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Iu a c d g [] 0) (beq e 0)
def j2 (e g:f1)(i:H)(f:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) true (g i h b d f a c (lor i.tt h.tt))) true (e i h b d f a c (land i.tt h.tt))) m k l
def Mx (j:ℕ)(h f:f1)(i:H)(e:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) true (AA (AA (f i g d b e c a (lor i.tt g.tt)) false (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) true (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Mw (i:ℕ)(e j:f1)(h:H)(g:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) true (j h f d b g c a (lor h.tt f.tt))) true (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) false (ble (land h.tt f.tt) i)) false (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def l8 (g:ℕ)(c:f1)(i:H)(h:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) true (AA (c i f b e h a d (lor i.tt f.tt)) false (ble (lor i.tt f.tt) g))) false (ble (lor i.tt n) g)) m k l
def E2 (c:f1)(k:H)(f:W H)(l:Z)(i:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) true (c k g b e f a d (lor k.tt g.tt))) l i j
def k6 (j:ℕ)(h d:f1)(i:H)(f:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) true (AA (AA (h i g c e f b a (land i.tt g.tt)) false (ble (land i.tt g.tt) j)) false (ble g.tt j))) (AA (E2 d i f a (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def A8 (b d:f1)(j:Z)(e:W H)(i:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) true (j2 b d g c f [] a)) j e i
def U0 (f:ℕ)(b c:f1)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) true (AA (AA (Mw f b c g e d [] a) (Mx f b c g e d [] a) (ble g.tt f)) (j2 b c g e d [] a) (beq g.tt f))) k h j
def A9 (f:ℕ)(g e:f1)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) true (AA (k6 f g e c d b [] a) (l8 f e c d b [] a) (ble c.tt f))) false (ble l f)) k h j
def p7 (d:ℕ)(a b:f1)(f:Z):aa:=AA (Z.rec false (fun e _ _ _ _ c _=>AA (U0 d a b f [] 0) (AA (A9 d a b c [e] e.s1) true (j2 a b e [] c [] 0)) (beq e.tt d)) f) (A8 a b f [] 0) (beq d 0)
def y5 (g j:m6)(k:H)(h:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) true (j k i c f b e h a d (lor k.tt i.tt))) true (g k i c f b e h a d (land k.tt i.tt))) p m o n
def Q1 (l:ℕ)(j i:m6)(k:H)(h:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) true (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) false (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) true (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def Q0 (k:ℕ)(g l:m6)(j:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) true (l j h f c e b i d a (lor j.tt h.tt))) true (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) false (ble (land j.tt h.tt) k)) false (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def F2 (i:ℕ)(d:m6)(k:H)(j:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) true (AA (d k h c g b f j a e (lor k.tt h.tt)) false (ble (lor k.tt h.tt) i))) false (ble (lor k.tt q) i)) p m o n
def E3 (d:m6)(n:H)(i:W H)(o:Z)(k:W H)(m l:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) true (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def F1 (l:ℕ)(j e:m6)(k:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) true (AA (AA (j k h d g c f i b a (land k.tt h.tt)) false (ble (land k.tt h.tt) l)) false (ble h.tt l))) (AA (E3 e k i a (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def F3 (c e:m6)(i:Z)(a:W H)(k j:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) true (y5 c e g d f [] b a)) i a k j
def O1 (g:ℕ)(c d:m6)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) true (AA (AA (Q0 g c d h f e [] b a) (Q1 g c d h f e [] b a) (ble h.tt g)) (y5 c d h f e [] b a) (beq h.tt g))) j a l k
def F4 (g:ℕ)(h f:m6)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) true (AA (F1 g h f d e c [] b a) (F2 g f d e c [] b a) (ble d.tt g))) false (ble m g)) j a l k
def p9 (d:ℕ)(a b:m6)(e:Z):aa:=AA (Z.rec false (fun f _ _ _ _ c _=>AA (O1 d a b e [] 0 0) (AA (F4 d a b c [f] f.s1 f.s0) true (y5 a b f [] c [] 0 0)) (beq f.tt d)) e) (F3 a b e [] 0 0) (beq d 0)
def r9 (j t:ℕ)(m n p q:f1)(l:H)(f i h:ℕ)(g:W H)(k:Z)(r:W H)(s:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) true (AA (AA (AA false (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA false (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) true (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def I6 (k h r:ℕ)(m o:f1)(s:H)(b j i:ℕ)(g:W H)(l:Z)(p:W H)(q:ℕ):aa:=Z.rec (fun _ _=>false) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) true (AA (AA (AA false (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) false (ble (lor b f.tt) h))) false (ble (lor b t) h)) l p q
def fB (j q:ℕ)(l n:f1)(r:H)(f i h:ℕ)(g:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) true (AA (AA false (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def A4 (j k o:ℕ)(q m s n:f1)(l:H)(d i h:ℕ)(g:W H)(p:Z)(t:W H)(u:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) true (AA (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA (AA (AA false (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) false (ble (land d e.tt) k)) false (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) true (AA (AA (s l e b a g f c (land d e.tt)) false (ble (land d e.tt) k)) false (ble e.tt k))) (beq e.tt o))) (AA (fB j o m n l d i h g c (e::f) (lor b e.s1)) true (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Gv (f e j k:ℕ)(i g m h:f1)(p:Z)(l:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) true (AA (AA (AA (N9 f e i g a a.tt a.lo a.hi d b [] c) (O0 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (A4 f e j i g m h a a.tt a.lo a.hi d b [] c) (I6 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (A4 f e k i g m h a a.tt a.lo a.hi d b [] c) (I6 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) false (ble q e)) p l o
def Gu (e k l:ℕ)(f g i j:f1)(o:Z)(h:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) true (AA (AA (C2 e f g b b.tt b.lo b.hi d c [] a) (r9 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (r9 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Gi (e q m n:ℕ)(k l o p:f1)(r:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (p7 q (fun d h b a g f c i=>AA (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Gv e q m n k l o p j [d] d.s1) true (AA (AA (C2 e k l d d.tt d.lo d.hi [] j [] 0) (r9 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (r9 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Gu e m n k l o p r [] 0) (beq q 0)
def Gt (g e h:ℕ)(l j k f:f1)(o:Z)(i:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) true (AA (AA (A4 g e h l j k f a a.tt a.lo a.hi d b [] c) (I6 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (k6 e k f a d b [] c) (l8 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) false (ble p e)) o i n
def Gs (i h:ℕ)(j k f g:f1)(n:Z)(e:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) true (AA (r9 i h j k f g d d.tt d.lo d.hi b c [] a) (j2 f g d b c [] a) (beq d.tt h))) n e m
def Gh (h p g:ℕ)(n o l m:f1)(q:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (p7 p (fun d k c a f e b i=>AA (AA (AA false (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA false (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Gt h p g n o l m j [d] d.s1) true (AA (r9 h g n o l m d d.tt d.lo d.hi [] j [] 0) (j2 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Gs h g n o l m q [] 0) (beq p 0)
def Br (g:ℕ)(l m:E4)(q:H)(j f i:ℕ)(h:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) true (AA false (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) true (AA false (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Hb (j h:ℕ)(m:E4)(q:H)(e i p:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) true (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) false (ble (lor e r) h)) l n o
def Gg (h:ℕ)(k:E4)(p:H)(o g n:ℕ)(i:W H)(j:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) true (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Ha (g l:ℕ)(o k:E4)(n:H)(i e j:ℕ)(h:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) true (AA (AA (AA false (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) false (ble (land i a.tt) l)) false (ble a.tt l))) (AA (Gg g k n i e j h b (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Hd (f e:ℕ)(h g:E4)(j:Z)(b:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) true (AA (Ha f e h g a a.tt a.lo a.hi d c [] b) (Hb f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble l e)) j b k
def Hc (e:ℕ)(f g:E4)(i:Z)(a:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) true (Br e f g d d.tt d.lo d.hi b c [] a)) i a j
def S6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):E4:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA false (q7 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;n5 b m e g h f (xor f h) k l fun i=>AD false (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def S7 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):E4:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA false (q8 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;n7 b n e g h f (xor f h) l m fun i=>AD false (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Ez (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(p:Z):aa:=let m:=S6 b g c s a;let n:=S7 r b g c s a;AA (Z.rec false (fun d _ _ _ _ k _=>AA (p9 o (fun d l _ _ i f j h e q=>AA false (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA false (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Hd b o m n k [d] d.s0) true (Br b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Hc b m n p [] 0) (beq o 0)
def T0 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA false (q7 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;n5 a p e i j f (xor f j) l m fun d=>AD false (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def T3 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA false (q8 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;n7 a q e i j f (xor f j) m n fun d=>AD false (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Ft (n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(a0 b0 a:H)(j:ℕ)(p o:W H)(h:Z)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (q7 v a0 b0 p o h fun r u l c0 y=>n5 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (Y6 n d e g a p o h)) (r8 n j d g a.s0 a.a0)) (beq (land c f) f)
def Fx (s n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(b0 c0 a:H)(j:ℕ)(p o:W H)(h:Z)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (q8 s w b0 c0 p o h fun r v l d0 z=>n7 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (Y6 n d e g a p o h)) (r8 n j d g a.s0 a.a0)) (beq (land c f) f)
def Pp (f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(z y:W H)(u:Z)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA false (let g:=land p h;AA false (q7 x k l z y u fun r w o d0 b0=>n5 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Pu (u f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(a0 z:W H)(v:Z)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA false (let g:=land p h;AA false (q8 u y k l a0 z v fun r x o e0 c0=>n7 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def L5 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->Z->aa)(k:ℕ->ℕ->ℕ->Z->aa)(t:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA false (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA false (Pp f b a l p q n m h s c g j d) o) true (AA false (Ft f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) true (AA false (Ft f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) true (AA false (q7 s p q n m h fun y x u c0 a0=>let v:=land g d;n5 a s g j v d (xor d v) p q fun r=>AD false (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def L7 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->Z->aa)(u:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA false (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA false (Pu h f b a m q r o n i t c g k d) p) true (AA false (Fx h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) true (AA false (Fx h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) true (AA false (q8 h t q r o n i fun z y v d0 b0=>let w:=land g d;n7 a t g k w d (xor d w) q r fun s=>AD false (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Gl (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(m:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=let n:=T0 c b i d;let o:=T3 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=L5 e c b i false a f d;let q:=L7 h e c b i false a f d;AD false (fun s _=>Ei s (AA (q2 h e c g k i true l a j) true (p7 k p q j)) (fun r=>AA (q2 h e c g k i true l a j) true (Gh e k r n o p q j)) (fun r v=>Gi e k r v n o p q j) (Aq e k n o j) j) (add (xor e t) 1)) (AA (q2 h e c g k i true l a j) true (p7 k (L5 e c b i true a f d) (L7 h e c b i true a f d) j)) (beq g e)
def Gj (g f b x:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f1:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA false (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA false (AA false (q7 t q r n m j fun y s u z w=>n5 b t i o d e h q r fun l=>AD false (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (R0 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Go (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f1:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA false (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA false (AA false (q8 p u r s n m j fun z t v a0 x=>n7 b u i o d e h r s fun l=>AD false (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (R0 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Z7 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->Z->aa)(f0:ℕ->ℕ->ℕ->Z->aa)(t0:Z):aa:=let b0 (k0:aa) (m n:H) (x r w q:ℕ) (p o:W H) (e:Z) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (q7 v m n p o e fun g l b g0 f=>n5 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (q8 j0 v m n p o e fun g l b g0 f=>n7 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA false (let z:=sub c n.c;AA false (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD false (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) true (AA false (let y:=sub c m.c;AA false (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD false (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) true (let s:=lor x r;AA false (let u:=xor j i;AA false (AA false (d0 u fun d g l b g0 f=>AD false (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (R0 h i j u p o e)) (AA (beq (lor s u) h) true (beq (lor s i) h))) (beq (lor s j) h));p9 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA false (b0 false m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA false (b0 true m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Gk (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=AA (q2 g e c f i h false a a j) true (AA (Aq e i (Gj e c b h d) (Go g e c b h d) j) (Z7 g e c b i h a d j) (beq f e))
def Ap (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(u0:aa)(t u:H)(x0 v0:ℕ)(q0 p0:W H)(j0:Z)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (q7 m0 t u q0 p0 j0 fun c g b c0 d=>n5 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (q8 s0 m0 t u q0 p0 j0 fun c g b c0 d=>n7 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=Z.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD false (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA false (k0 a.tt i (lor a.s0 q) f) (S5 y f)) s) (add i 1)) (beq (land i e) e)) true (AA false (let w:=sub p u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=Z.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD false (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) true (AA false (let v:=sub p t.c;AA false (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=Z.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD false (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) true (AA false (z fun a c g b c0 d=>AD false (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def T1 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(g:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(o:Z):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (q2 j s a x n i true (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) true (p7 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA false (Ap j s a b p m w f g h false q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA false (Ap j s a b p m w f g h true q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def L4 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(b1:Z):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:H) (z q:ℕ) (t s:W H) (l:Z) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let r0:=xor h0 g0;AA (q7 x i j t s l fun f k c k0 g=>n5 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (q8 u0 x i j t s l fun f k c k0 g=>n7 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA false (let p:=sub (sub e i.c) j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=Z.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD false (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) true (AA false (let b0:=sub e j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=Z.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD false (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) true (AA false (let a0:=sub e i.c;AA false (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=Z.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD false (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) true (AA false (e0 fun b f k c k0 g=>AD false (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));p9 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA false (i0 false i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA false (i0 true i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure oK where
 fTight:ℕ->ℕ->ℕ->Z->aa
 fMono :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD0   :ℕ->ℕ->ℕ->Z->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->Z->aa
def e7 (e b g i f:ℕ):ℕ->oK:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>D9 false e b g d,fun _ _ _ _ d=>D9 false e b g d,fun _ _ _ d=>D9 true e b g d,fun _ _ _ _ d=>D9 true e b g d,fun _ _ _ _ d=>D9 true e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA false (Ez e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA false (L4 e i f c j m k l h.fTight h.fMono d) (beq a i)) true (AA false (H6 b d) (beq m 1)),fun k l a d=>Gk e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Gl e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (T1 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) true (AA false (H6 b d) (beq m 1))⟩)
def d4 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W H):aa:=AD (j5 j ws) (fun g _=>AD (u5 nb j l ws) (fun h _=>AD (q3 nb m j l ws) (fun i _=>let d:=e7 m j l o n (succ i);let c:=Bv ws;let b:=succ (succ (succ i));AA (AA false (Gq ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) true (j5 j ws)) h) g) k
def w7 (a:ℕ)(e d:aa)(b c:ℕ)(f:W H):W g1:=if e then (if beq (a8 false f) a then [⟨b,c,f⟩] else []) else if d then (if h7 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def m3 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W H)(g h:H)(f0 g0 t:ℕ)(d0 y:W H)(e:aa):W g1:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !i6 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then I0 x k a0 else H5 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:H:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (a8 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then w7 c false (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||r8 c f i o g.s0 g.a0) then w7 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||r8 c f i o h.s0 h.a0) then w7 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then w7 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def D8 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(sa:ℕ)(j:W H) :
  W H->W H->ℕ->W g1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=d8 d b
  let r:=b5 j k g
  m3 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  m3 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  D8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l6 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W g1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=d8 d a
  D8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l6 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def I1 (i e a:ℕ)(b m p q:ℕ)(r:W H)(d:H)(f:ℕ)(s k:W H):W g1:=let g:=xor i d.tt;if !A5 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !q1 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:H:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (a8 false k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def n4 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W g1
 | [],_,_=>[]
 | a::post,i,e =>
  I1 h j g f sz ls pz ws a e (i.reverse++post) post ++
  n4 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def r7 (d e b g:ℕ)(c:aa×g1):W (aa×g1):=let f:=Bv c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (a8 false c.2.ws) e then (l6 d e b false a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s)) else [] else (l6 d e b true a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(true,s))++(n4 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s))
lemma Px {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=true then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma eC (d:ℕ)(e g:aa)(i h:ℕ)(c:W H)(f:g1->aa):(w7 d e g i h c).any f=if e then (beq (a8 false c) d&&f ⟨i,h,c⟩) else if g then (h7 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold w7;cases e<;>cases g<;>cases beq (a8 false c) d<;>cases h7 d c<;>simp
lemma Eq (f a b:H)(d e c:W H):a8 false (f::a::b::b5 d e c)=lor (a6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[b5,i7,o5,v9,R7,d8,g2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a8 false d).testBit r<;>cases (a8 false e).testBit r<;>cases (a8 false c).testBit r<;>rfl
lemma Z2 (f a:H)(d e c:W H):a8 false (f::a::b5 d e c)=lor (lor (lor (lor (a6 d) (a6 e)) (a6 c)) f.s0) a.s0:=by
 simp only[b5,i7,o5,v9,R7,d8,g2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a8 false d).testBit r<;>cases (a8 false e).testBit r<;>cases (a8 false c).testBit r<;>rfl
lemma D4 {x:H}{c m r:W H}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[cb,ck] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma p3 {c a b z:ℕ}(h:i6 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (Af ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma M9 {c a b z:ℕ}(h:c < z):i6 c a b z=true:=(Af ..).mpr (inr (inr (inr h)))
lemma Qh {c a b z:ℕ}(h:b=c):i6 c a b z=true:=(Af ..).mpr (inr (inr (inl h)))
lemma aS (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(l:W H)(P:g1->aa):∀ j g,(D8 q v i d e sz ls pz ws a (d8 d a) l j g (lor (a8 d l) (a8 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(m3 q v i d e sz ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d l) (a8 d (o++g))) (b5 l (o++g) c) c t).any P=true:=by have z:∀ (p m:W H) (b:H),lor (lor (a8 d p) (a8 d m)) (d8 d b)=lor (a8 d p) (a8 d (b::m)):=fun p m b=>by{change (a8 d p|||a8 d m)|||d8 d b=a8 d p|||(d8 d b|||a8 d m);rw[bc,bd (a8 d m) (d8 d b)]};intro j;induction j with | nil=>intro _;simp only[D8,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[D8,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases D4 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma C9 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W H)(P:g1->aa):∀ l f,(l6 p r j d i sz ls pz ws l f (a8 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(m3 p r j d i sz ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d (m++f)) (a8 d g)) (b5 (m++f) g c) c o).any P=true:=by have q:∀ (x:H) (v:W H),lor (a8 d v) (d8 d x)=a8 d (x::v):=fun x v=>bd _ _;have h0:∀ f:W H,a8 d f=lor (a8 d f) (a8 d []):=fun f=>by{change a8 d f=a8 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[l6,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[l6,any_append,ad,q,ih (a::f)];rw[h0 f,aS];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases D4 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ck] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma Ay (x:H)(c:W H):lor (c6 c) x.s1=c6 (x::c):=bd _ _
lemma N4 (x:H)(c:W H):lor (a6 c) x.s0=a6 (x::c):=bd _ _
lemma x5 (p m:W H)(x:H):lor (lor (c6 p) (c6 m)) x.s1=lor (c6 p) (c6 (x::m)):=by change (c6 p|||c6 m)|||x.s1=c6 p|||(x.s1|||c6 m);rw[bc,bd (c6 m) x.s1]
lemma w9 (p m:W H)(x:H):lor (lor (a6 p) (a6 m)) x.s0=lor (a6 p) (a6 (x::m)):=by change (a6 p|||a6 m)|||x.s0=a6 p|||(x.s0|||a6 m);rw[bc,bd (a6 m) x.s0]
lemma Ax (p:W H):c6 p=lor (c6 p) (c6 []):=by change c6 p=c6 p|||0;simp
lemma Aw (p:W H):a6 p=lor (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma iS (a:H):a.s1=c6 [a]:=by change a.s1=a.s1|||0;simp
lemma iR (a:H):a.s0=a6 [a]:=by change a.s0=a.s0|||0;simp
lemma I2 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (cp d)] at h;cases h
lemma z9 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma j8 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma S9 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev d7 (d:ℕ)(a:aa)(b c:H):H:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma D0 (e c d i f m l j:ℕ)(g:W H)(h:g.length=m+3):(e7 e c d i f m).fTight l j (a6 g) (U g)=d4 e c d i f (m+2) false l j g/\(e7 e c d i f m).fTight l j (a6 g) (U g)=d4 e c d i f (m+2) true l j g:=by cases m with | zero =>{change D9 false e c d (U g)=q3 false e c d g/\D9 false e c d (U g)=q3 true e c d g;rw[S4];exact⟨rfl,dX e c d h⟩} | succ m =>{have r:j5 c g=false:=by{rw[H7];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);constructor<;>(unfold d4;dsimp only;rw[H8,w8,r,o,p])}
lemma D3 (g c e i f m r q:ℕ)(d:W H)(h:d.length<=m+2):(e7 g c e i f m).fMono r q d.length (a6 d) (U d)=d4 g c e i f (m+2) false r q d:=by cases m with | zero=>exact S4 false g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j8 (by omega);unfold d4;dsimp only;rw[H8,w8,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=true:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))) true (j5 c d);rw[j];dsimp only;rw[L6 c l];cases j5 c d<;>rfl};{have j:beq d.length 1=false:=j8 l;have t:j5 c d=false:=by{rw[H7];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma S3 (f c d i e m q p:ℕ)(g:W H)(h:g.length=m+2):(e7 f c d i e m).fD0 q p (a6 g) (U g)=d4 f c d i e (m+2) true q p g:=by cases m with | zero=>exact S4 true f c d g | succ m =>{have s:j5 c g=false:=by{rw[H7];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have o:beq g.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d4;dsimp only;rw[H8,w8,s,l,j,o]}
lemma Fo (g c d i f m r q:ℕ)(e:W H)(h:e.length=m+1):(e7 g c d i f m).fD1 r q (a6 e) (b9 e) (U e)=d4 g c d i f (m+2) true r q e:=by cases m with | zero=>exact S4 true g c d e | succ m =>{have t:j5 c e=false:=by{rw[H7];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have j:beq e.length (succ (succ (succ m)))=false:=j8 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d4;dsimp only;rw[H8,w8,t,o,l,j,p]}
lemma Pt (g c e i f m t s:ℕ)(d:W H)(h:d.length<=m):(e7 g c e i f m).fD2 t s d.length (a6 d) (U d)=d4 g c e i f (m+2) true t s d:=by cases m with | zero=>exact S4 true g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have l:beq d.length (succ (succ (succ m)))=false:=j8 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=false:=j8 (by omega);unfold d4;dsimp only;rw[H8,w8,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=true:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))) true (j5 c d);rw[p];dsimp only;rw[L6 c q];cases j5 c d<;>rfl};{have p:beq d.length 1=false:=j8 q;have y:j5 c d=false:=by{rw[H7];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma v5 (o:ℕ)(k2:W H)(y v:m6):let S1 p m:=lor (c6 p) (c6 m);let S0 p m:=lor (a6 p) (a6 m);let Hit a b e c d:=(i6 o a.tt b.tt (land a.tt b.tt)=true/\y a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (land a.tt b.tt)=true)\/(i6 o a.tt b.tt (lor a.tt b.tt)=true/\v a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (lor a.tt b.tt)=true);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(p9 o y v (U k2)=true->Ex)/\((k2.map H.tt).Nodup->Ex->p9 o y v (U k2)=true):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(y5 y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[y5,U,d2] | cons b d ih =>{intro c o0;unfold y5 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) o0];have hp:∀ t,i6 o a.tt b.tt t=true:=fun t=>(Af ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(Q1 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q1,U,d2] | cons b d ih =>{intro c g l e1;unfold Q1 at ih ⊢;dsimp only[U];rw[f2,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e1];apply or_congr_left;simp only[k5,fW,Hit,S1,S0];by_cases e4:beq b.tt o=true;{simp only[e4,f8,ad,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[h6,M9 (I2 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1));exact h2}};{simp only[f8,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(Q0 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q0,U,d2] | cons b d ih =>{intro c g l e3;unfold Q0 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i6 o a.tt b.tt (lor a.tt b.tt)=true:=M9 (lt_of_lt_of_le e3 (Z6 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k5];by_cases e4:beq b.tt o=true;{simp only[e4,f8,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[h6];cases l1:ble (land a.tt b.tt) o;{simp only[h6,M9 (I2 l1),true_and]};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (Es a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(F2 o v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->F2 o v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold F2;simp only[U];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (g4 d))) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[k5] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,h6] at h1;exact inr ⟨M9 (I2 q),h1⟩};{simp only[q,f8,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (L2 a.tt c2.tt) e1))};{exact p3 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (g4 d))) o=false:=z9 (lt_of_lt_of_le m0 (cP b2));simp only[c3,f2,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[k5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (p3 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{simp only[z9 (p3 i g l (b1 b (by simp))),h6];exact h2}};{right;dsimp only[S1,S0];rw[x5,w9];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(E3 v a e (U f) c (S1 e c) (S0 e c)=true<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (c6 d) (S0 e (m1++c)) (a6 d) e (m1++c) (U d) (lor a.tt b.tt)=true):=by{intro a e f;induction f with | nil=>intro c _;simp only[E3,U,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold E3 at ih ⊢;dsimp only[U];rw[f2,ad];dsimp only[S1,S0];rw[x5,w9,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(F1 o y v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->F1 o y v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:H,i6 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>M9 (lt_of_lt_of_le e3 (Z6 a.tt x.tt));unfold F1;simp only[U];constructor;{intro h;cases c3:ble (lor b.tt (g4 d)) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[k5] at h1;cases p2:ble b.tt o;{simp only[p2,h6] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,h6] at h1;exact inl ⟨M9 (I2 l1),h1⟩};{simp only[l1,f8,ac] at h1}};{simp only[p2,f8,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[x5,w9] at h3;exact inr (ih1 h3)}};{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (g4 d)) o;{simp only[f2,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[k5];have s1:=p3 i g l (b1 b (by simp));simp only[z9 (lt_of_lt_of_le s1 (Es a.tt b.tt)),z9 s1,h6];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[x5,w9];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Pf b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (c6 j) (S0 e (m1++c)) (a6 j) e (m1++c) (U j) (lor a.tt c2.tt)=true:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Es a.tt c2.tt) hble_b'))};{exact h2}};simp only[f2,ad];rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[x5,w9];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(F3 y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[F3,U,d1] | cons a a1 ih=>intro r o0;unfold F3 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) o0,Ax r,Aw r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(O1 o y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[O1,U,d1] | cons a a1 ih =>{intro r g;unfold O1 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) g,Ax r,Aw r,k5];apply or_congr_left;by_cases h4:beq a.tt o=true;{simp only[h4,f8];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,h6];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (I2 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(F4 o y v (U f) r (c6 r) (a6 r)=true->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->F4 o y v (U f) r (c6 r) (a6 r)=true):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold F4;simp only[U];constructor;{intro h;cases c3:ble (lor a2.tt (g4 a0)) o;{simp only[c3,f2,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[Ax r,Aw r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (I2 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Ay,N4] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (g4 a0)) o=false:=by{apply z9;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (L2 r1.tt c2.tt) (Pf k0))};{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (cQ k0 k3)}};simp only[c3,f2,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with f4 | s0;{left;rw[Ax r,Aw r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (I2 q)).2 (fun z hz=>b1 z (by simp[hz])) f4};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) f4}};{right;rw[Ay,N4];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold p9;rw[k5];by_cases h0:beq o 0=true;{simp only[h0,f8];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,h6];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[U];rw[k5];by_cases h4:beq a.tt o=true;{simp only[h4,f8];rw[f2,ad,<- r0,b0,iS,iR];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,h6];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma o3 (j:ℕ)(p o:f1)(z:W H):p7 j p o (U z)=p9 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (U z):=by let v:m6:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:m6:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,j2 p o a c (U d) m e=y5 v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[j2,y5,U] at f ⊢;rw[f]};have hL:∀ a c d m e i,Mx j p o a c (U d) m e=Q1 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Mx,Q1,U] at f ⊢;rw[f]};have hG:∀ a c d m e i,Mw j p o a c (U d) m e=Q0 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Mw,Q0,U] at f ⊢;rw[f]};have a3:∀ a c d m e i,l8 j o a c (U d) m e=F2 j r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[l8,F2,U] at f ⊢;rw[f]};have y:∀ a c d m e i,E2 o a c (U d) m e=E3 r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[E2,E3,U] at f ⊢;rw[f]};have a4:∀ a c d m e i,k6 j p o a c (U d) m e=F1 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[k6,F1,U] at f ⊢;rw[f,y]};have a2:∀ d c e i,A8 p o (U d) c e=F3 v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A8,F3,U] at f ⊢;rw[f,hF]};have a1:∀ d c e i,U0 j p o (U d) c e=O1 j v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[U0,O1,U] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,A9 j p o (U d) c e=F4 j v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A9,F4,U] at f ⊢;rw[f,a4,a3]};unfold p7 p9;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma D1 (e c d:aa):AA (motive:=fun _=>aa) e (AA e true d) c=AA (motive:=fun _=>aa) e true (AA false d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Ou (d b c:aa):AA (motive:=fun _=>aa) (AA d true c) d b=AA (motive:=fun _=>aa) d true (AA c false b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev g9 (d:ℕ)(c:aa)(e:f1):f1:=fun a b p1 s1 pre mid post tt=>AA false (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev u6 (e d:ℕ)(c:aa)(g f:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (g9 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev q4 (d e f:ℕ)(c:aa)(g h:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (g9 d c g a b p1 s1 pre mid post tt) (AA (g9 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (g9 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma T5 (v:ℕ)(a:H)(r j o i:f1)(f d m:W H)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(j2 r j a f (U d) m h=j2 o i a f (U d) m h)/\(l8 v j a f (U d) m h=l8 v i a f (U d) m h)/\(k6 v r j a f (U d) m h=k6 v o i a f (U d) m h):=by have cF:∀ d m h,j2 r j a f (U d) m h=j2 o i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[j2,U] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,l8 v j a f (U d) m h=l8 v i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[l8,U] at l ⊢;rw[l,z]};have y:∀ d m h,E2 j a f (U d) m h=E2 i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[E2,U] at l ⊢;rw[l,z]};have a1:∀ d m h,k6 v r j a f (U d) m h=k6 v o i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[k6,U] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma M0 (c j:ℕ)(l h:f1)(a:H)(e d m:W H)(f:ℕ):(C2 c l h a a.tt a.lo a.hi e (U d) m f=j2 (g9 c false l) (g9 c true h) a e (U d) m f)/\(O0 c j h a a.tt a.lo a.hi e (U d) m f=l8 j (g9 c true h) a e (U d) m f)/\(N9 c j l h a a.tt a.lo a.hi e (U d) m f=k6 j (g9 c false l) (g9 c true h) a e (U d) m f):=by have r:∀ d m f,C2 c l h a a.tt a.lo a.hi e (U d) m f=j2 (g9 c false l) (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[C2,j2,U,g9] at i ⊢;rw[i,D1]};have p:∀ d m f,O0 c j h a a.tt a.lo a.hi e (U d) m f=l8 j (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[O0,l8,U,g9] at i ⊢;rw[i,D1,Ou]};have o:∀ d m f,Aj c h a a.tt a.lo a.hi e (U d) m f=E2 (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[Aj,E2,U,g9] at i ⊢;rw[i,D1]};have q:∀ d m f,N9 c j l h a a.tt a.lo a.hi e (U d) m f=k6 j (g9 c false l) (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N9,k6,U,g9] at i ⊢;rw[i,o,D1,D1]};exact⟨r d m f,p d m f,q d m f⟩
lemma Ae (c f:ℕ)(i h:f1)(m:W H):Aq c f i h (U m)=p7 f (g9 c false i) (g9 c true h) (U m):=by have r:∀ d e j,Iu c i h (U d) e j=A8 (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iu,A8,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).1]};have p:∀ d e j,Iv c f i h (U d) e j=U0 f (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iv,U0,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Iw c f i h (U d) e j=A9 f (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iw,A9,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).2.1,(M0 c f i h a _ g [] _).2.2]};unfold Aq p7;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(M0 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Ff (h j v:ℕ)(hA r z p:f1)(a:H)(f d m:W H)(i:ℕ):let o:f1:=fun x b y s e c q t=>AA (g9 h false hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:f1:=fun x b y s e c q t=>AA (g9 h true r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(r9 h v hA r z p a a.tt a.lo a.hi f (U d) m i=j2 o l a f (U d) m i)/\(I6 h j v r p a a.tt a.lo a.hi f (U d) m i=l8 j l a f (U d) m i)/\(A4 h j v hA r z p a a.tt a.lo a.hi f (U d) m i=k6 j o l a f (U d) m i):=by intro o l;have hF:∀ d m i,r9 h v hA r z p a a.tt a.lo a.hi f (U d) m i=j2 o l a f (U d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[r9,j2,U,o,l,g9] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[f2,Bool.or_assoc]};have a0:∀ d m i,A4 h j v hA r z p a a.tt a.lo a.hi f (U d) m i=k6 j o l a f (U d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[A4,k6,U,o,l,g9] at ih ⊢;rw[ih];cases ble (lor b.tt (g4 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[f2,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Pw (e h j o:ℕ)(r l y t:f1)(ws:W H):Gi e h j o r l y t (U ws)=p7 h (q4 e j o false r y) (q4 e j o true l t) (U ws):=by set s:=q4 e j o false r y;set m:=q4 e j o true l t;have v:∀ a c d f,(beq a.tt j=false->beq a.tt o=false->C2 e r l a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\O0 e h l a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\N9 e h r l a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f)/\(beq a.tt j=false->beq a.tt o=true->r9 e j r l y t a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\I6 e h j l t a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h j r l y t a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f)/\(beq a.tt j=true->r9 e o r l y t a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\I6 e h o l t a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h o r l y t a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f):=fun a c d f=>⟨fun i p=>let z:=M0 e h r l a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Ff e h j r l y t a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Ff e h o r l y t a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Gu e j o r l y t (U d) c f=A8 s m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Gu,A8,U] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Gv e h j o r l y t (U d) c f=A9 h s m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Gv,A9,U] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Gi p7;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Pv (e h i:ℕ)(t r o l:f1)(y:W H):Gh e h i t r o l (U y)=p7 h (u6 e i false t o) (u6 e i true r l) (U y):=by set p:=u6 e i false t o;set m:=u6 e i true r l;have s:∀ a c d f,(beq a.tt i=false->r9 e i t r o l a a.tt a.lo a.hi c (U d) [] f=j2 p m a c (U d) [] f/\I6 e h i r l a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h i t r o l a a.tt a.lo a.hi c (U d) [] f=k6 h p m a c (U d) [] f)/\(beq a.tt i=true->j2 o l a c (U d) [] f=j2 p m a c (U d) [] f/\l8 h l a c (U d) [] f=l8 h m a c (U d) [] f/\k6 h o l a c (U d) [] f=k6 h p m a c (U d) [] f):=fun a c d f=>⟨fun j=>let z:=Ff e h i t r o l a c d [] f;let hc:=T5 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u6];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u6];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>T5 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u6];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u6];rw[j])⟩;have a1:∀ d c f,Gs e i t r o l (U d) c f=A8 p m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Gs,A8,U] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Gt e h i t r o l (U d) c f=A9 h p m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Gt,A9,U] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Gh p7;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Ol (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->Z->aa)(ws:W H):Ez v h l f y pz e (U ws)=p9 y (fun a b _ _ r i c s j z=>AA false (S6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA false (S7 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (U ws):=by let dA:=S6 h l f pz e;let dO:=S7 v h l f pz e;let fA:m6:=fun a b _ _ r i c s j z=>AA false (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:m6:=fun a b _ _ r i c s j z=>AA false (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,Br h dA dO a a.tt a.lo a.hi c (U d) m o=y5 fA fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Br,y5,U] at p ⊢;rw[p]};have a3:∀ a c d m t o,Hb h y dO a a.tt a.lo a.hi c (U d) m o=F2 y fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Hb,F2,U] at p ⊢;rw[p,D1,Ou]};have a0:∀ a c d m t o,Gg h dO a a.tt a.lo a.hi c (U d) m o=E3 fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Gg,E3,U] at p ⊢;rw[p,D1]};have a4:∀ a c d m t o,Ha h y dA dO a a.tt a.lo a.hi c (U d) m o=F1 y fA fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Ha,F1,U] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Hc h dA dO (U d) c o=F3 fA fO (U d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Hc,F3,U] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Hd h y dA dO (U d) c o=F4 y fA fO (U d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Hd,F4,U] at p ⊢;rw[p,a4,a3]};unfold Ez p9;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Pd (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->Z->aa):∀ l i,M2 o p m j y v e g f (U l) i (a6 i)=true<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=true/\Aa o p m y v e g f a (d++i) (a6 (d++i)) (a6 c) (U c)=true:=by intro l;induction l with | nil=>intro i;simp only[M2,U,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold M2 at z ⊢;dsimp only[U];rw[D1,f2,ad,N4,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Fi h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases D4 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (dR r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Pi (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->Z->aa){ws e c:W H}{a:H}(h:ws=e.reverse++a::c):Aa d m f ls t g j i a e (a6 e) (a6 c) (U c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (a6 e) (a6 c)) a.a0;let r:=e.reverse++c;let v:H:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;A5 ls a.tt q&&beq (land p f) f&&q1 d q ws&&((beq o m&&j q p (a6 (v::r)) (U (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (a6 (v::a::r)) (U (v::a::r))))):=by
 have hc:(ws.map H.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map H.tt).contains (xor d a.tt)||(c.map H.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>rfl
 unfold Aa q1;dsimp only;rw[Fz,Eo,Ak,hc];simp only[b5,BK,ci,List.map_nil,List.contains_nil,CB];cases A5 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>simp only[BF,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (c6 (e.reverse++c))=c6 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (a6 (e.reverse++c))=a6 (a::(e.reverse++c)):=rfl
   have s:lor (b9 (e.reverse++c)) (land a.s1 (c6 (e.reverse++c)))=b9 (a::(e.reverse++c)):=by
    rw[<- v6];change b9 _|||(a.s1&&&d9 _)=(a.s1&&&d9 _)|||b9 _;exact bd _ _
   have hq:lor a.tt (g4 (e.reverse++c))=g4 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA false c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[f2,a3];have a4:∀ (w:H) (l:W H),lor w.s0 (a6 l)=a6 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (a6 e) (a6 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (a6 e) (a6 c)) a.a0) a.s0) m<;>simp only[ai,BF,ak,CB,CC,bh,Bool.or_comm]<;>rfl
lemma w3 {d e c:W H}:lor (lor (c6 d) (c6 e)) (c6 c)=c6 (b5 d e c):=by simp only[b5,M6,v9,R7,g2,bc]
lemma t7 {d e c:W H}:lor (lor (a6 d) (a6 e)) (a6 c)=a6 (b5 d e c):=by simp only[b5,i7,v9,R7,g2,bc]
def i3 (b:ℕ)(a:aa)(c d:H):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def i2 (c b:ℕ)(a:aa)(e f:H)(d:W H):aa:=if a then I0 c (d7 b a e f).tt d else H5 (d7 b a e f).tt d
lemma E0 (c t:aa):AA false t c=(c&&t):=by cases c<;>rfl
lemma Td (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma y7 (w:H)(r:W H):Z.cons w (c6 r) (a6 r) (b9 r) (lor w.tt (g4 r)) (U r)=U (w::r):=rfl
lemma Pk (w x:H)(r:W H):lor (lor (b9 r) (land x.s1 (c6 r))) (land w.s1 (lor x.s1 (c6 r)))=b9 (w::x::r):=by change lor (lor (b9 r) (land x.s1 (c6 r))) (land w.s1 (c6 (x::r)))=_;rw[r3,r3]
lemma dM (w a b:H)(r:W H):lor (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (lor b.s1 (c6 r)))) (land w.s1 (lor a.s1 (lor b.s1 (c6 r))))=b9 (w::a::b::r):=by change lor (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (c6 (b::r)))) (land w.s1 (c6 (a::b::r)))=_;rw[r3,r3,r3]
lemma I3 {f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c)):(b5 d e c).length+2=f.length:=by rw[h];unfold b5;simp only[length_append,List.length_reverse,aF];omega
lemma D5 (c x:H)(r:W H):Z.cons c (lor x.s1 (c6 r)) (lor x.s0 (a6 r)) (lor (b9 r) (land x.s1 (c6 r))) (lor c.tt (lor x.tt (g4 r))) (Z.cons x (c6 r) (a6 r) (b9 r) (lor x.tt (g4 r)) (U r))=U (c::x::r):=by simp only[U,r3];rfl
lemma Fd (c a b:H)(r:W H):Z.cons c (lor a.s1 (lor b.s1 (c6 r))) (lor a.s0 (lor b.s0 (a6 r))) (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (lor b.s1 (c6 r)))) (lor c.tt (lor a.tt (lor b.tt (g4 r)))) (Z.cons a (lor b.s1 (c6 r)) (lor b.s0 (a6 r)) (lor (b9 r) (land b.s1 (c6 r))) (lor a.tt (lor b.tt (g4 r))) (Z.cons b (c6 r) (a6 r) (b9 r) (lor b.tt (g4 r)) (U r)))=U (c::a::b::r):=by have e:lor (b9 r) (land b.s1 (c6 r))=b9 (b::r):=r3 b r;have d:lor (b9 (b::r)) (land a.s1 (lor b.s1 (c6 r)))=b9 (a::b::r):=r3 a (b::r);simp only[e,d];rfl
lemma Og {c:ℕ}{w x:H}{r:W H}(h:beq (lor (lor (a6 r) w.s0) x.s0) c=true):a6 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||a6 _)=(a6 _|||_)|||x.s0;rw[bd x.s0 (a6 _),<- bc,bd _ (a6 _)]
lemma Oz {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+3):AA ((e7 f c d g e m).fMono l j i (a6 r) (U r)) ((e7 f c d g e m).fTight l j (a6 r) (U r)) (beq i (succ (succ (succ m))))=d4 f c d g e (m+2) false l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact D3 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (D0 f c d g e m l j r (by omega)).1}
lemma Fv {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+1):AA ((e7 f c d g e m).fD2 l j i (a6 r) (U r)) ((e7 f c d g e m).fD1 l j (a6 r) (b9 r) (U r)) (beq (succ (succ i)) (succ (succ (succ m))))=d4 f c d g e (m+2) true l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Pt f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Fo f c d g e m l j r (by omega)}
lemma Gw (j e:ℕ)(d:aa){ws f g c:W H}{a b:H}(s:ws=f.reverse++a::(g.reverse++b::c))(k:H->ℕ->ℕ->ℕ->ℕ->Z->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (q7 t a b f g (U c) fun v y p q o=>n5 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (q8 j t a b f g (U c) fun v y p q o=>n7 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(i2 j e d a b ws&&k (d7 e d a b) (c6 (b5 f g c)) (a6 (b5 f g c)) (b9 (b5 f g c)) (g4 (b5 f g c)) (U (b5 f g c))):=by cases d;{simp only[i2,d7,n5,h6];rw[R1 _ s]};{simp only[i2,d7,n7,f8];rw[R2 _ _ s]}
lemma Oj (l:ℕ)(i:W H)(y v:m6)(P:aa->H->H->W H->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (c6 d) (c6 e)) (c6 c) (lor (a6 d) (a6 e)) (a6 c) d e (U c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (b5 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,i6 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=true/\P f a b (b5 d e c)=true;(p9 l y v (U i)=true->Ex)/\((i.map H.tt).Nodup->Ex->p9 l y v (U i)=true):=by intro Ex;have ⟨h1,h2⟩:=v5 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨false,j,(h false d a e b c g).symm.trans p⟩};{exact⟨true,j,(h true d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h false d a e b c g).trans m⟩};{exact inr ⟨j,(h true d a e b c g).trans m⟩}}
def S8 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d7 a b i j;let g:=i3 k b i j;beq (lor (a6 m) h.s0) f&&beq (land g a) a&&i2 c a b i j l&&d4 c d e f a (n+2) false h.tt g (h::m)
def M7 (f b d e a m p o:ℕ)(h:aa)(i j:H)(q n:W H):aa:=let g:=d7 a h i j;let c:=i3 o h i j;let l:=lor (a6 n) g.s0;let k:=i2 f a h i j q;beq (land c a) a&&((beq l e&&k&&d4 f b d e a (m+2) false g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def H4 (e f g b a o m:ℕ)(c:aa)(j k:H)(n l:W H):aa:=let d:=d7 a c j k;let h:=i3 m c j k;let i:=c6 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&h7 b (d::l)&&i2 e a c j k n&&d4 e f g b a (o+2) true d.tt h (d::l)
def w5 (f d g b a o p:ℕ)(h:aa)(i j:H)(q m:W H):aa:=let c:=d7 a h i j;let e:=i3 p h i j;let l:=c6 m;let n:=lor (a6 m) c.s0;let k:=i2 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&h7 b (c::m)&&k&&d4 f d g b a (o+2) true c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&d4 f d g b a (o+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&d4 f d g b a (o+2) true c.tt (sub e j.c) (c::j::m)))
def m9 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d7 a b i j;let g:=i3 k b i j;beq (lor (c6 m) h.s1) f&&beq (land g a) a&&i2 c a b i j l&&d4 c d e f a (n+2) true h.tt g (h::m)
def l5 (g d f b a p q:ℕ)(k h:aa)(i j:H)(r m:W H):aa:=let c:=d7 a h i j;let e:=i3 q h i j;let o:=c6 m;let n:=lor o c.s1;let l:=i2 g a h i j r;beq (land e a) a&&((beq n b&&l&&d4 g d f b a (p+2) true c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&r8 b o c.s0 c.a0 i.s0 i.a0&&h7 b (c::i::m)&&l&&d4 g d f b a (p+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&r8 b o c.s0 c.a0 j.s0 j.a0&&h7 b (c::j::m)&&l&&d4 g d f b a (p+2) true c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&d4 g d f b a (p+2) true c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def Am (f b e c a n p o:ℕ)(h:aa)(i j:H)(q l:W H):aa:=let g:=d7 a h i j;let d:=i3 o h i j;let m:=lor (c6 l) g.s1;let k:=i2 f a h i j q;beq (land d a) a&&((beq m c&&k&&d4 f b e c a (n+2) true g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&d4 f b e c a (n+2) true g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&d4 f b e c a (n+2) true g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then h7 c (g::i::j::l)&&d4 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l) else d4 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Fg {l f i g c m r:ℕ}(d:aa){s h j e:W H}{a b:H}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA false ((if d then S7 l g c (shiftRight c 5) r (e7 l f i g c m).fTight else S6 g c (shiftRight c 5) r (e7 l f i g c m).fTight) a b h j (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (a6 h) (a6 j)) (a6 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=S8 l f i g c m r d a b s (b5 h j e):=by have hr:=I3 o;have p:=(D0 l f i g c m (d7 c d a b).tt (i3 r d a b) (d7 c d a b::b5 h j e) (by simp;omega)).1;cases d;{simp only[S8,i2,i3,d7,S6,h6] at p ⊢;rw[t7];cases t:beq (lor (a6 (b5 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[R1 _ o];dsimp only[n5,Nat.add];have q:a6 (d7 c false a b::b5 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,h6] at q;rw[q] at p;rw[y7,p];simp};{simp only[S8,i2,i3,d7,S7,f8] at p ⊢;rw[t7];cases t:beq (lor (a6 (b5 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[R2 _ _ o];dsimp only[n7,Nat.add];have q:a6 (d7 c true a b::b5 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,f8] at q;rw[q] at p;rw[y7,p];simp}
lemma R5 {j f i l c m p:ℕ}(d:aa){t g h e:W H}{a b:H}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA false ((if d then T3 j c (shiftRight c 5) p (e7 j f i l c m).fD1 else T0 c (shiftRight c 5) p (e7 j f i l c m).fD1) a b (lor (c6 g) (c6 h)) (c6 e) g h (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c6 g) (c6 h)) (c6 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=m9 j f i l c m p d a b t (b5 g h e):=by have hr:=I3 o;have r:=r3 (d7 c d a b) (b5 g h e);have s:lor (d7 c d a b).s0 (a6 (b5 g h e))=a6 (d7 c d a b::b5 g h e):=rfl;have q:=Fo j f i l c m (d7 c d a b).tt (i3 p d a b) (d7 c d a b::b5 g h e) (by simp;omega);cases d;{simp only[m9,i2,i3,d7,T0,h6] at r s q ⊢;rw[w3];cases beq (lor (c6 (b5 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[R1 _ o];dsimp only[n5,Nat.add];rw[r,s,y7,q];simp};{simp only[m9,i2,i3,d7,T3,f8] at r s q ⊢;rw[w3];cases beq (lor (c6 (b5 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[R2 _ _ o];dsimp only[n7,Nat.add];rw[r,s,y7,q];simp}
lemma D2 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W H}{a b:H}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=true->a6 ws=f):(if i then L7 g f c (shiftRight c 5) pz h (e7 g d e f c m).fTight (e7 g d e f c m).fD0 (e7 g d e f c m).fD1 else L5 f c (shiftRight c 5) pz h (e7 g d e f c m).fTight (e7 g d e f c m).fD0 (e7 g d e f c m).fD1) a b (lor (c6 o) (c6 p)) (c6 j) o p (U j) (if i then lor a.tt b.tt else land a.tt b.tt)=l5 g d e f c m pz h i a b ws (b5 o p j):=by have hrl:=I3 a3;set w:=d7 c i a b;set r:=b5 o p j;set l:=i3 pz i a b;have a1:=Nt f w a o p j;have a0:=Nt f w b o p j;have a4:=r3 w r;have b1:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have z:=Fo g d e f c m w.tt l (w::r) (by simp;omega);have y:=S3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=S3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=y7 w r;have s:=D5 w a r;have q:=D5 w b r;have t:=Fd w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(i2 g c i a b ws&&(e7 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (U (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&i2 g c i a b ws&&d4 g d e f c (m+2) true w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:a6 (w::a::b::r)=f:=by{rw[i7,Eq,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(D0 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,l5,i2,i3,d7,L5,Ft,Pp,h6] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w3];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,E0,R1 _ a3,n5,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Td _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,l5,i2,i3,d7,L7,Fx,Pu,f8] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w3];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,E0,R2 _ _ a3,n7,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Td _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Fa {l f i j c m s:ℕ}(d:aa){v g h e:W H}{a b:H}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA false ((if d then Go l j c (shiftRight c 5) s (e7 l f i j c m).fD0 else Gj j c (shiftRight c 5) s (e7 l f i j c m).fD0) a b (lor (c6 g) (c6 h)) (c6 e) g h (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c6 g) (c6 h)) (c6 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=H4 l f i j c m s d a b v (b5 g h e):=by have hr:=I3 r;have q:=Ns j (d7 c d a b) g h e;have t:lor (d7 c d a b).s0 (a6 (b5 g h e))=a6 (d7 c d a b::b5 g h e):=rfl;have p:=y7 (d7 c d a b) (b5 g h e);have o:=S3 l f i j c m (d7 c d a b).tt (i3 s d a b) (d7 c d a b::b5 g h e) (by simp;omega);cases d;{simp only[H4,i2,i3,d7,Gj,h6] at q t p o ⊢;rw[w3,q,R1 _ r];simp only[n5,t,p,o,f2,E0];ac_rfl};{simp only[H4,i2,i3,d7,Go,f8] at q t p o ⊢;rw[w3,q,R2 _ _ r];simp only[n7,t,p,o,f2,E0];ac_rfl}
lemma Ot {e d f g c m ls pz:ℕ}{t:W H}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,i6 ls a.tt b.tt (d7 c h a b).tt=true/\w5 e d f g c m pz h a b t (b5 q s i)=true;(Z7 e g c (shiftRight c 5) ls pz (e7 e d f g c m).fTight (e7 e d f g c m).fD0 (U t)=true->Ex)/\((t.map H.tt).Nodup->Ex->Z7 e g c (shiftRight c 5) ls pz (e7 e d f g c m).fTight (e7 e d f g c m).fD0 (U t)=true):=by unfold Z7;apply Oj ls t _ _ (fun h a b r=>w5 e d f g c m pz h a b t r);intro h q a s b i a2;have:=I3 a2;set w:=d7 c h a b;set r:=b5 q s i;set p:=i3 pz h a b;set fr:=i2 e c h a b t;have a3:∀ (x:H) (px:ℕ),AA false (AA false (fr&&(e7 e d f g c m).fTight w.tt px g (U (w::x::r))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d4 e d f g c (m+2) true w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(D0 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Og hb] at hf;rw[hf];simp};have a1:=Ns g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=S3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=y7 w r;have l:=D5 w a r;have j:=D5 w b r;have h0:lor w.s0 (a6 r)=a6 (w::r):=rfl;have y:=Gw e c h a2;cases h;{simp only[w5,w,r,p,fr,i2,i3,d7,h6] at a1 a0 z o v l j h0 y ⊢;rw[w3,t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[E0];ac_rfl};{simp only[w5,w,r,p,fr,i2,i3,d7,f8] at a1 a0 z o v l j h0 y ⊢;rw[w3,t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[E0];ac_rfl}
lemma Ob {f d e g c m ls pz:ℕ}{j:W H}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,i6 ls a.tt b.tt (d7 c h a b).tt=true/\M7 f d e g c m j.length pz h a b j (b5 v y l)=true;(L4 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e7 f d e g c m).fTight (e7 f d e g c m).fMono (U j)=true->Ex)/\((j.map H.tt).Nodup->Ex->L4 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e7 f d e g c m).fTight (e7 f d e g c m).fMono (U j)=true):=by unfold L4;apply Oj ls j _ _ (fun h a b r=>M7 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=I3 a3;set w:=d7 c h a b;set r:=b5 v y l;set i:=i3 pz h a b;set fr:=i2 f c h a b j;have hD:AA false (fr&&(e7 f d e g c m).fMono w.tt i (sub j.length 1) g (U (w::r))) (beq (lor (a6 r) w.s0) g)=(beq (lor (a6 r) w.s0) g&&fr&&d4 f d e g c (m+2) false w.tt i (w::r)):=by{cases hb:beq (lor (a6 r) w.s0) g;simp;have hm:a6 (w::r)=g:=(bd _ _).trans (beq_eq.mp hb);have hf:=D3 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:H) (px:ℕ),AA false (AA false (fr&&AA ((e7 f d e g c m).fMono w.tt px j.length g (U (w::x::r))) ((e7 f d e g c m).fTight w.tt px g (U (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d4 f d e g c (m+2) false w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Og hb,Oz (by simp;omega) b0];simp};have s:AA false (AA false (fr&&AA ((e7 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (a6 (w::a::b::r)) (U (w::a::b::r))) ((e7 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (a6 (w::a::b::r)) (U (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&d4 f d e g c (m+2) false w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Oz (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=y7 w r;have p:=D5 w a r;have o:=D5 w b r;have q:=Fd w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a0:=Gw f c h a3;cases h;{simp only[M7,w,r,i,fr,i2,i3,d7,h6] at hD a2 a1 s z p o q t a0 ⊢;rw[t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[M7,w,r,i,fr,i2,i3,d7,f8] at hD a2 a1 s z p o q t a0 ⊢;rw[t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Fu {f d e i c m o pz:ℕ}(g:aa){ws p q l:W H}{a b:H}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=i3 pz g a b;let r5:=e7 f d e i c m;AA false (Ap f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (c6 p) (c6 q)) (c6 l) p q (U l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=Am f d e i c m o pz g a b ws (b5 p q l):=by have hrl:=I3 a2;set w:=d7 c g a b;set r:=b5 p q l;set j:=i3 pz g a b;set fr:=i2 f c g a b ws;have hD:=Pt f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Fv f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Fv f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((e7 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (a6 (w::a::b::r)) (U (w::a::b::r))) ((e7 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (b9 (w::a::b::r)) (U (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA false ((e7 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (U (w::a::b::r))) (S5 i (U (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then h7 i (w::a::b::r)&&d4 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r) else d4 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[h6];exact Fv (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[cY,E0,S3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[Am,Ap];rw[w3];cases beq (land j c) c;simp;simp only[ai,f2,Gw f c g a2];have a1:=y7 w r;have t:=D5 w a r;have s:=D5 w b r;have v:=Fd w a b r;have b2:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a4:=Pk w a r;have a3:=Pk w b r;have y:=dM w a b r;dsimp only[w,r,j,fr,d7] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[E0];ac_rfl
lemma eG (d:aa){e f c:W H}:lor (lor (a8 d e) (a8 d f)) (a8 d c)=a8 d (b5 e f c):=by cases d;rw[<- i7,<- i7,<- i7,<- i7];exact t7;rw[<- M6,<- M6,<- M6,<- M6];exact w3
lemma G8 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W H)(a b:H)(q:aa)(P:g1->aa):(m3 t m j d f p ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d v) (a8 d y)) (b5 v y s) s q).any P=true<->let w:=d7 j q a b;let o:=i3 pz q a b;let r:=b5 v y s;let z:=a8 d r;let bD:=lor z (d8 d w);i6 ls a.tt b.tt w.tt=true/\beq (land o j) j=true/\i2 t j q a b ws=true/\((ble (sub p 1) f=true/\beq bD m=true/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=true/\(if d&&beq p f then h7 m (w::r)=true/\P ⟨w.tt,o,w::r⟩=true else P ⟨w.tt,o,w::r⟩=true))\/(ble p f=true/\beq (land (sub o a.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d a)) m)=true/\(!(d&&beq (succ p) f)||r8 m z w.s0 w.a0 a.s0 a.a0)=true/\(if d&&beq p f then beq (a8 false (w::a::r)) m=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else if d&&beq (succ p) f then h7 m (w::a::r)=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else P ⟨w.tt,sub o a.c,w::a::r⟩=true))\/(ble p f=true/\beq (land (sub o b.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d b)) m)=true/\(!(d&&beq (succ p) f)||r8 m z w.s0 w.a0 b.s0 b.a0)=true/\(if d&&beq p f then beq (a8 false (w::b::r)) m=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else if d&&beq (succ p) f then h7 m (w::b::r)=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else P ⟨w.tt,sub o b.c,w::b::r⟩=true))\/(ble (succ p) f=true/\beq (land (sub (sub o a.c) b.c) j) j=true/\(if d&&beq (succ p) f then beq (a8 false (w::a::b::r)) m=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else if d&&beq (succ (succ p)) f then h7 m (w::a::b::r)=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true))):=by dsimp only;unfold m3;have h1:∀ (c:aa) (l:W g1),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W H),(if c then w7 m e g i h l else []).any P=true<->c=true/\(if e then beq (a8 false l) m=true/\P ⟨i,h,l⟩=true else if g then h7 m l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[eC]};cases q<;>(simp only[d7,i3,i2,ac,↓reduceIte,h1,any_append,ad,h2,eG];cases d<;>simp only[d8,ac,↓reduceIte,BF,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Nz {h d f o c m q p:ℕ}{i j l e:W H}{a b:H}(g:aa)(r:i.length=m+4):(i6 q a.tt b.tt (d7 c g a b).tt=true/\S8 h d f o c m p g a b i (b5 j l e)=true)<->(m3 h o c false (succ (succ (succ m))) i.length q p i a b (d8 false a) (d8 false b) (lor (a8 false j) (a8 false l)) (b5 j l e) e g).any (fun s=>d4 h d f o c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[S8,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),z9 (by omega:succ (succ (succ m)) < i.length),z9 (by omega:succ (succ (succ m)) < succ i.length),d8,i7,ac,↓reduceIte,BF,ah,aj,true_and,false_and,or_false,af];tauto
lemma Oi {h d f l c m r q:ℕ}{o i j e:W H}{a b:H}(g:aa)(p:o.length<=m+3):(i6 r a.tt b.tt (d7 c g a b).tt=true/\M7 h d f l c m o.length q g a b o (b5 i j e)=true)<->(m3 h l c false (succ (succ (succ m))) o.length r q o a b (d8 false a) (d8 false b) (lor (a8 false i) (a8 false j)) (b5 i j e) e g).any (fun s=>d4 h d f l c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[M7,S9 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,d8,i7,ac,↓reduceIte,BF,ah,aj,ak,true_and,af,ad];tauto
lemma Ov {i d g o c m q p:ℕ}{e j l f:W H}{a b:H}(h:aa)(r:succ e.length < m+3):(i6 q a.tt b.tt (d7 c h a b).tt=true/\Am i d g o c m e.length p h a b e (b5 j l f)=true)<->(m3 i o c true (succ (succ (succ m))) e.length q p e a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true l)) (b5 j l f) f h).any (fun s=>d4 i d g o c (m+2) true s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[Am,S9 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),j8 (by omega:e.length≠succ (succ (succ m))),j8 (by omega:succ e.length≠succ (succ (succ m))),d8,M6,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma G9 {g c d j e m p:ℕ}{i f:aa}{a b:H}{o r:W H}(h:m9 g c d j e m p f a b o r=true):l5 g c d j e m p i f a b o r=true:=by unfold m9 at h;unfold l5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma cD {g c d i e m o:ℕ}{f:aa}{a b:H}{l r:W H}(h:H4 g c d i e m o f a b l r=true):w5 g c d i e m o f a b l r=true:=by unfold H4 at h;unfold w5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Fj {h d f i c m o z:ℕ}(e:aa){q j l g:W H}{a b:H}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=e7 h d f i c m;let t:=shiftRight c 5;u6 i z e (if e then T3 h c t o p.fD1 else T0 c t o p.fD1) (if e then L7 h i c t o false p.fTight p.fD0 p.fD1 else L5 i c t o false p.fTight p.fD0 p.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b q (b5 j l g)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq b.tt z)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq a.tt z):=by have y:=@R5 h d f i c m o e q j l g a b r s;have v:=@D2 h d f i c m o false e q j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[u6,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[u6,g9];rw[y,v]}
lemma Fk {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W H}{a b:H}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=e7 h d f i c m;let t:=shiftRight c 5;q4 i v1 z e (if e then T3 h c t o q.fD1 else T0 c t o q.fD1) (if e then L7 h i c t o false q.fTight q.fD0 q.fD1 else L5 i c t o false q.fTight q.fD0 q.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b p (b5 j l g)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@R5 h d f i c m o e p j l g a b r s;have v:=@D2 h d f i c m o false e p j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[q4,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[q4,g9];rw[y,v]}
lemma Nv (j l i e r t s:ℕ)(q:W H)(P:g1->aa):∀ g f,(n4 j l i e r t s q g f (a6 f)).any P=true<->∃ d a c,g=d.reverse++a::c/\(I1 j l i e r t s q a (a6 (d++f)) ((d++f).reverse++c) c).any P=true:=by intro g;induction g with | nil=>intro f;simp only[n4,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[n4,any_append,ad,N4,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases D4 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[ck] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma eR (i g l t c m:ℕ)(p:aa×g1):d4 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=true->(j5 g p.2.ws||(r7 i t c (succ (succ m)) p).any (fun q=>d4 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold d4 at h;dsimp only at h;rw[H8,w8] at h;rw[ad];cases d0:j5 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=e7 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->Z->aa),z.length<=m+3->(a1=true->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (a6 r) (U r)=d4 i g l t c (m+2) false c0 b4 r)->(a1=true->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (a6 r) (U r)=d4 i g l t c (m+2) false c0 b4 r)->q2 i t c (a6 z) ls pz a1 nD nK (U z)=true->(n4 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) false s.ls s.pz s.ws)=true:=by{intro a1 nD nK l2 f4 r1 r0 hu;unfold q2 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Pd _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Pi i t c ls pz a1 nD nK hs] at hh;apply (Nv _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold I1;simp only[a0,b1,r2,i7,ag,ac,↓reduceIte,any_append,Px,List.any_cons,any_nil,CB,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (f4 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:m6),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->(if e then v else y) a b (lor (c6 j) (c6 o)) (c6 f) (lor (a6 j) (a6 o)) (a6 f) j o (U f) (d7 c e a b).tt=true->(m3 i t c d (succ (succ (succ m))) z.length ls pz z a b (d8 d a) (d8 d b) (lor (a8 d j) (a8 d o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) d s.ls s.pz s.ws)=true)->p9 ls y v (U z)=true->(l6 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) d s.ls s.pz s.ws)=true:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(v5 ..).1 l3;apply (C9 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨false,i0 false a b j o f hs a0 hy⟩;exact⟨true,i0 true a b j o f hs a0 hv⟩};have b0:z.length=m+4->(e7 i g l t c (succ m)).fTight ls pz (a6 z) (U z)=true->(if beq (a8 false z) t then (l6 i t c false (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(false,s)) else []).any (fun q=>d4 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=true:=fun f0 ht=>by{dsimp only[e7] at ht;cases a4:beq (a6 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Ol] at ht;rw[<- i7,a4];simp only[f8,AT,bj];exact a3 false _ _ (fun e a b j o f hs a0 h1=>(Nz e f0).mp ⟨a0,by cases e<;>exact (Fg _ f0 hs).symm.trans h1⟩) ht};unfold r7;rw[w8];cases nb;{simp only[ah,aj,f8] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[e7] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (a6 z) t=true/\L4 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (U z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L6 g h1,d0] at h;exact Fi h;simp only[j8 h1] at h;exact Fi h};rw[<- i7,m1.1];simp only[f8,AT,bj];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Ob b2).1 m1.2;apply (C9 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Oi e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bj,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[e7] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:T1 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (a6 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (U z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L6 g h1,d0] at h;exact h;simp only[j8 h1] at h;exact h};unfold T1 at k2;rw[f2,ad] at k2;rcases k2 with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>(Ov e e4).mp ⟨a0,by cases e<;>exact (Fu _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 true _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact D3 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact D3 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[e7] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=true->a6 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->l5 i g l t c m pz d3 e a b z (b5 j o f)=true->(m3 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[G8];dsimp only;simp only[l5,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[S9 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),j8 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [Eq,<- hs,l1 p2],he⟩))⟩}};have c2:q2 i t c (a6 z) ls pz true (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (U z)=true->(n4 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) false s.ls s.pz s.ws)=true:=fun hu=>c1 true _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=D3 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(D0 i g l t c m _ _ r (by omega)).1) hu;unfold Gl at h;cases a4:beq (a6 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Qk] at h;cases hf:z.filter (fun w=>!h5 (xor t (b9 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>exact (D2 false _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[Pv,o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Fj _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact G9 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Pw,o3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Fk _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases m4:beq b.tt u1.tt<;>simp only[t3,t2,t0,m4] at d1<;>first | exact G9 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[Ae,o3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (G9 (by cases e<;>exact (R5 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 true (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (D2 true _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[e7] at h;have g0:=beq_eq.mp h3;unfold Gk at h;rw[f2,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->w5 i g l t c m pz e a b z (b5 j o f)=true->(m3 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun e a b j o f _ a0 hP=>by{rw[G8];dsimp only;simp only[w5,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[S9 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),j8 (by omega:succ z.length≠succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[Z2,t7];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[Z2,t7];exact k3,he⟩))⟩}};cases a4:beq (a6 z) t;{rw[a4] at hb;rw[Ae,o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (cD (by cases e<;>exact (Fa _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Ot g0).1 hb;apply (C9 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 false _ _ b2 (by simp) (fun _ _ r hr=>(D0 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[f8];exact b0 (beq_eq.mp h4) h}}
lemma bI (e c f g d m:ℕ)(o:W (aa×g1))(j:o.all (fun p=>!j5 c p.2.ws)=true)(i:(o.flatMap (r7 e g d (succ (succ m)))).all (fun q=>!d4 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=true):o.all (fun p=>!d4 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by rw[bk] at j i ⊢;intro p s;have y:j5 c p.2.ws=false:=by{simpa using j p s};rw[cc];cases h:d4 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=eR e c f g d m p h;rw[y,ak,bp] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (r7 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Y7 (f c e g d l:ℕ)(j:W g1)(i:j.all (fun s=>!j5 c s.ws)=true)(h:(j.flatMap (fun s=>r7 f g d (succ (succ l)) (true,s))).all (fun q=>!d4 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=true):j.all (fun s=>!d4 f c e g d (succ (succ (succ l))) true s.ls s.pz s.ws)=true:=by have m:=bI f c e g d l (j.map (fun s=>(true,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def e8 (a:W H):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def o6 (c a b e:ℕ)(d:W H):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (e8 d)) a) a&&beq (a8 (!beq d.length (e+1)) d) c&&(if beq d.length e then h7 c d else true)
end FastEval
section Soundness
def T2 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure c9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o2 pairs w.tt
 hhi:w.hi=n9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:T2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:T2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n1 lanes.length^^^w.c
lemma q9 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:H}(e:c9 M d c w):T2 w.c c.length (fun l=>f3 (c.getD l (0,0)).1 w.tt=true):=by refine⟨e.hc ▸ p4 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,t9];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Gf p n;refine⟨m,fun g=>(y8 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma k9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else false:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma l4 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else false:=by rw[e.hs1,e.hlo,e.hhi,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma t6 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else false:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma dN {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma fU {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c9 M d c a)(f:c9 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;c9 M d c ⟨y,o,v,t,m,z,s,r,q,n1 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[y9,e.sub,f.sub]};{rw[e.hlo,f.hlo,fN]};{rw[e.hhi,f.hhi,fL]};{refine⟨p4 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[t9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Gf u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y9];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BT]}};{refine⟨q6 e.hb.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Ad u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y9,uP (j i).1,vP (j i).2,ce]}
lemma gV {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c9 M d c a)(f:c9 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;c9 M d c ⟨y,o,v,t,m,z,s,r,q,n1 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[D7,e.sub,f.sub]};{rw[e.hlo,f.hlo,fY]};{rw[e.hhi,f.hhi,fX]};{refine⟨q6 e.ha.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Ad u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D7,uP (j i).1,vP (j i).2];rfl};{refine⟨p4 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[t9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Gf u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D7];rcases j i with h | h;{rw[uP h,bd,S2 (by rw[be,ce])]};{rw[vP h,S2 (by rw[be,ce])]}}
lemma fV {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:H}(j:∀ o ∈ c,M.testBit o.1=true/\M.testBit o.2=true)(f:∀ p ∈ d,p.1&&&M=p.1)(e:c9 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;c9 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,fP (fun o h=>(j o h).1)]};{rw[e.hhi,fM (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,p6,p5];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[L8 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[L8 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,bd]};{exact e.hnc}
lemma eD {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:c9 M j c a)(q:c9 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=c7 r l)(a0:∀ l < c.length,c7 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:H),c9 M j c w->∀ l < c.length,¬(c7 w.a l=1/\c7 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cn,co e];exact bu e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Ep c.length r (a.c&&&b.c) o (q6 (q9 i).1) (fun l e=>by
  rw[v8];have h0:=a0 l e;have h1:=((q9 i).2 l e).1;have h2:=((q9 q).2 l e).1;have h3:=(Ad h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=k7 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=k7 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact bZ c.length _ _ t.1 s.1 (fun l e=>by
   change c7 (r - d) l=c7 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l)/\c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l) /\
   c7 a.c l=c7 a.a l|||c7 a.b l/\c7 b.c l=c7 b.a l|||c7 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Py,Nw _ _ e,t9],
   by rw[q.hnc,q.hc,Py,Nw _ _ e,t9],
   by rw[i.hc,t9],by rw[q.hc,t9]⟩
 cases m<;>simp only[↓reduceIte,ac,f7,g2]
 . exact b0 _ _ (p4 (q6 i.ha.1) (q6 q.ha.1))
    (p4 (p4 i.ha.1 q.ha.1) (q6 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t9,v8,e1,e2,e3,e4] using dQ (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (p4 (q6 i.hb.1) (q6 q.hb.1))
    (p4 (q6 i.ha.1) (p4 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t9,v8,e1,e2,e3,e4] using eA (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma bL {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(h:c9 M d c a)(g:c9 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;c7 (a.c&&&b.c) l<=c7 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,v8,t9];{exact bY o m j i};{exact cN o m j i}
lemma fI (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fT (M p q:ℕ)(e:M.testBit p=true)(d:M.testBit q=true)(a z:ℕ)(c:z ∈ e5 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[e5,ba,bb] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma M8 (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p=true/\z.testBit q=false):(a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma eY (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p=false/\z.testBit q=true):(a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H1 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){nu:ℕ}{s:W ℕ}{m:W H}(j:∀ w ∈ m,c9 M c g w)(h:f9 (d6 M) (e5 M) e nu s (m.map H.tt).toFinset):a8 true m=2^c.length - 1:=by apply ao;intro r;rw[j3,ap];by_cases l:r < c.length;{simp only[l,decide_true,bp];have f:=y _ (bu l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=aY (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (fI M c[r].1 c[r].2) (fT M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=true;rw[l4 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(d8 true w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=true at i;rw[l4 (j w p)] at i;simp[l] at i}}
lemma Et {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){v:W ℕ}{m:W H}(i:∀ w ∈ m,c9 M c f w)(h:f9 (d6 M) (e5 M) e 0 v (m.map H.tt).toFinset):a8 false m=2^c.length - 1:=by apply ao;intro r;rw[j3,ap];by_cases j:r < c.length;{simp only[j,decide_true,bp];have l:=z _ (bu j);have q:e.testBit c[r].1=true/\e.testBit c[r].2=false:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=aZ (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) q (M8 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=true;rw[k9 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[k9 (i w p)] at g;simp[j] at g}}
lemma H0 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=true/\d.testBit q.1=true/\M.testBit q.2=true/\d.testBit q.2=false){k nu:ℕ}{v:W ℕ}{i:W H}(p:(i.map H.tt).Nodup)(l:∀ w ∈ i,c9 M c f w)(h:f9 (d6 M) (e5 M) d nu v (i.map H.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):a8 false i=2^c.length - 1:=by have e:=l9 h;rw[br p,bt,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[j3,ap];by_cases m:r < c.length;{simp only[m,decide_true,bp];have o:=hp _ (bu m);have y:d.testBit c[r].1=true/\d.testBit c[r].2=false:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) y (M8 M c[r].1 c[r].2) h (by rw[br p,bt,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=true;rw[k9 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[k9 (l w s)] at g;simp[m] at g}}
lemma Np {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\f.testBit pq.1=true/\M.testBit pq.2=true/\f.testBit pq.2=false):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),f9 (d6 M) (e5 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=true/\w.testBit c[r].2=false)\/(∃ w ∈ S,w.testBit c[r].1=false/\w.testBit c[r].2=true):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=l9 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BU,AJ l1] at hc;have:=cm b d;omega};{rw[AJ k3] at hc;have:=cm a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bm y];omega};refine⟨s,∅,cv _,BR _,AU _,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (M8 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{exact (M8 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bm (by simp[l0,j]),bm b1]};have g:(insert z d).card=zs.length:=by{rw[bm y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(aN.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(aN.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cq.mpr (by intro u p d2;rcases aN.mp p with rfl | h4;exact j (hY d2);rcases aN.mp h4 with rfl | h3;exact b1 (hY d2);exact cq.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cq.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bw a (bw b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (M8 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bw a (bw b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (eY M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=l9 a0;rw[bm y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bm j]};have g:(insert z d).card=zs.length+1:=by{rw[bm y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bb.mp (ba.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (M8 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{right;refine⟨a,cu _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Om {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W H)(f:∀ w ∈ ws,c9 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map H.tt).toFinset)(hS:S ⊆ (ws.map H.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=true/\u.testBit c[r].2=false)\/(∃ u ∈ S,u.testBit c[r].1=false/\u.testBit c[r].2=true)):h7 (2^c.length - 1) ws=true:=by rw[M1,af];set c2:=2^c.length - 1;set d:=c2^^^b9 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=true:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=false:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[f7,ch,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(b9 ws).testBit r=false:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(b9 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[k9 (f w j)] at p;split_ifs at p with h;rw[af,cc] at p;have m:w.s1.testBit r=true:=by{rw[l4 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[t6 (f w j)] at q;split_ifs at q with h;rw[af,cc] at q;have m:w.s1.testBit r=true:=by{rw[l4 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bk];intro w j;unfold h5;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cq.mp z (l false w j h1) (l true w j h2))};{rw[beq_eq];apply ao;intro r;rw[cT,ap];by_cases h:r < c.length;{simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=true:=beq_eq.mpr (by by_contra b0;exact cq.mp z y (l true w j b0));unfold w6;simp only[a0,f8];by_cases a1:beq (land d w.s0) 0=true;{simp only[a1,f8];rw[l4 (f w j)];simp[h,e,i]};{simp only[a1,h6];rw[k9 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=true:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l false w j b0));unfold w6;simp only[a1,f8];by_cases a0:beq (land d w.a0) 0=true;{simp only[a0,f8];rw[l4 (f w j)];simp[h,e,i]};{simp only[a0,h6];rw[t6 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(w6 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bp.mp ha;unfold w6 at t;split_ifs at t;{rw[l4 (f w j)] at t;simp[h] at t};{rw[t6 (f w j)] at t;simp[h] at t};{rw[k9 (f w j)] at t;simp[h] at t}}}}
lemma Y9 {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=true/\c.testBit v.1=true/\M.testBit v.2=true/\c.testBit v.2=false){k nu:ℕ}{q:W ℕ}{i:W H}(m:(i.map H.tt).Nodup)(j:∀ w ∈ i,c9 M e l w)(h:f9 (d6 M) (e5 M) c nu q (i.map H.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):h7 (2^e.length - 1) i=true:=by have f:=l9 h;rw[br m,bt,hc] at f;by_cases y:q.length+1=k;{have p:=H0 hp m j h (Nat.le_refl _) (by omega);refine Om i j (i.map H.tt).toFinset ∅ (cv _) (BR _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[j3,ap] at g;simp only[hr,decide_true,bp] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=true at d;rw[k9 (j w z)] at d;simp only[hr,↓reduceDIte,af,cc] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Np hp q nu (i.map H.tt).toFinset h (by rw[br m,bt,hc,s]);exact Om i j R S hR hS o t}
lemma Nr {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=true/\d.testBit r.1=true/\M.testBit r.2=true/\d.testBit r.2=false){k nu:ℕ}{q:W ℕ}{j:W H}(m:(j.map H.tt).Nodup)(p:∀ w ∈ j,c9 M c l w)(h:f9 (d6 M) (e5 M) d nu q (j.map H.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map H.tt).toFinset/\S ⊆ (j.map H.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=true/\u.testBit c[i].2=false)\/(∃ u ∈ S,u.testBit c[i].1=false/\u.testBit c[i].2=true):=by have f:=l9 h;rw[br m,bt,z] at f;by_cases s:q.length+1=k;{have o:=H0 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map H.tt).toFinset,∅,cv _,BR _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[j3,ap] at g;simp only[t,decide_true,bp] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=true at e;rw[k9 (p w v)] at e;simp only[t,↓reduceDIte,af,cc] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Np y q nu _ h (by rw[br m,bt,z];omega)}
lemma cU {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\e.testBit pq.1=true/\M.testBit pq.2=true/\e.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{j:H}{r:W H}(b0:((j::r).map H.tt).Nodup)(s:∀ w ∈ j::r,c9 M c l w)(h:f9 (d6 M) (e5 M) e nu zs ((j::r).map H.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (a8 true r) j.s0) (2^c.length - 1)||beq (lor (a8 true r) j.a0) (2^c.length - 1))=true:=by obtain⟨R,S,hR,hS,v,a1⟩:=Nr hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,c9 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=true->j.tt ∉ S)->(y=false->j.tt ∉ R)->lor (a8 true r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[g2,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[f8];rw[k9 d];simp[q,p,o]};{left;rw[j3,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l4 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[t6 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[j3,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l4 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(a8 true r).testBit i=false:=by{rw[j3,BG];intro w t;change ¬ w.s1.testBit i=true;rw[l4 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[t6 d];simp[q]};{rw[k9 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g true (fun _=>cq.mp v a0) (by simp))};{exact inr (g false (by simp) (fun _=>a0))}
lemma cV {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=true/\g.testBit pq.1=true/\M.testBit pq.2=true/\g.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{q s:H}{r:W H}(c1:((q::s::r).map H.tt).Nodup)(y:∀ w ∈ q::s::r,c9 M e t w)(h:f9 (d6 M) (e5 M) g nu zs ((q::s::r).map H.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):r8 (2^e.length - 1) (a8 true r) q.s0 q.a0 s.s0 s.a0=true:=by obtain⟨R,S,hR,hS,j,a2⟩:=Nr hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,c9 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=true->q.tt ∉ S)->(b1=false->q.tt ∉ R)->(b2=true->s.tt ∉ S)->(b2=false->s.tt ∉ R)->lor (lor (a8 true r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[g2,g2,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[f8];rw[k9 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[f8];rw[k9 d];simp[p,o,m]};{left;left;rw[j3,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l4 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[t6 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[t6 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[j3,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l4 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(a8 true r).testBit i=false:=by{rw[j3,BG];intro w hw;change ¬ w.s1.testBit i=true;rw[l4 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[t6 c,t6 d];simp[p]};{rw[t6 c,k9 d];simp[p]};{rw[k9 c,t6 d];simp[p]};{rw[k9 c,k9 d];simp[p]}}};unfold r8;simp only[f2,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f true true (fun _=>cq.mp j z) (by simp) (fun _=>cq.mp j a0) (by simp)};{right;left;exact f true false (fun _=>cq.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f false true (by simp) (fun _=>z) (fun _=>cq.mp j a0) (by simp)};{right;right;right;exact f false false (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma Eu {M c:ℕ}{nb:aa}{t:W ℕ}{m:W H}(i:(m.map H.tt).Nodup)(h:f9 (d6 M) (e5 M) c nb.toNat t (m.map H.tt).toFinset)(b1:t.length<=1):u5 nb c (M^^^c) m=true:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=Y8 i h;simp[u5,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bt H.tt,<- br i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[aN,bb] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[d6,ba,aN,bb] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[u5,f2,l,j,<- s]};{rcases r.1 with s | s;{simp only[u5,f2,ad,beq_eq,f7];left;rw[l,j,bf,<- s]};{simp only[u5,f2,ad,beq_eq,g2];right;rw[l,j,bd,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=Y8 i hs';simp only[e5,ba,bb] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm};simp[u5,f2,hx,b2]}}}
lemma Ow {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W H}(u3:(ws.map H.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:f9 (d6 M) (e5 M) e nb.toNat zs (ws.map H.tt).toFinset)(hle:zs.length<=2):q3 nb M e (M^^^e) ws=true:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,ch] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ d6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[d6] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Eu u3 h h1;cases ws with | nil=>simp[u5] at l1 | cons a t =>{cases t with | nil=>simpa[q3,u5] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[u5,q3,f2,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[u5] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=l9 h;rw[br u3,bt,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 f4,a1.toNat+o.toNat<=nb.toNat/\m5 (d6 M) (e5 M) a1 (ws.map H.tt).toFinset z1 s1/\m5 (d6 M) (e5 M) o s1 z2 f4/\f4={e}:=by{rcases h with ⟨s1,⟨d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨false,false,s1,f4,by simp,d1,d2,b1⟩};{exact⟨false,true,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,false,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,true,s1,f4,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,f4,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ d6 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[q3,f2,ad,beq_eq,f7,g2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- CA] using (congrArg (M^^^·) h1).symm};simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:ab ℕ) d;rw[bv] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:ab ℕ) d;have h2:=cm a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[q3,f2,ad,beq_eq,f7,g2];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def g5 (ws:W H)(l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma bR {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W H}(o:(h.map H.tt).Nodup)(j:∀ w ∈ h,c9 M d c w){l:ℕ}(y:l < c.length):g5 h l<=((h.map H.tt).toFinset.filter (fun t=>f3 (c.getD l (0,0)).1 t=true)).card:=by induction h with | nil=>simp[g5] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,c9 M d c x:=fun x s=>j x (ca _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(q9 f).2 l y;simp only[g5,bq,cr,BV,AV];have m:w.tt ∉ (e.map H.tt).toFinset.filter (fun t=>f3 (c.getD l (0,0)).1 t=true):=fun v=>hnd'.1 (au.mp (ba.mp v).1);by_cases p:f3 (c.getD l (0,0)).1 w.tt=true;{simp only[p,f8,bm m];unfold g5 at i;omega};{have q:c7 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def l7 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W H):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   j9 (d6 f) (e5 f) u un (g f) av /\
   (∀ w ∈ ws,g7 f av (w.tt&&&f)) /\
   c7 pz l+lb_l+g5 ws l=32+u+k
lemma cC {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W H}(h:l7 c d k e o m)(hle:f<=e):l7 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma H3 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W H}(b2:(v.map H.tt).Nodup)(a1:∀ w ∈ v,c9 M j c w)(i:l7 avM_fn c k nu pz v)(b0:f9 (d6 M) (e5 M) d nu zs (v.map H.tt).toFinset)(hle:zs.length<=k):pz&&&g8 c.length=g8 c.length:=by rw[y6 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cn,co hl];exact bu hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map H.tt).toFinset,g7 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=El e q o zs nu (v.map H.tt).toFinset av b0 h;have f:=Pb r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (L9 f (by omega) a2)};have hfc:=bR b2 a1 hl;omega
lemma bO {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W H}{a b:H}:∀ (p j:W H) (e:ℕ) (f:W H) (c:g1),(c ∈ m3 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (a8 d p)) (b5 m (p.reverse++j) f) f false\/c ∈ m3 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (a8 d p)) (b5 m (p.reverse++j) f) f true)->c ∈ D8 l o i d g s v t r a (d8 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[ci,D8,bg,BK,z6,g2,cl] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[cb,D8,bg];right;apply z (y::j) (lor e (d8 d y)) f c;simpa[ay,ax,o5,g2,bc] using q
lemma bP {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W H}{a b:H}:∀ (o i:W H) (e:ℕ) (l f:W H) (c:g1),(c ∈ m3 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (a8 d o)) (a8 d l)) (b5 (o.reverse++i) l.reverse f) f false\/c ∈ m3 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (a8 d o)) (a8 d l)) (b5 (o.reverse++i) l.reverse f) f true)->c ∈ l6 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[ci,l6,bg,BK,z6,g2,cl] at p ⊢;left;exact bO l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[cb,l6,bg];right;apply v (y::i) (lor e (d8 d y)) l f c;simpa[ay,ax,o5,g2,bc] using p
lemma dC {i j g:ℕ}{f p r q:ℕ}{o:W H}{a:H}:∀ (l h:W H) (d:ℕ) (e:W H) (c:g1),c ∈ I1 i j g f p r q o a (lor d (a8 false l)) ((l.reverse++h).reverse++e) e->c ∈ n4 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[ci,n4,bg,BK,z6,g2,cl] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[cb,n4,bg];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,o5,d8,g2,bc] using m
lemma Pn {d c:W H}(e:d.Perm c)(l:ℕ):g5 d l=g5 c l :=
 (e.map _).sum_eq
lemma aX {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W H}{a b nw:H}(t:aa)(i:c9 M k1 c a)(m:c9 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ d6 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:l7 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=c7 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,false=>b1 | true,false=>b1 - a.c | false,true=>b1 - b.c | true,true=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;l7 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,c7 b1 l<=62/\c7 b1 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by have f:=q9 i;have g:=q9 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact p4 (p4 i.ha.1 m.ha.1) (q6 i.hb.1)};{exact p4 (q6 i.ha.1) (p4 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,c7 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,v8,t9];{exact dL (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact dP (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,c7 (a.c&&&b.c) l<=1:=fun l e=>by{rw[v8];exact (Ad (f.2 l e).1 (g.2 l e).1).1};have l2:=Ep c.length pz (a.c&&&b.c) e2.1 (q6 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=k7 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=bL i m t;have d:∀ l < c.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c7 (a.c&&&b.c) l<=c7 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\j9 (d6 za) (e5 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),g7 za q (w.tt&&&za))/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+g5 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:g5 ws l=c7 a.c l+c7 b.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr];omega};have s0:g5 (nw::r) l=c7 nw.c l+g5 r l:=by{simp only[g5,bq,cr]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},g7 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:c7 a.c l=0/\c7 b.c l=0;{have z1:c7 (a.c&&&b.c) l=0:=by{rw[v8,h0.1,h0.2];rfl};rcases Oq av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Ok c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Oo c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Fm (j w hw)),by omega⟩}};{have o1:c7 a.c l=1\/c7 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>Z1 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>Z1 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(dK u2 t3).2 o1;rw[v8] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:H),x.c < 64^c.length->(∀ l < c.length,c7 x.c l<=1)->(x=a\/x=b)->l7 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have f4:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨f4.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[f4.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:g5 (nw::x::r) l=c7 x.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=k7 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:g5 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma bF {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W H}{a nw:H}(d3:c9 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ e5 M a.tt)(y:ws.Perm (a::r))(q:l7 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=c7 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;l7 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c7 a1 l<=62/\c7 a1 l=c7 pz l - c7 a.c l):=by have e:=q9 d3;have d:=k7 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\j9 (d6 n) (e5 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),g7 n j (w.tt&&&n))/\c7 (pz - a.c) l+h4+g5 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cn,co g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:g5 ws l=c7 a.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr]};have h3:g5 (nw::r) l=c7 a.c l+g5 r l:=by{simp only[g5,bq,cr,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},g7 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:c7 a.c l=0;{rcases Os (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Ok v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Op v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Fm (i w hw)),by omega⟩}};{have t:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,L8 (z _ c3)];rcases (y8 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=k7 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:g5 (nw::a::r) l=c7 a.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[d.2 l g] at b0;omega}
lemma bK {M:ℕ}{d j:W (ℕ×ℕ)}{i:W H}{a b:H}(e:aa)(l:∀ w ∈ i,c9 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (a6 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):a6 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[g2,f7,n6,an,al,aq] at f;rw[<- f];cases c:(a6 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=false:=by
    by_contra h1;have m:a.s0.testBit r=true:=by cases t:a.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[i7,j3,bp];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=false:=by
    by_contra h1;have m:b.s0.testBit r=true:=by cases t:b.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[i7,j3,bp];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,f7,g2,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma dG {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c9 M c d a)(h:c9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,f7,g2,n6,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma dH {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c9 M c d a)(h:c9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,f7,g2,n6,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Z5 {g d e c:W H}{a b w:H}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ b5 d e c):w ∈ g:=by rw[f];unfold b5 at h;simp only[bg,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Oh {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W H}{a b k:H}{a0:aa}(j:∀ w ∈ q,c9 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:a8 false (d7 a1 a0 a b::k::b5 h i g)=2^c.length - 1):a6 q=2^c.length - 1:=by rw[i7];have ha:c9 M c e a:=j a (f ▸ by simp);have hb:c9 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,j3];by_cases p:r < c.length;{simp only[p,decide_true,bp];have m:(a8 false (d7 a1 a0 a b::k::b5 h i g)).testBit r=true:=by{rw[o,ap];simp[p]};rw[j3,bp] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases dG ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,Z5 f s,d⟩}};{simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=true;rw[k9 (j w y)];simp[p]}
lemma aT (m:W H)(r:ℕ):(b9 m).testBit r=true<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=true/\t.s1.testBit r=true:=by induction m with | nil=>simp only[b9,ch,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[b9,an,al,ad,af,Fp,bp,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BD o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[ci] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[cb,ck] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Nm {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W H}{a b g w:H}{q:aa}(o0:(ws.map H.tt).Nodup)(e2:∀ u ∈ ws,c9 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ b5 j l c)(y:h5 ((2^d.length - 1)^^^b9 ws) w=false):h7 (2^d.length - 1) (d7 o q a b::g::b5 j l c)=false:=by set p:=2^d.length - 1;have ha:c9 M d s a:=e2 a (a1 ▸ by simp);have hb:c9 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=Z5 a1 v;have t:c9 M d s w:=e2 w c3;have i:(a::b::b5 j l c).map H.tt |>.Nodup:=by{have hp:List.Perm (a::b::b5 j l c) ws:=by{rw[a1];unfold b5;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BL;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map H.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,ca _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(b5 j l c).map H.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=d7 o q a b::g::b5 j l c;have b2:∀ r,w.s1.testBit r=true->(b9 ws).testBit r=false->(b9 f).testBit r=false:=by{intro r b1 e3;by_contra htrue;have ht:(b9 f).testBit r=true:=by{cases h:(b9 f).testBit r<;>simp_all};rw[aT] at ht;have z:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu l0=>L0 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=false:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=false:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(d7 o q a b).s1.testBit r=false:=by{cases h:(d7 o q a b).s1.testBit r with | false=>rfl | true =>{rcases dH ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=false:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=d7 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,ci] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,cb,ci] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,cb] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,cb,ck] at a0;have a2:b5 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Z5 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (Z5 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,bq,List.nodup_append,az,bg,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:h5 (p^^^b9 f) w=false:=by{unfold h5 at y ⊢;simp only[BN] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=true->w.s1.testBit r=true)->beq (land (p^^^b9 ws) e) 0=false->beq (land (p^^^b9 f) e) 0=false:=by{intro e o1 h4;have m1:land (p^^^b9 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^b9 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^b9 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[ch,f7,al];cases hm:e.testBit r;{simp};{simp only[CC];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=l4 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=true:=by{simp[p,p0]};have h0':((p^^^b9 f)&&&e).testBit r=false:=by{rw[<- f7,hz',ch]};rw[al,hm,CC,aq,e1] at h0';cases hd:(b9 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[M1];have d3:f.all (h5 (p^^^b9 f))=false:=by{rw[List.all_eq_false];exact⟨w,ca _ (ca _ v),by simp[c1]⟩};simp[d3]
lemma L3 {l d e c:W H}{a b w:H}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ b5 d e c:=by rw[f] at j;unfold b5;simp only[bg,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Nu {g:W H}(c:(g.map H.tt).Nodup){x y:H}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[bq,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma cB {r p s m:W H}{a b i h:H}(f:(r.map H.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:H->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ b5 p s m,P w=true:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,L3 g (bs.mp d).1 h1.1 h1.2,(bs.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,L3 g (bs.mp c).1 h2.1 h2.2,(bs.mp c).2⟩};exfalso;have e:((r.filter P).map H.tt).Nodup:=f.sublist (List.filter_sublist.map H.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[bq,List.map_nil,az,BW] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,bq,AL,bq] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=true:=by{rw[<- Nu f (g ▸ (bs.mp c).1) (by simp) a0];exact (bs.mp c).2};have a2:P b=true:=by{rw[<- Nu f (g ▸ (bs.mp d).1) (by simp) q];exact (bs.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,ci] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,cb] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma cA {m p q l:W H}{a b j i g:H}{us:W H}(s:(m.map H.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:H->aa)(r:m.filter P=j::i::g::us):∃ w ∈ b5 p q l,P w=true:=by have c:((m.filter P).map H.tt).Nodup:=s.sublist (List.filter_sublist.map H.tt);rw[r] at c;simp only[bq,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,L3 o (bs.mp f).1 c1.1 c1.2,(bs.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,L3 o (bs.mp e).1 c2.1 c2.2,(bs.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,L3 o (bs.mp d).1 z.1 z.2,(bs.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Qe {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=false:=by rw[e.hs1,e.hlo,e.hhi,aq,p6,p5];have f:¬ r < c.length:=by{omega};simp[f]
lemma Ev {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->Z->aa)(i:W H)(a4:∀ w ∈ i,c9 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (a6 r) (U r)=d4 M g l (2^d.length - 1) e (m+2) false v q r)(b3:c=true->∀ v q r,r.length=succ i.length->nK v q (a6 r) (U r)=d4 M g l (2^d.length - 1) e (m+2) false v q r)(h:(n4 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>d4 M g l (2^d.length - 1) e (m+2) false s.ls s.pz s.ws)=true):q2 M (2^d.length - 1) e (a6 i) ls pz c nD nK (U i)=true:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Nv _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold I1 at p;dsimp only at p;cases y:A5 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:q1 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Px,List.any_cons,any_nil,CB,ble_eq.mpr c0,ai,<- c2,i7,ad] at p;have b1:beq (lor (a6 i) a.s1) t=true:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (a8 false z) (a8 false o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (a6 i) a.s1=t:=by{intro x hx d1;rw[i7];apply ao;intro r;rw[g2,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=true:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- g2,h,ap];simp[hr]);rw[<- hx] at b2;have c3:a8 false i|||a.s1=((a8 false z|||a8 false o)|||a.a0)|||a.s0:=by{rw[hs,v9,R7,o5,<- dN qa];apply ao;intro j;simp only[an,d8];cases (a8 false z).testBit j<;>cases (a8 false o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,j3,l4 qa];have h0:i.any (fun w=>(d8 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=true;rw[k9 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold q2;apply (Pd _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Pi M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[i7] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[i7] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma aO {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->Z->aa}{d:W H}{u1 u2:H}(a2:∀ w ∈ d,c9 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:h5 ((2^c.length - 1)^^^b9 d) u1=false)(a3:h5 ((2^c.length - 1)^^^b9 d) u2=false):q2 q (2^c.length - 1) m (a6 d) ls pz f nD nK (U d)=false:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,h5 (e^^^b9 d) u=false->∃ r,e.testBit r=true/\(a6 d).testBit r=false/\∀ a ∈ d,a≠u->a.s1.testBit r=false:=by{intro u hu hv;unfold h5 at hv;simp only[BN] at hv;have h4:∃ r,(land (e^^^b9 d) u.a0).testBit r=true:=by{by_contra k;push Not at k;have hz:land (e^^^b9 d) u.a0=0:=ao fun r=>by{rw[ch];cases h:(land (e^^^b9 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact BM hv.2};rcases h4 with ⟨r,hr⟩;rw[f7,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=true/\u.s0.testBit r=false:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=true->u.s1.testBit r=true:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=true:=by{have h3:r < c.length:=by{by_contra n;rw[Qe j r (cp n)] at g;cases g.1};change (2^c.length - 1).testBit r=true;rw[ap];exact decide_eq_true h3};have z:(b9 d).testBit r=false:=by{have h1':=hr.1;rw[s] at h1';cases hd:(b9 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=false:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (L0 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[i7,j3];cases h:d.any (fun w=>(d8 false w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[d8,g.2])};{have b1:=a2 a ha;rw[d8,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,f4,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (a6 d) a.s1) e=false:=fun a ha=>j8 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[g2,an,k2,e1 u1 h1 b0,f4] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[g2,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->M2 q e m (a6 d) ls pz f nD nK (U p) v p0=false:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[M2,U];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma dF {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:g1)(f:(c.ws.map H.tt).Nodup)(i:∀ w ∈ c.ws,c9 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=c7 c.pz l)(a1:c.ws.length<=k+4):(j5 d c.ws||(r7 M (2^b2.length - 1) (g8 a4.length) (k+2) (nb,c)).any (fun q=>d4 M d g (2^b2.length - 1) (g8 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->d4 M d g (2^b2.length - 1) (g8 a4.length) (k+3) nb c.ls c.pz c.ws=true:=by intro h;set m:=2^b2.length - 1;set gd:=g8 a4.length;set r5:=e7 M d g m gd k;unfold d4;dsimp only;rw[H8,w8];rw[ad] at h;cases d2:j5 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold r7 at t;rw[w8] at t;have e0:c.ws.length=k+4->(if beq (a8 false c.ws) m then (l6 M m gd false (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(false,s)) else []).any (fun q=>d4 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=true->(e7 M d g m gd (succ k)).fTight c.ls c.pz (a6 c.ws) (U c.ws)=true:=fun i0 hk=>by{dsimp only[e7];cases a3:beq (a6 c.ws) m;rw[<- i7,a3] at hk;simp at hk;dsimp only;rw[<- i7,a3] at hk;simp only[f8,AT,bj] at hk;rw[Ol];obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Nz e i0).mpr v;apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Fg false i0 z).trans hP⟩;exact inr ⟨y,(Fg true i0 z).trans hP⟩};cases nb;{simp only[ah,aj,f8] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[e7];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (a6 c.ws) m=true/\L4 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (U c.ws)=true:=by{cases a3:beq (a6 c.ws) m;rw[<- i7,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- i7,a3] at t;simp only[f8,AT,bj] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Oi e c0).mpr v;exact (Ob c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L6 d h1,d2,l0.1];exact l0.2;simp only[j8 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bj,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[e7];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:T1 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (a6 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (U c.ws)=true:=by{unfold T1;rw[f2,ad];rcases t with hB | hU;{left;rw[o3];obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Ov e g0).mpr v;apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Fu false rfl g0 z).trans hP⟩;exact inr ⟨y,(Fu true rfl g0 z).trans hP⟩};{right;exact Ev g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact D3 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact D3 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L6 d h1,d2];exact k0;simp only[j8 h1];exact k0};{dsimp only[e7];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(n4 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d4 M d g m gd (k+2) false s.ls s.pz s.ws)=true->q2 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (U c.ws)=true:=fun hU=>Ev g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=D3 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(D0 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (a6 c.ws) m->(l6 M m gd true (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d4 M d g m gd (k+2) true s.ls s.pz s.ws)=true->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,i6 c.ls a.tt b.tt (d7 gd e a b).tt=true/\(m9 M d g m gd k c.pz e a b c.ws (b5 o p j)=true\/(l5 M d g m gd k c.pz d0 e a b c.ws (b5 o p j)=true/\(d0=true\/h7 m (d7 gd e a b::a::b5 o p j)=true\/h7 m (d7 gd e a b::b::b5 o p j)=true))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;rw[G8] at v;dsimp only at v;simp only[j8 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,f4,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold m9;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨f4,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:a8 false (d7 gd e a b::a::b::b5 o p j)=lor (a6 c.ws) (d7 gd e a b).s0:=by{rw[Eq,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have m4:b ∈ c.ws:=by{rw[z];simp};have k1:a6 c.ws=m:=bK e i t0 m4 (beq_eq.mp (by rwa [<- l2]));have p0:d0=true:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (d7 gd e a b).s0=a8 false (d7 gd e a b::a::b::b5 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ b5 o p j->h5 (m^^^b9 c.ws) w=false->¬ (h7 m (d7 gd e a b::a::b5 o p j)=true\/h7 m (d7 gd e a b::b::b5 o p j)=true):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[Nm f i z (inl rfl) hw hv] at r0;cases r0};{rw[Nm f i z (inr rfl) hw hv] at k0;cases k0}};unfold Gl;cases a3:beq (a6 c.ws) m;{dsimp only[Nat.add];rw[Qk];cases hf:c.ws.filter (fun w=>!h5 (xor m (b9 c.ws)) w) with | nil =>{rw[f2,ad];rcases t with hB | hU;{left;rw[o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;have hK:=a0.elim G9 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(D2 false false a2 z (by simp)).trans hK⟩;exact inr ⟨y,(D2 false true a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[f2,ad];rcases t with hB | hU;{left;rw[Pv,o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u1.tt)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact G9 hd};{cases h0};{have s0:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by{by_contra hnot;push Not at hnot;have e3:=bs.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (L3 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Fj false a2 z).trans b4⟩;exact inr ⟨y,(Fj true a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:q2 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (U c.ws)=false:=by{have q0:((u1::u2::k3).map H.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map H.tt);have e3:=bs.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bs.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact aO i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Pw,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact G9 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=cB f z (fun w=>!h5 (m^^^b9 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Fk false a2 z).trans b4⟩;exact inr ⟨y,(Fk true a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[Ae,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:m9 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=cA f z (fun w=>!h5 (m^^^b9 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(R5 false a2 z).trans hd⟩;exact inr ⟨y,(R5 true a2 z).trans hd⟩}}}};{rw[f2,ad];rcases t with hB | hU;{left;rw[o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 true a3.symm hB;have hK:=a0.elim G9 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(D2 true false a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(D2 true true a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[e7];have j0:=beq_eq.mp h3;unfold Gk;rw[f2,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;rw[G8] at v;dsimp only at v;simp only[S9 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),z9 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,j8 (by omega:succ c.ws.length≠succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (a6 c.ws) m;{rw[Ae,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:H4 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold H4;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Oh _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Oh _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Fa false j0 z).trans hD⟩;exact inr ⟨y,(Fa true j0 z).trans hD⟩};{have hF:w5 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{unfold w5;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [Z2,t7] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [Z2,t7] at b0,e4⟩,hf⟩,hn⟩}};exact (Ot j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Ev g gd (succ (succ (succ k))) c.ls c.pz k false _ _ c.ws i c0 (z9 (by omega)).symm (fun _ _ r hr=>(D0 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[f8] at t;exact e0 (beq_eq.mp h4) t}}
lemma eH {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W H}(j0:(t.map H.tt).Nodup)(f0:∀ w ∈ t,c9 M q f w)(z2:l7 m0 f (k+3) nb.toNat pz t)(zi:i9 (d6 M) (e5 M) o nb.toNat ls zs (t.map H.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map H.tt≠[o]):∃ (c:g1) (nb':aa),(if !nb||beq t.length (k+4) then a8 false t=2^q.length - 1/\nb'=false/\c ∈ l6 M (2^q.length - 1) (g8 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ l6 M (2^q.length - 1) (g8 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ n4 M (2^q.length - 1) (g8 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nb'.toNat c.pz c.ws/\i9 (d6 M) (e5 M) o nb'.toNat c.ls k3 (c.ws.map H.tt).toFinset:=by have xg:=j7 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=Y8 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=g8 f.length;have x4:∀ l < f.length,32<=c7 pz l:=(y6 f.length pz z2.1).mp (H3 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:f9 (d6 M) (e5 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W H),(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->(chkT=true->g.length=k+3)->(chkS=true->g.length=k+2)->⟨cls,b0,g⟩ ∈ w7 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold w7;cases chkT;{simp only[h6];cases chkS;{simp};{simp[Y9 hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[H0 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:H) (r:W H),a8 d (nw::x::r)=y->beq (lor (d8 d nw|||a8 d r) (d8 d x)) y=true:=by{intro d nw x r hc;rw[beq_eq,g2,<- hc,o5,o5];apply ao;intro i;simp only[an];cases (d8 d nw).testBit i<;>cases (a8 d r).testBit i<;>cases (d8 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=j7 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg H.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:H} {l0 l1 a1:W H},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map H.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ d6 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=j7 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BL;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BL (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=fun hm=>(az.mp s1).1 (ca _ hm);have t0:b.tt ∉ r.map H.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map H.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:i6 ls a.tt b.tt z=true:=fQ ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)};let nw:H:=d7 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:c9 M q f nw:=by{have xn:shiftRight gd 5=n1 f.length:=cE f.length;cases e<;>(simp only[nw,d7,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact fU d2 p0 | exact gV d2 p0)});have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W H:=match s,k1 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,false=>d1 | true,false=>d1 - a.c | false,true=>d1 - b.c | true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map H.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,c9 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BV,aN,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=aX (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (cC z2 zy) x4 s k1;have a2:l7 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[y6 f.length d1 e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;have e4:=q9 d2;have w0:=q9 p0;have xc:∀ j < f.length,31<=c7 d1 j:=fun j hj=>by{have hq:c7 d1 j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((q9 e3).2 j hj).1;omega};have hsub_le:c7 b0 l<=c7 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(k7 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=k7 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:a8 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)=a8 d r:=by{simp[r,v9,bc]};have xf:⟨z,b0,g⟩ ∈ m3 M y gd d (k+3) t.length ls pz t a b (d8 d a) (d8 d b) (lor (lor 0 (a8 d l0)) (a8 d l1)) r a1 e:=by{unfold m3;have hpor':i6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[f7,g2,<- o0] using zw};have hfr':(if e then I0 M z t else H5 z t)=true:=by{cases e<;>simp only[↓reduceIte,ac];exact bE qa;exact bN qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=eD (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BT])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,d7] using h1};have r5:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=d8 d nw|||a8 d r:=by{rw[k2,g2,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,h6,bg];have w2:∀ (x:H),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (d8 d nw|||a8 d r) (d8 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0) then w7 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have f4:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact cV hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,f4,xl,Bool.or_true,CD,f8];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have f4:beq (d8 d nw|||a8 d r) y=true:=by{simpa[beq_eq,o5] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (a8 d r) nw.s0) y||beq (lor (a8 d r) nw.a0) y))=true:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact cU hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,f4,xm,CD,f8];exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CD,f8];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply bP l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show b5 (l0.reverse++[]) l1.reverse a1=r from by simp[b5,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=fE zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (eZ M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=true;{have zo:a8 false t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Et hp f0 xg;simp at zl};{exact H0 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:ab ℕ) m;have:=cm wa.tt {wb.tt};simp at this;omega};exact bH k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Et hp a0 (e1 ▸ j7 h4));exact⟨c,false,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=false:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>H1 hp a0 (e1 ▸ l3));exact⟨c,true,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=j7 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({a.tt}:ab ℕ) m;rw[bv] at this;omega};have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:A5 ls a.tt z=true:=fD ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BD zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BL};have v0:((a::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=(az.mp v0).1;have r0:(r.map H.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:c9 M q f nw:=by{subst z1;exact fV (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=bF (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map H.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,c9 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BV,aN,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[y6 f.length (pz - a.c) e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=q9 d2;have zf:=k7 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:a8 false g=y:=Et hp a0 (e1 ▸ x1);have k2:lor (lor 0 (a8 false l0)) (a8 false a1)=a8 false r:=by{simp[r,v9]};have xq:⟨z,b0,g⟩ ∈ I1 M y gd (k+3) t.length ls pz t a (lor 0 (a8 false l0)) r a1:=by{unfold I1;simp only[show A5 ls a.tt (xor M a.tt)=true from by simpa[n6,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,show q1 M (xor M a.tt) t=true from by simpa[n6,<- z1] using qa,ag,h6,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw from by simp[nw,z1],show lor (lor (lor 0 (a8 false l0)) (a8 false a1)) a.a0=d8 false nw|||a8 false r from by rw[k2,g2,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (d8 false nw|||a8 false r) y=true from by simpa[beq_eq,o5] using q0]};{right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have f4:beq (lor (d8 false nw|||a8 false r) a.s0) y=true:=a3 false nw a r q0;simp only[r2,y1,f4,CD,f8,BW];rfl}};have zm:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=dC l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=false:=j8 (by omega);exact⟨⟨z,b0,g⟩,false,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Ey {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=true/\a3.testBit pq.1=true/\M.testBit pq.2=true/\a3.testBit pq.2=false)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W H),(i.map H.tt).Nodup->(∀ w ∈ i,c9 M b3 a4 w)->l7 avM_fn a4 k r.toNat pz i->i9 (d6 M) (e5 M) a3 r.toNat ls zs (i.map H.tt).toFinset->zs.length<=k->d4 M a3 (M^^^a3) (2^b3.length - 1) (g8 a4.length) k r ls pz i=true:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=Y8 e d;cases r<;>simp[d4,H7,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact Eu e (j7 d) f};{exact Eu e (j7 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Ow e (fun w hw=>(o w hw).sub) c1 b2 (j7 d) f};{exact Ow e (fun w hw=>(o w hw).sub) c1 b2 (j7 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=l9 (j7 d);rw[br e,bt] at hc;omega};have q:∀ l < a4.length,32<=c7 pz l:=(y6 a4.length pz m.1).mp (H3 a0 e o m (j7 d) f);apply @dF M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map H.tt=[a3];{left;simp[H7,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=eH hp a0 e o m d f hg;unfold r7;simp only[w8];by_cases v:(!r||beq i.length (k+4))=true;{simp only[v,f8] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (a8 false i) (2^b3.length - 1)=true:=beq_eq.mpr z;simp only[a1,f8,AT,bj,bp];exact⟨c,b1,ih false c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih true c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih false c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def z7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*z7 tt rest
def z8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*z8 tt rest
lemma bU (e:ℕ)(c:W (ℕ×ℕ)):T2 (z7 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[z7],fun l g=>by simp at g⟩ | cons p d h =>{unfold z7;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[m8];simp only[BA];have i:((if beq (land e p.1) 0 then 1 else 0)+64*z7 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,f7] using j} | succ l =>{rw[m7];have m:((if beq (land e p.1) 0 then 1 else 0)+64*z7 e d)/64=z7 e d:=by{omega};rw[m];simpa[BB] using h.2 l (ct g)}}}
lemma bV (e:ℕ)(c:W (ℕ×ℕ)):T2 (z8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[z8],fun l g=>by simp at g⟩ | cons p d h =>{unfold z8;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[m8];simp only[BA];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*z8 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,f7] using j} | succ l =>{rw[m7];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*z8 e d)/64=z8 e d:=by{omega};rw[m];simpa[BB] using h.2 l (ct g)}}}
lemma H9 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W H}(p:∀ w ∈ g,c9 M f c w)(h:g.length<=63):e8 g < 64^c.length/\∀ l < c.length,c7 (e8 g) l=g5 g l/\g5 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[e8,g5,Ab],by simp[g5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,c9 M f c x:=fun x r=>p x (ca _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=q9 m
  have j:=Ep c.length w.c (e8 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change c7 (w.c+e8 d) l=c7 w.c l+g5 d l /\
   c7 w.c l+g5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def f6:ℕ:=36
def b6:ℕ:=68719476735
def e9:ℕ:=16285185663
lemma fC:b6=2^f6 - 1:=by decide +kernel
lemma w4 (r:ℕ):b6.testBit r=decide (r < f6):=by rw[fC,ap]
def Qi:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def iG (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def A3:W (W aa):=Qi.map iG
def d5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def P8 (M:ℕ):ab ℕ:=(d5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Ac (M k:ℕ):Prop:=¬ h8 (d6 M) (e5 M) (e9&&&M) k 1 (P8 M)
def I5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o2 e w.tt)&&beq w.hi (n9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (z7 w.tt d)&&beq w.b (z8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n1 d.length) w.c)
def P9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=o2 e w
 let hi:=n9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=z7 w d
 let b:=z8 w d
 let c:=lor a b
 let nc:=xor (n1 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r4:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then r4 xs d else r4 xs (x::d)
lemma M3 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:H} (h:I5 M d c w=true):c9 M d c w:=by
 unfold I5 at h;simp only[af,cc,beq_eq,f7,g2,n6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact bU w.tt c
 . rw[p];exact bV w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f5 (H:W (W aa)) (i:ℕ):ℕ:=u9 (H.map fun w=>w.getD i false)
lemma dS (H:W (W aa)) (i r:ℕ):(H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by simp only[cn,BZ];cases H[r]?<;>simp
lemma t8 (H:W (W aa)) (i r:ℕ):(f5 H i).testBit r=(H.getD r []).getD i false:=by rw[f5,Fs,dS]
lemma Gb {H:W (W aa)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by simp only[cn,co h,Option.getD_some];exact bu h
lemma Ga {H:W (W aa)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by simp[BI h]
lemma dU {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i false=w.getD i false:=by
 simp only[step,cn];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BI (by simp;omega),BI (by omega)]
lemma dT {w:W aa} {g:Gate}:(step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by simp[step]
lemma Pz (H:W (W aa)) (g:Gate) (r:ℕ):(H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cn,BZ];by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma Gn {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):f5 (H.map (fun w=>step w g)) i=f5 H i:=by
 apply ao;intro r;rw[t8,t8,Pz];by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[dU (by rw[c _ (Gb h)];exact d)]
 . simp only[h,↓reduceIte];rw[Ga (cp h)]
lemma eM {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) {i:ℕ} (d:L<=i):f5 H i=0:=by
 apply ao;intro r;rw[t8,ch];by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Gb h)];exact d)
 . rw[Ga (cp h)];rfl
lemma fH {H:W (W aa)} (hN:H.length=f6) (i r:ℕ) (hr:f6<=r):(f5 H i).testBit r=false:=by rw[t8,Ga (by omega)];rfl
lemma Qg {x:ℕ} (c:∀ r,f6<=r->x.testBit r=false):x&&&b6=x:=by apply ao;intro r;rw[al,w4];by_cases h:r < f6<;>simp[h];exact c r (cp h)
lemma Qj {x:ℕ} (c:∀ r,f6<=r->x.testBit r=false):x|||b6=b6:=by apply ao;intro r;rw[an,w4];by_cases h:r < f6<;>simp[h];exact c r (cp h)
def Gp (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma A0 {H:W (W aa)} {L:ℕ} (d:∀ w ∈ H,w.length=L) (e:H.length=f6) (g:Gate) (z:ℕ) (c:∀ r,(r < f6->z.testBit r=g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false))/\(f6<=r->z.testBit r=false)):f5 (H.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[t8,Pz];by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=dT (w:=H.getD r []) (g:=g);rw[d _ (Gb h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Qm:GateOp->aa
 | GateOp.not=>true
 | _=>false
def u4 (gs:W Gate):ℕ:=(gs.filter fun g=>Qm g.op).length
lemma aW (C:Circuit):u4 C.gates=PEqualNP.NotBracket.notCount C:=by unfold u4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma eO {H:W (W aa)} {L:ℕ} (t:∀ w ∈ H,w.length=L) (o:H.length=f6) (av:ab ℕ) (c:∀ i,g7 b6 av (f5 H i)) (g:Gate) (hg:Gp g):∃ z,(g7 b6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d6 b6 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ e5 b6 a))/\f5 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=fH o;have s:∀ r,f6<=r->b6.testBit r=false:=fun r f=>by rw[w4];simp;omega
 have hmk':∀ r,r < f6->b6.testBit r=true:=fun r f=>by rw[w4];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨b6,inl (inr (inl rfl)),A0 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b6,inl (inr (inl rfl)),A0 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f5 H i,inl (c i),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],m i r⟩
  . refine ⟨f5 H i,inl (c i),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],m i r⟩
  . refine ⟨b6^^^f5 H i,?_,A0 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^f5 H i=0
        . exact inl (inl e)
        . by_cases d:b6^^^f5 H i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f5 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f5 H i&&&f5 H j,?_,A0 t o _ _ ?_⟩
    . by_cases e:f5 H i&&&f5 H j=0
      . exact inl (inl e)
      . by_cases d:f5 H i&&&f5 H j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bf,Qg (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Qg (m i)];exact c i
            . by_cases he:f5 H i=f5 H j
              . left;rw[he,ce];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨f5 H i|||f5 H j,?_,A0 t o _ _ ?_⟩
    . by_cases e:f5 H i|||f5 H j=0
      . exact inl (inl e)
      . by_cases d:f5 H i|||f5 H j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,BY];exact c j
          . rw[b0,bd,Qj (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,cl];exact c i
            . rw[a0,Qj (m i)] at d;exact absurd rfl d
            . by_cases he:f5 H i=f5 H j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨b6^^^f5 H i,?_,A0 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^f5 H i=0
        . exact inl (inl e)
        . by_cases d:b6^^^f5 H i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f5 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def T6 (gs:W Gate) (H:W (W aa)):W (W aa):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma eS (c:W Gate):∀ H,T6 c H=H.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro H;simp[T6]
 | cons g c d=>intro H;show T6 c (H.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma eT (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Gp g)
  (m:tgt≠0) (l:tgt≠b6) :
  ∀ (L:ℕ) (H:W (W aa)) (av:ab ℕ),(∀ w ∈ H,w.length=L)->H.length=f6 ->
   (∀ i,g7 b6 av (f5 H i))->∀ o,f5 (T6 gs H) o=tgt ->
   h8 (d6 b6) (e5 b6) tgt gs.length (u4 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=eO hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=f6:=by simp[hN]
  have e:u4 gs<=u4 (g::gs):=by
   unfold u4;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,g7 b6 av (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Gn hl g hi];exact d i
    exact inl (H2 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,g7 b6 (insert z av) (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Gn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     H2 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,g7 b6 (insert z av) (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Gn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:u4 (g::gs)=u4 gs+1:=by
     unfold u4;rw[AR,ite_eq_left (by simp[Qm,j])];simp
    have h:u4 (g::gs) - 1=u4 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma gW:A3.length=f6:=by decide +kernel
lemma Ql:∀ w ∈ A3,w.length=12:=by decide +kernel
lemma Fb:e9≠0/\e9≠b6/\e9&&&b6=e9:=by decide +kernel
lemma fK:(AF 12).all (fun i=>let x:=f5 A3 i
 beq x 0||beq x b6||(d5.map (fun u=>land u b6)).contains x)=true:=by decide +kernel
def Z8 (i j w:Nat):Nat:=Y2 (CG 2 i) fun pi=>Y2 (CG 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q21 (i j w:Nat):Z8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Z8;rw[Gx,Gx,Bu,Bu];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma cK (i j w k:Nat):(Z8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q21];by_cases e:i=j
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
def j4:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Z8 i j (j4 xs w)
def Fh:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Fh xs)
lemma R4 (c:W (Nat×Nat)) (w k:Nat):(j4 c w).testBit k=w.testBit (Fh c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (cK i j _ k).trans (e _)
lemma cH (c:W (Nat×Nat)):Function.Injective (j4 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Fh c).surjective k;simpa only[R4] using congrArg (fun z:Nat=>z.testBit j) d
lemma cG (c:W (Nat×Nat)) (a b:Nat):j4 c (a&&&b)=j4 c a&&&j4 c b:=by apply ao;intro j;simp only[R4,al]
lemma cR (c:W (Nat×Nat)) (a b:Nat):j4 c (a|||b)=j4 c a|||j4 c b:=by apply ao;intro j;simp only[R4,an]
lemma cI (c:W (Nat×Nat)) (a b:Nat):j4 c (a^^^b)=j4 c a^^^j4 c b:=by apply ao;intro j;simp only[R4,aq]
lemma bW (c:W (Nat×Nat)):j4 c 0=0:=by apply ao;intro j;simp[R4]
lemma Oa (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):h8 (d6 m) (e5 m) g k nu s->h8 (d6 (j4 i m)) (e5 (j4 i m)) (j4 i g) k nu (s.image (j4 i)):=by
 let f:=j4 i;have t:Function.Injective f:=cH i;have z0:f 0=0:=bW i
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
      . exact aN.mpr (inl (cG i a b))
      . rcases bb.mp h with rfl;exact aN.mpr (inr (bb.mpr (cR i a b)))
    . simpa only[BS] using p nu _ n
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,ba.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bb.mp c with rfl;exact bb.mpr (cI i m a)
    . simpa only[BS] using p (nu - 1) _ n
def g3 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def m2 (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ h8 (d6 M) (e5 M) (e9&&&M) k 1 (g3 M A)
def E1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E1 xs (am/2) else E1 xs (am/2)
def N (am:ℕ):W ℕ:=E1 d5 am
lemma cJ {M k:ℕ} (h:m2 M d5 k):Ac M k:=h
lemma Fn (L:W ℕ):∀ (d a:ℕ),a ∈ E1 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[E1] at c
 | cons x xs e =>
  intro d a c;simp only[E1] at c;split_ifs at c
  . rcases aw.mp c with rfl | f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
def O (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ g3 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ i9 (d6 M) (e5 M) (e9&&&M) 1 0 zs S
lemma Nn {M K:ℕ} {A:W ℕ} (h:O M A K []):m2 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=Oy g;exact h e S d i (fun _ f=>nomatch f) c
lemma dE (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=true) (h1:O M s K e) (z:O M A K (w::e)):O M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aw.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[g3,ba,au,ar] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def A7 (M:ℕ) (d:W ℕ) (l:W H):aa:=d.all (fun r=>(l.map H.tt).contains (land r M))
def i4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=n3 M d (AF f6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r4 raw []).map (P9 e f)
def z5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (I5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def p8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g8 e.length) &&
 beq i (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma cW (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W H) (A:W ℕ):z5 M c f i g h K e d A=(p8 M c f i g h K e&&decide (d.map H.tt).Nodup&&d.all (I5 M (n3 M c (AF f6)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map H.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Pq:∀ (d c:W ℕ) (y:ℕ),y ∈ r4 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[r4]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=true
  . have g:x ∈ c:=bl.mp e;rw[r4,ite_eq_left e,f,aw];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[r4,ite_eq_right e,f,aw,aw];tauto
lemma cX:∀ (d c:W ℕ),c.Nodup->(r4 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[r4];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=true
  . rw[r4,ite_eq_left e];exact f c h
  . rw[r4,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma iF (c d:W (ℕ×ℕ)) (w:ℕ):(P9 c d w).tt=w:=rfl
lemma eP (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (P9 c d)).map H.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bq,e,iF]
lemma Qb (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(i4 M c d A).map H.tt=r4 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 eP _ _ _
lemma eN {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=false) (f:beq y M=false):I5 M c d (P9 c d y)=true:=by unfold I5 P9;simp only[e,g,f,ah,CF,CC]
lemma Qa {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:H} (e:w ∈ i4 M c d A):∃ x ∈ A,w=P9 (n3 M c (AF f6)) d (land x M)/\beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[i4,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Pq _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bs,ar,af,
  cc] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Fe {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:p8 M c e i f g K d=true):z5 M c e i f g K d (i4 M c d A) A=true:=by
 rw[cW,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Qb];exact cX _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Qa l;exact eN (by rw[f7,f7,be,ce]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((i4 M c d A).map H.tt).contains (land x M))=true
   rw[Qb];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Pq _ _ _).mpr;left;simp only[bs,ar,af,cc];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Qa l;exact bl.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=eX d c
lemma bB {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:m2 M A d):m2 M A e :=
 fun f=>h (L9 f c (le_refl 1))
lemma bX {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:O M A K c):O M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma aQ {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:m2 M A K):O M A K d:=by intro zs S e f _ c;exact h (R6 (L9 (Nx (j7 c)) e (le_refl 1)) f)
lemma Po {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:z5 M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset):O M A K k0:=by
 unfold z5 at h2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=n3 M c (AF f6)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=R8 M c (AF f6)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (c&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=e9&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr BC
 have b0:(l.map H.tt).Nodup:=by
  have r2:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt BC;exact zc.sublist r2
 have i:∀ w ∈ l,c9 M g d w:=fun w hw =>
  M3 (zb w (bs.mp hw).1)
 have e4:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[g3,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset:=e4 ▸ o0;have htr':=j7 hpor'
 have h3:l.length<=K+1:=by
  have:=l9 htr';rw[br b0,bt] at this;omega
 have t2:=L1 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=H9 i (by omega)
 have b1:=k7 d.length (i1 K d) (e8 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:l7 (fun M'=>g3 M' A) d K 1 (o - e8 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,g3 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have f4:(o - e8 l)&&&m=m:=by
  rw[l2];exact H3 (avM_fn:=fun M'=>g3 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H1 v i htr';rw[hl,z6] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < f6,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < f6,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Z4,M5,AZ,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact BH s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:o6 k1 m o K l=true:=by
  unfold o6;simp only[zi,ah,ai,af,ble_eq,beq_eq,f7];refine ⟨⟨⟨h3,f4⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact H1 v i htr'
    . simp only[ag];exact H0 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Y9 v b0 i htr' t h
    . rfl
 have k2:A7 M k0 l=true:=by
  simp only[A7,bk,f7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma bJ {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W H} {A:W ℕ} (h4:z5 M c b1 e1 m g K d e A=true) (hL:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (k2:o6 e1 m g K e=true->!d4 M c b1 e1 m K true 0 (sub g (e8 e)) e=true):O M A K A:=by
 unfold z5 at h4
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have f4:c≠M:=fun he=>by simp[he] at m1
 let r:=n3 M c (AF f6)
 have o:∀ pq ∈ r,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=R8 M c (AF f6)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (c&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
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
 have j:∀ w ∈ e,c9 M r d w:=fun w hw=>M3 (zc w hw)
 have p1:(e.map H.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[g3,ba,au,ar] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ar.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':i9 (d6 M) (e5 M) c 1 0 zs (e.map H.tt).toFinset:=p1 ▸ l3;have htr':=j7 hpor'
 have k0:e.length<=K+1:=by
  have:=l9 htr';rw[br k,bt] at this;omega
 have r1:=L1 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=H9 j (by omega)
 have b0:=k7 d.length (i1 K d) (e8 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cn,co f];exact bu f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:l7 (fun v2=>g3 v2 A) d K 1 (g - e8 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cn,co f];exact bu f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,g3 (d.getD i (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ar.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,be,bf M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - e8 e)&&&m=m:=by
  rw[d1];exact H3 (avM_fn:=fun v2=>g3 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=H1 o j htr';rw[hl,z6] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < f6,M.testBit b=true/\c.testBit b=true:=by
      by_contra zb;push Not at zb;apply t2;apply ao;intro b;rw[ch];by_cases k1:b < f6
      . by_cases a1:M.testBit b=true
        . exact cw.mpr (zb b k1 a1)
        . have p0:M.testBit b=false:=cw.mpr a1;rw[s,al,p0,bh]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,w4] at this;simp[k1] at this;exact this
        rw[s,al,a1,bh]
     have u3:∃ b < f6,M.testBit b=true/\c.testBit b=false:=by
      by_contra zb;push Not at zb;apply f4;apply ao;intro b;by_cases k1:b < f6
      . by_cases a1:M.testBit b=true
        . have x3:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=false:=cw.mpr a1;rw[s,al,p0,bh]
      . have a1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,w4] at this;simp[k1] at this;exact this
        rw[s,al,a1,bh]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Z4,M5,AZ,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact BH v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:o6 e1 m g K e=true:=by
  unfold o6;simp only[zd,ah,ai,af,ble_eq,beq_eq,f7];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ah];exact H1 o j htr'
    . simp only[ag];exact H0 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Y9 o k j htr' y h
    . rfl
 have h1:=Ey (avM_fn:=fun v2=>g3 v2 A) t2 f4 o t K true 0
  (g - e8 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !d4 M c b1 e1 m K true 0 (g - e8 e) e=true at h2;rw[h1] at h2;exact BM h2
lemma bA {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:p8 M c e i f g K d=true) (l:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (h:([⟨0,sub g (e8 (i4 M c d A)),i4 M c d A⟩]:W g1).all (fun s=>!d4 M c e i f K true s.ls s.pz s.ws)=true):O M A K A :=
 bJ (Fe j) l (fun _=>by simpa using h)
lemma bM {K m:ℕ} (d:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (h:O b6 (N m) K (N m)) (g:W ℕ) (l:g.length<=K):¬ i9 (d6 b6) (e5 b6) e9 1 0 g (N m).toFinset:=by
 have c {x:ℕ} (e:x ∈ N m):x&&&b6=x/\x≠0/\x≠b6:=by
  have f:=bk.mp d x (Fn d5 m x e);simpa[af,f7,and_assoc] using f
 have j:e9&&&b6=e9:=Fb.2.2;rw[<- j];apply h g (N m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact ba.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
lemma Nk {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:m2 M A d):m2 M A e:=bB c h
lemma C0 {M k:ℕ} (h:m2 M d5 k):Ac M k:=h
lemma q28 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=true) (g:O M d K c) (f:O M A K (w::c)):O M A K c:=dE w e g f
lemma q27 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=true) (h:O M A K c):O M A K d:=bX e h
lemma e6 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:m2 M A K):O M A K c:=aQ c h
lemma h9 {M K:ℕ} {A:W ℕ} (h:O M A K []):m2 M A K:=Nn h
def Ao (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Nq {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Ao M A<->x ∈ g3 M A:=by
 simp only[Ao,g3,bs,ar,ba,au,
  af,cc,f7]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cw.mpr (fun h=>e (beq_eq.mp h)),cw.mpr (fun h=>d (beq_eq.mp h))⟩
lemma Fc:∀ (c:W ℕ) (m:ℕ),c.Nodup->(E1 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[az] at e
  unfold E1
  split_ifs
  . rw[az]
    exact ⟨fun d=>e.1 (Fn c (m/2) x d),Fc c (m/2) e.2⟩
  . exact Fc c (m/2) e.2
def Ew (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub b6) M_sub&&!beq (land e9 M_sub) 0&&!beq (land e9 M_sub) M_sub&&ble K ((A.filter (fun u=>f3 M_sub u)).length+K_sub)
lemma aP {M_sub K_sub K m:ℕ} (s:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (c3:d5.Nodup) (c:Ew M_sub K_sub K (N m)=true) (hL:m2 M_sub (N m) K_sub):O b6 (N m) K (N m):=by
 unfold Ew at c;simp only[af,cc,beq_eq,ble_eq,f7] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:e9&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:e9&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:e9&&&b6=e9:=Fb.2.2
 have e {x:ℕ} (hx:x ∈ N m):x&&&b6=x/\x≠0/\x≠b6:=by
  have hp:=bk.mp s x (Fn d5 m x hx);simpa[af,f7,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(N m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[g3,ba,au,ar] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact au.mpr o
  . intro hx;have o:=au.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=j7 l
 have g:∀ t ∈ (N m).toFinset,g7 M_sub (g3 M_sub (N m)) (t&&&M_sub):=by
  intro t p;have o:=au.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=El j c2 c1 zs 1 (N m).toFinset (g3 M_sub (N m)) b2 g;have v:(N m).Nodup:=Fc d5 m c3
 have f:((N m).toFinset.filter (fun w=>f3 M_sub w=true)) =
   ((N m).filter (fun w=>f3 M_sub w)).toFinset:=by
  ext x;simp
 have y:((N m).toFinset.filter (fun w=>f3 M_sub w=true)).card =
   ((N m).filter (fun w=>f3 M_sub w)).length:=by
  rw[f,br (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (L9 d1 d (le_refl 1))
def M4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W g1
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g1) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g1) [] [⟨0,pz,l⟩]
      (AA
       (AA true (h7 e l) (beq len K))
       (beq (a8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AG (motive:=fun _=>W g1) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g1)
       (AA (motive:=fun _=>W g1) []
        (M4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g1) []
       (Y2 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g1) []
         (Y2 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g1) []
           (M4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def k8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W g1:=M4 h e K g M d (N2 true d) 0 f 0 []
lemma eI (d c:W H):e8 (d++c)=e8 d+e8 c:=by
 induction d with
 | nil=>simp[e8]
 | cons w e ih=>change w.c+e8 (e++c)=(w.c+e8 e)+e8 c;omega
lemma Em {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W H} (f:∀ w ∈ g,c9 M c e w) (r:ℕ) (j:c.length<=r):(a8 d g).testBit r=false:=by
 rw[j3];simp only[BG];intro w h;have i:=Qe (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=true);rw[(f w h).hs0,al,i,bh];decide
 . change ¬ (w.s1.testBit r=true);rw[i];decide
lemma Ny {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W H} (f:∀ w ∈ g,c9 M c e w) (h:a8 false g=2^c.length - 1):a8 true g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,j3,bp] at o;obtain ⟨w,j,d⟩:=o;rw[j3,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=true at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Em f r i,ap];simp[l]
lemma No {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W H} (i:p.Sublist f) (h:∀ w ∈ l,c9 M c d w) (g:∀ w ∈ f,c9 M c d w) (e:a8 true (l++p)=2^c.length - 1):lor (a8 true l) (a8 true f)=2^c.length - 1:=by
 apply ao;intro r;change ((a8 true l)|||(a8 true f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,v9,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[j3,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(a8 true f).testBit r=true:=by
      rw[j3,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Em h r j,Em g r j,ap];simp[q]
lemma bT {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W H} (m:∀ w ∈ p,c9 M l c w) (s:∀ w ∈ q,c9 M l c w) (v:(p++q).length<=K+1) (hg:(i1 K c - e8 (p++q))&&&g8 c.length=g8 c.length):(i1 K c - e8 p)&&&g8 c.length=g8 c.length:=by
 have y:=L1 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,c9 M l c w:=fun w hw=>by
  rcases bg.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=H9 o (by omega);have i:=H9 m (by simp at v;omega)
 have h:=k7 c.length (i1 K c) (e8 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=k7 c.length (i1 K c) (e8 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[y6 c.length _ h.1] at hg;rw[y6 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:g5 p e<=g5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[g5]
  | cons w ws ih=>simp only[cb,g5];exact Nat.add_le_add_left ih _
 omega
lemma Ek {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W H),l2.Sublist s->((c.reverse++s).map H.tt).Nodup->(∀ w ∈ c.reverse++s,c9 M d lanes w)->A7 M c3 (c.reverse++l2)=true->o6 (2^d.length - 1) (g8 lanes.length) (i1 K lanes) K (c.reverse++l2)=true->(⟨0,i1 K lanes - e8 (c.reverse++l2),c.reverse++l2⟩:g1) ∈ M4 (2^d.length - 1) (g8 lanes.length) K c3 M s (N2 true s) c.length (i1 K lanes - e8 c.reverse) (a8 true c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold o6 at v;simp only[af,cc,ble_eq,beq_eq,f7] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=true:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:a8 true c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ny t l
  unfold M4
  have h0:(!c.isEmpty&&beq (a8 true c.reverse) (2^d.length - 1))=true:=by
   simp[c1,l1]
  have e4:AA
    (AA true (h7 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (a8 false c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=true:=by
   cases h1:c.length.beq (K+1)
   . simp only[k5];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,i1 K lanes - e8 c.reverse,c.reverse⟩:g1) ∈
   AA (motive:=fun _=>W g1) [] [⟨0,i1 K lanes - e8 c.reverse,c.reverse⟩]
    (AA
     (AA true (h7 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (a8 false c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,c9 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:c9 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,c9 M d lanes x:=fun x hx=>t x (BJ _ (ca _ hx))
  have k1:∀ x ∈ c.reverse++l2,c9 M d lanes x:=fun x hx=>by
   rcases bg.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold o6 at h;simp only[af,cc,ble_eq,beq_eq,f7] at h
  have m:a8 true (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ny k1 l
  rw[eF true (w::s)];unfold M4;simp only[bg];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=false:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bq,az] at h4;rw[AL,bg] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map H.tt hsub').subset c2)
   have j:lor (a8 true c.reverse) (a8 true s)=2^d.length - 1 :=
    No hsub' g i m
   simp only[a1,j,CF]
   have hnd':((c.reverse++s).map H.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map H.tt)
   have hwf':∀ x ∈ c.reverse++s,c9 M d lanes x:=fun x hx=>by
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
   have d3:e8 (w::c).reverse=e8 c.reverse+w.c:=by
    rw[ay,eI];change e8 c.reverse+(w.c+0)=_;omega
   have e2:sub (i1 K lanes - e8 c.reverse) w.c =
     i1 K lanes - e8 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,c9 M d lanes x:=fun x hx=>by
    rw[ay,bg,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,c9 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(i1 K lanes - e8 (w::c).reverse)&&&g8 lanes.length =
     g8 lanes.length:=by
    apply bT o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (a8 true c.reverse) w.s1=a8 true (w::c).reverse:=by
    rw[ay,v9];change (a8 true c.reverse)|||w.s1=(a8 true c.reverse)|||(w.s1|||0);simp
   have j:lor (a8 true (w::c).reverse) (a8 true s)=2^d.length - 1:=by
    apply No hsub' o i;rw[q];exact m
   simp only[y,k5,↓reduceIte,Gx,e2,f7,a2,CF,b0,j]
   have hnd':(((w::c).reverse++s).map H.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,c9 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma cS {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W H} {A k2:W ℕ} (b2:z5 M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,m2 p.1 A (p.2 - 1)) (k1:(k8 c2 j f K k2 M m).all (fun s=>!d4 M d a2 c2 j K true s.ls s.pz s.ws)=true):O M A K k2:=by
 have m1:=b2;unfold z5 at b2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=n3 M d (AF f6)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=R8 M d (AF f6)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (d&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=e9&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,c9 M a1 c w:=fun w hw=>M3 (x w hw);apply Po m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - e8 l,l⟩:g1) ∈ k8 c2 j f K k2 M m:=by
  unfold k8;rw[d3,r,t]
  have h1:=Ek p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[e8,a8] using h1
 have c3:∀ w ∈ l,c9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map H.tt).Nodup:=k.sublist (i.map H.tt);have htr':=j7 d2
 have p1:l.length<=K+1:=by
  have:=l9 htr';rw[br e1,bt] at this;omega
 have o0:=L1 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=H9 c3 (by omega)
 have z:=k7 c.length (i1 K c) (e8 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:l7 (fun t2=>g3 t2 A) c K 1 (f - e8 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have f4:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,g3 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,f4.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun t2=>g3 t2 A) s0 r2 h3 o K true 0
  (f - e8 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - e8 l,l⟩ c1;change !d4 M d a2 c2 j K true 0 (f - e8 l) l=true at h2;rw[h1] at h2;exact BM h2
lemma Z3 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:p8 M c f i e g K d=true) (m:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (h:(k8 i e g K j M (i4 M c d A)).all (fun s=>!d4 M c f i e K true s.ls s.pz s.ws)=true):O M A K j :=
 cS (Fe l) m h
lemma On {M c f j e g K:ℕ} {d:W (ℕ×ℕ)} {A l:W ℕ} {i:W H} (q:i=i4 M c d A) (m:p8 M c f j e g K d=true) (o:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (h:(k8 j e g K l M i).all (fun s=>!d4 M c f j e K true s.ls s.pz s.ws)=true):O M A K l:=by subst q;exact Z3 m o h
abbrev Ar (cell target ngoal m60 guard k:ℕ) (s:g1):aa :=
 !d4 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Al (cell target ngoal m60 guard k:ℕ) (q:aa×g1):aa :=
 !d4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
lemma eB {K v t:ℕ} {g:W ℕ} (b0:p8 b6 e9 t v 0 0 K []=true) (y:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (a2:(k8 v 0 0 K [] b6 (i4 b6 e9 [] d5)).all (fun s=>g.any (fun m=>s.ws.map H.tt==N m))=true) (a1:∀ m ∈ g,O b6 (N m) K (N m)):Ac b6 K:=by
 have c:=Fe (A:=d5) b0;have a0:=c;unfold z5 at c
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=n3 b6 e9 (AF f6)
 have i:∀ w ∈ i4 b6 e9 [] d5,c9 b6 r [] w :=
  fun w hw=>M3 (k w hw)
 apply cJ;apply Nn;apply Po a0 g6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bs.mp hl;have p:l.Sublist (i4 b6 e9 [] d5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - e8 l,l⟩:g1) ∈
   k8 v 0 0 K [] b6 (i4 b6 e9 [] d5):=by
  unfold k8
  have h1:=Ek (lanes:=[]) b1 (fun _ h=>by cases h)
   (i4 b6 e9 [] d5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g8,i1] using z)
  rw[q];simpa[e8,a8,g8,i1] using h1
 have h:=bk.mp a2 ⟨0,0 - e8 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact bM y (a1 m hm) zs hz hp
lemma Pa:d5.all (fun x=>(Nat.land x b6==x)&&(x != 0)&&(x != b6))=true:=by decide +kernel
lemma dB:d5.Nodup:=by decide +kernel
def c5 (Q M:Nat) (A:W Nat) (k:Nat):=¬ h8 (d6 M) (e5 M) (Q&&&M) k 1 (g3 M A)
def I4 (Q:Nat) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (I5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Qn (Q:Nat) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ g3 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ i9 (d6 M) (e5 M) (Q&&&M) 1 0 zs S
lemma dI {Q:Nat} {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:I4 Q M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,c5 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset):Qn Q M A K k0:=by
 unfold I4 at h2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=n3 M c (AF f6)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=R8 M c (AF f6)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (c&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=Q&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr BC
 have b0:(l.map H.tt).Nodup:=by
  have r2:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt BC;exact zc.sublist r2
 have i:∀ w ∈ l,c9 M g d w:=fun w hw =>
  M3 (zb w (bs.mp hw).1)
 have e4:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[g3,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset:=e4 ▸ o0;have htr':=j7 hpor'
 have h3:l.length<=K+1:=by
  have:=l9 htr';rw[br b0,bt] at this;omega
 have t2:=L1 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=H9 i (by omega)
 have b1:=k7 d.length (i1 K d) (e8 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:l7 (fun M'=>g3 M' A) d K 1 (o - e8 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,g3 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have f4:(o - e8 l)&&&m=m:=by
  rw[l2];exact H3 (avM_fn:=fun M'=>g3 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H1 v i htr';rw[hl,z6] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < f6,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < f6,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Z4,M5,AZ,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact BH s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:o6 k1 m o K l=true:=by
  unfold o6;simp only[zi,ah,ai,af,ble_eq,beq_eq,f7];refine ⟨⟨⟨h3,f4⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact H1 v i htr'
    . simp only[ag];exact H0 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Y9 v b0 i htr' t h
    . rfl
 have k2:A7 M k0 l=true:=by
  simp only[A7,bk,f7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma gK {Q:Nat} {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W H} {A k2:W ℕ} (b2:I4 Q M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,c5 Q p.1 A (p.2 - 1)) (k1:(k8 c2 j f K k2 M m).all (fun s=>!d4 M d a2 c2 j K true s.ls s.pz s.ws)=true):Qn Q M A K k2:=by
 have m1:=b2;unfold I4 at b2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=n3 M d (AF f6)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=R8 M d (AF f6)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (d&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,c9 M a1 c w:=fun w hw=>M3 (x w hw);apply dI m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - e8 l,l⟩:g1) ∈ k8 c2 j f K k2 M m:=by
  unfold k8;rw[d3,r,t]
  have h1:=Ek p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[e8,a8] using h1
 have c3:∀ w ∈ l,c9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map H.tt).Nodup:=k.sublist (i.map H.tt);have htr':=j7 d2
 have p1:l.length<=K+1:=by
  have:=l9 htr';rw[br e1,bt] at this;omega
 have o0:=L1 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=H9 c3 (by omega)
 have z:=k7 c.length (i1 K c) (e8 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:l7 (fun t2=>g3 t2 A) c K 1 (f - e8 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have f4:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,g3 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,f4.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun t2=>g3 t2 A) s0 r2 h3 o K true 0
  (f - e8 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - e8 l,l⟩ c1;change !d4 M d a2 c2 j K true 0 (f - e8 l) l=true at h2;rw[h1] at h2;exact BM h2
lemma Qp {M T ng d gd bi k:Nat} {A:W Nat} {ds:W (Nat×Nat)}
 (h:I4 T M T ng d gd bi k ds (i4 M T ds A) A=true)
 (hs:∀ p ∈ ds,c5 T p.1 A (p.2-1))
 (hd:(k8 d gd bi k [] M (i4 M T ds A)).all
 (fun s=>!d4 M T ng d gd k true s.ls s.pz s.ws)=true):c5 T M A k:=by
 have e:=gK h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=Oy hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
lemma eV {M E z:Nat} {A:ab Nat}
  (sub:M&&&E=M) (b:aa)
  (h:An (d6 M) (e5 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\An (d6 E) (e5 E) b (A.image f) w:=by
 have nonflat (w:Nat) (hw:w&&&M=z) (hz:z≠0/\z≠M):w≠0/\w≠E:=by
  constructor
  . rintro rfl;simp at hw;exact hz.1 hw.symm
  . rintro rfl;rw[bf,sub] at hw;exact hz.2 hw.symm
 cases b with
 | false =>
  obtain ⟨x,y,i,rfl,g⟩:=h;have d:=agree x (by simp);have e:=agree y (by simp);have ne:f x≠f y:=by intro eq;rw[eq,e] at d;exact i d.symm
  have hp:=ba.mp g;rcases aN.mp hp.1 with h0 | h1
  . have eq:(f x&&&f y)&&&M=z:=by rw[y9,d,e,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw[D7,d,e,bb.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
 | true =>
  obtain ⟨x,rfl,hx⟩:=h;have hz:=ba.mp hx;have eq:(E^^^f x)&&&M=z:=by rw[L8 sub,agree x (by simp),bb.mp hz.1]
  exact ⟨_,eq,f x,by simp,ba.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Qd {M E z:Nat} {S S':ab Nat} {b:aa}
  (sub:M&&&E=M) (h:m5 (d6 M) (e5 M) b S z S')
  (f:Nat->Nat) (agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat) (g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   m5 (d6 E) (e5 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h;have ra:r ⊆ S:=by rw[eq];exact cj
 obtain ⟨w,split,hw⟩:=eV sub b hg f (fun x hx=>agree x (eq ▸ bo _ hx))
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
 . rw[BS,gz,Finset.image_congr gr]
lemma eK {M E d:Nat} (sub:M&&&E=M) (zs:W Nat) :
  ∀ nu (S:ab Nat) (f:Nat->Nat),
   f9 (d6 M) (e5 M) d nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=d/\vs.length=zs.length/\f9 (d6 E) (e5 E) y nu vs (S.image f):=by
 induction zs with
 | nil =>
  intro nu S f tr ok;change S={d} at tr;subst S;exact ⟨f d,[],ok d (by simp),rfl,by simp[f9]⟩
 | cons z zs ih =>
  intro nu S f tr ok;obtain ⟨S',hb | ⟨hn,hu,h⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Qd sub hb.1 f ok;obtain ⟨y,vs,hy,e,out⟩:=ih nu S' g hb.2 agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Qd sub hu f ok;obtain ⟨y,vs,hy,e,out⟩:=ih (nu-1) S' g h agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inr ⟨hn,step,out⟩⟩
def x7 (d:Nat):Nat:=2^(36+d)-1
def C8 (j:Nat):Nat:=e9+68719476736*j
lemma eU (d y:Nat) (hy:y&&&b6=e9) :
  ∃ j<2^d,y&&&x7 d=C8 j:=by
 change y&&&(2^36-1)=e9 at hy;rw[AO] at hy;change y % 68719476736=e9 at hy;unfold x7 C8;rw[AO,Nat.pow_add];change ∃ j<2^d,y%(68719476736*2^d)=e9+68719476736*j;have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:y%(68719476736*2^d)<68719476736*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (68719476736*2^d);refine ⟨z/68719476736,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<68719476736)).2 (cg 68719476736 (2^d) ▸ hb)
 . have h:z%68719476736=e9:=hm.trans hy;rw[<- h];exact (Nat.mod_add_div z 68719476736).symm
def Ai (d j K:Nat) (U':W Nat):Prop :=
 ∀ y zs,y&&&x7 d=C8 j->zs.length<=K ->
  ¬f9 (d6 (x7 d)) (e5 (x7 d)) y 1 zs U'.toFinset
def Gd (d j K m k:Nat) (U':W Nat):aa :=
 (m&&&x7 d==m)&&(C8 j&&&m != 0)&&(C8 j&&&m != m) &&
 decide (K<=k+(U'.toFinset.filter (fun w=>f3 m w=true)).card)
lemma dJ {d j K m k:Nat} {U':W Nat}
  (ok:Gd d j K m k U'=true) (h:c5 (C8 j) m U' k) :
  Ai d j K U':=by
 simp only[Gd,af,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok;obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok;intro y zs hy hl tr;have hp:y&&&m=C8 j&&&m:=by rw[<-hy,be,bf (x7 d),sub]
 have inv:∀ x ∈ U'.toFinset,g7 m (g3 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact inl h0
  by_cases h1:x&&&m=m
  . exact inr (inl h1)
  exact inr (inr (ba.mpr
   ⟨au.mpr (ar.mpr ⟨x,au.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=El sub (by rw[hp];exact hn) (by rw[hp];exact hf) zs 1 _ _ tr inv;rw[hp] at proof;exact h (L9 proof (by omega) (le_refl 1))
abbrev Ge:=Nat×Nat×Nat
def eL (d K:Nat) (U':W Nat) (b:Ge):aa :=
 (b.1&&&x7 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K <= b.2.2+(U'.toFinset.filter (fun w=>f3 b.1 w=true)).card)
def Qc (d K:Nat) (U':W Nat) (L:W Ge):aa :=
 L.all (eL d K U') &&
  (AF (2^d)).all (fun j=>L.any (fun b=>C8 j&&&b.1==b.2.1))
lemma v7 {d K:Nat} {U':W Nat} {L:W Ge}
  (ok:Qc d K U' L=true)
  (proofs:∀ b ∈ L,c5 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AF (2^d),Ai d j K U':=by
 simp only[Qc,af,bk,bp,beq_iff_eq] at ok;intro j hj;obtain ⟨b,hb,eq⟩:=ok.2 j hj;apply dJ (m:=b.1) (k:=b.2.2)
 . unfold Gd;rw[eq];exact ok.1 b hb
 . have masked:b.2.1&&&b.1=C8 j&&&b.1:=by rw[<- eq,be,ce]
   simpa only[c5,masked] using proofs b hb
lemma dZ (a d K:Nat) (U':W Nat) (f:Nat->Nat)
  (sub:b6&&&x7 d=b6)
  (ok:(N a).all (fun w=>f (w&&&b6)&&&b6==w&&&b6)=true)
  (eq:(g3 b6 (N a)).image f=U'.toFinset)
  (all:∀ j ∈ AF (2^d),Ai d j K U'):O b6 (N a) K (N a):=by
 intro zs S hl hs e tr
 have es:S=g3 b6 (N a):=by
  apply Finset.Subset.antisymm hs;intro x hx;simp only[g3,ba,au,ar] at hx;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx;exact e w hw
 have agree:∀ x ∈ S,f x&&&b6=x:=by
  intro x hx;have vv:=hs hx;simp only[g3,ba,au,ar] at vv;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv;exact beq_iff_eq.mp (bk.mp ok w hw)
 have h:=j7 tr;rw[Fb.2.2] at h;obtain ⟨y,vs,hy,hv,tr'⟩:=eK sub zs 1 S f h agree;obtain ⟨j,hj,out⟩:=eU d y hy;rw[es,eq] at tr';exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
def Gm:Nat->Nat->W (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Gm n (p/4096)
def At (code M M' T T':Nat) (A A':W Nat):aa :=
 let f:=j4 (Gm 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (Ao M A).all (fun w=>(Ao M' A').contains (f w))
lemma q24 (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
  (ok:At code M M' T T' A A'=true)
  (h:c5 T' M' A' k):c5 T M A k:=by
 unfold At at ok;dsimp only at ok;simp only[af,beq_iff_eq,bk,bl] at ok;obtain ⟨⟨hm,ht⟩,coverage⟩:=ok;intro b;have on:=Oa (Gm 64 code) M (T&&&M) k 1 (g3 M A) b;rw[hm,ht] at on;apply h;apply R6 on;intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Nq.mp (coverage x (Nq.mpr hx))
lemma F (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
 (p:c5 T' M' A' k) (ok:At code M M' T T' A A'=true:=by decide +kernel):c5 T M A k:=q24 code ok p
lemma c8 {M T k:Nat} {A:W Nat} (d:Nat)
 (h:I4 T M T (M^^^T) d 0 0 k [] (i4 M T [] A) A=true:=by decide +kernel)
 (hd:(k8 d 0 0 k [] M (i4 M T [] A)).all
 (fun s=>!d4 M T (M^^^T) d 0 k true s.ls s.pz s.ws)=true:=by decide +kernel):c5 T M A k :=
 Qp h g6 hd
lemma a7 {M T k:Nat} {A:W Nat} {ds:W (Nat×Nat)} (d gd bi:Nat)
 (hs:∀ p ∈ ds,c5 T p.1 A (p.2-1))
 (h:I4 T M T (M^^^T) d gd bi k ds (i4 M T ds A) A=true:=by decide +kernel)
 (hd:(k8 d gd bi k [] M (i4 M T ds A)).all
 (fun s=>!d4 M T (M^^^T) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel):c5 T M A k :=
 Qp h hs hd
lemma x6 (a d K:Nat) (U':W Nat) (f:Nat->Nat)
 (all:∀ j ∈ AF (2^d),Ai d j K U')
 (sub:b6&&&x7 d=b6:=by decide +kernel)
 (ok:(N a).all (fun w=>f (w&&&b6)&&&b6==w&&&b6)=true:=by decide +kernel)
 (eq:(g3 b6 (N a)).image f=U'.toFinset:=by decide +kernel):O b6 (N a) K (N a) :=
 dZ a d K U' f sub ok eq all
lemma K5:c5 342 511 [7,56,73,146] 6:=c8 0xfffff
lemma C1:c5 358 511 [7,56,73,146] 5:=c8 0xfffff
lemma Zt:c5 340 511 [7,56,73,146] 5:=c8 0xfffff
lemma K6:c5 485 511 [7,56,73,146] 4:=c8 0x3ffff
lemma q22:c5 356 511 [7,56,73,146] 3:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:c5 46221 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(60942,7),(57582,6),(56784,6),(61152,6),(45243,5),(48048,4)]) 0xffffffffffffffff 34905131040 40341747938 (J (F 0x410820c32442852c63473883c9 K5) (J (F 0x410820c31441851c63473883c9 C1) (J (F 0x1011821c32042852c63073883c9 Zt) (J (F 0x1411821c32442852c63473883c9 Zt) (J (F 0xc31041451c63073483c9 K6) (J (F 0x1012023031442453461c72c83c9 q22) g6))))))
lemma P6:c5 375 511 [7,56,73,146] 5:=c8 0x3fff
lemma Zv:c5 343 511 [7,56,73,146] 4:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q23:c5 46302 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(56589,7),(61152,7),(53469,6),(57582,6),(60942,5),(56784,5)]) 0xfffffffffffffff 34905131040 39268006050 (J (F 0x820c32042852c63073883c9 K5) (J (F 0x1411821c32442852c63473883c9 K5) (J (F 0x1011821c31041c51c63073883c9 P6) (J (F 0x410820c31441851c63473883c9 P6) (J (F 0x410820c32442852c63473883c9 Zv) (J (F 0x1011821c32042852c63073883c9 Zv) g6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P7:c5 47326 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(53469,6),(57582,6),(56589,6),(61152,6),(47883,5),(48048,5)]) 0xfffffffffffffff 34905131040 39268006115 (J (F 0x1011821c31041c51c63073883c9 P6) (J (F 0x410820c31441851c63473883c9 P6) (J (F 0x820c32042852c63073883c9 C1) (J (F 0x1411821c32442852c63473883c9 C1) (J (F 0x410c32442052c63473083c9 K6) (J (F 0x1011421c32042452c63073483c9 K6) g6))))))
lemma Rw:c5 271 511 [7,56,73,146] 5:=c8 0xfffff
lemma Rx:c5 269 511 [7,56,73,146] 5:=c8 0xfffff
lemma Ry:c5 303 511 [7,56,73,146] 4:=c8 0x3ffff
lemma Rz:c5 302 511 [7,56,73,146] 5:=c8 0xfffff
lemma Bj:c5 261 511 [7,56,73,146] 4:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:c5 33213 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(57582,6),(47883,6),(56589,6),(48048,6),(56784,6),(45243,5),(53469,5),(60942,5),(61152,5)]) 0xffffffffffffffff 9150170671482912 10293941988374755 (J (F 0x410820c31441851c63473883c9 Rz) (J (F 0xc32042452c63073483c9 Rx) (J (F 0x820c32042852c63073883c9 Rw) (J (F 0x1011421c32042452c63073483c9 Rw) (J (F 0x1011821c32042852c63073883c9 Rx) (J (F 0x1011421c31041453073483c9 Ry) (J (F 0x820c31041851c63073883c9 Ry) (J (F 0x810c32842452c63873483c9 Bj) (J (F 0x1411821c32442852c63473883c9 Bj) g6)))))))))
lemma N5:c5 102 511 [7,56,73,146] 6:=c8 0xfffff
lemma N6:c5 46 511 [7,56,73,146] 5:=c8 0xfffff
lemma n8:c5 37 511 [7,56,73,146] 4:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E6:c5 350 511 [7,56,73,146] 7:=c8 0x3ffff
lemma Bk:c5 86 511 [7,56,73,146] 6:=c8 0xfffff
lemma Ij:c5 12 511 [7,56,73,146] 4:=c8 0x3fff
lemma Sb:c5 39 511 [7,56,73,146] 3:=c8 0xfffff
lemma Sc:c5 47 511 [7,56,73,146] 2:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ik:c5 2237 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(57582,6),(47883,5),(60942,5),(56784,5),(61152,5),(56589,4),(48048,4),(45243,3),(53469,3)]) 0x7fffffffffffffff 9150170671482912 10865757845080355 (J (F 0x410820c31441851c63473883c9 N6) (J (F 0xc32042452c63073483c9 n8) (J (F 0x810c32842452c63873483c9 n8) (J (F 0x1011821c32042852c63073883c9 n8) (J (F 0x1411821c32442852c63473883c9 n8) (J (F 0x820c32042852c63073883c9 Sb) (J (F 0x1011421c32042452c63073483c9 Sb) (J (F 0x1011421c31041453073483c9 Sc) (J (F 0x820c31041851c63073883c9 Sc) g6)))))))))
lemma Bl:c5 101 511 [7,56,73,146] 5:=c8 0xfffff
lemma T8:c5 103 511 [7,56,73,146] 5:=c8 0xfffff
lemma Bm:c5 111 511 [7,56,73,146] 3:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:c5 6333 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(57582,6),(47883,6),(56589,6),(48048,6),(56784,6),(60942,5),(61152,5),(45243,4),(53469,4)]) 0xffffffffffffffff 9150170671482912 10579815011596515 (J (F 0x410820c31441851c63473883c9 N6) (J (F 0xc32042452c63073483c9 Bl) (J (F 0x820c32042852c63073883c9 T8) (J (F 0x1011421c32042452c63073483c9 T8) (J (F 0x1011821c32042852c63073883c9 Bl) (J (F 0x810c32842452c63873483c9 n8) (J (F 0x1411821c32442852c63473883c9 n8) (J (F 0x1011421c31041453073483c9 Bm) (J (F 0x820c31041851c63073883c9 Bm) g6)))))))))
lemma N7:c5 326 511 [7,56,73,146] 5:=c8 0xfffff
lemma Il:c5 335 511 [7,56,73,146] 3:=c8 0x3ffff
lemma Se:c5 324 511 [7,56,73,146] 3:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nG:c5 45453 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(57582,6),(60942,6),(48048,6),(56784,6),(45243,5),(56589,4),(61152,4)]) 0xffffffffffffffff 2233928386592 2582962387171 (J (F 0x410820c31441851c63473883c9 C1) (J (F 0x410820c32442852c63473883c9 N7) (J (F 0x1012023031442453461c72c83c9 C1) (J (F 0x1012023031842853861c72c83c9 N7) (J (F 0xc31041451c63073483c9 K6) (J (F 0x820c32042852c63073883c9 Il) (J (F 0x1411821c32442852c63473883c9 Se) g6)))))))
lemma Bn:c5 334 511 [7,56,73,146] 6:=c8 0xfffff
lemma Im:c5 366 511 [7,56,73,146] 4:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nH:c5 45454 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(56589,7),(53469,6),(48048,6),(56784,6),(45243,5),(47883,5),(61152,4)]) 0xffffffffffffffff 2233928386592 2581888645346 (J (F 0x820c32042852c63073883c9 Bn) (J (F 0x820c31041851c63073883c9 C1) (J (F 0x1012023031442453461c72c83c9 C1) (J (F 0x1012023031842853861c72c83c9 N7) (J (F 0x410c31441c63473083c9 K6) (J (F 0x2023032042453462072c83c9 Im) (J (F 0x1411821c32442852c63473883c9 Se) g6)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:c5 2476 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(57582,6),(56589,6),(48048,6),(45243,5),(53469,5),(47883,5),(60942,5),(56784,5),(61152,5)]) 0xfffffffffffffff 9150170671482912 10293942005414115 (J (F 0x410820c31441851c63473883c9 N6) (J (F 0x820c32042852c63073883c9 N6) (J (F 0x1011421c32042452c63073483c9 N6) (J (F 0x1411021c31041453473083c9 n8) (J (F 0x810820c31841c63873083c9 n8) (J (F 0x2012422c32042452063073483c9 n8) (J (F 0x810c32842452c63873483c9 n8) (J (F 0x2012822c31041851c63073883c9 n8) (J (F 0x1411821c32442852c63473883c9 n8) g6)))))))))
lemma In:c5 110 511 [7,56,73,146] 5:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:c5 37293 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(48048,7),(57582,6),(56784,6),(45243,5),(60942,5),(61152,5),(56589,4)]) 0xffffffffffffffff 2233928386592 2581888907490 (J (F 0x1011421c32042452c63073483c9 Bn) (J (F 0x410820c31441851c63473883c9 Rz) (J (F 0x1012023031842853861c72c83c9 N7) (J (F 0x1011421c31041453073483c9 Im) (J (F 0x810c32842452c63873483c9 Bj) (J (F 0x1411821c32442852c63473883c9 Bj) (J (F 0x820c32042852c63073883c9 Il) g6)))))))
lemma o7:c5 29 511 [7,56,73,146] 4:=c8 0xfffff
lemma nI:c5 85 511 [7,56,73,146] 5:=c8 0xfffff
lemma nJ:c5 87 511 [7,56,73,146] 4:=c8 0xfffff
lemma E7:c5 14 511 [7,56,73,146] 3:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:c5 854 4095 [15,240,273,546,1092] 8:=c8 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Io:c5 857 65535 [15,240,3840,4369,8738,17476] 8:=c8 0xfffffffffffffff
lemma nL:c5 295 65535 [15,240,3840,4369,8738,17476] 6:=c8 0x7fffffffffffff
lemma j6:c5 11 511 [7,56,73,146] 3:=c8 0x3ffff
lemma E8:c5 15 511 [7,56,73,146] 1:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:c5 4731 65535 [15,240,3840,4369,8738,17476] 8:=c8 0xffffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nM:c5 996117 1048575 [31,992,31744,33825,67650,135300,270600] 11:=a7 (ds:=[(777975,10),(913275,10),(1014750,10),(844825,7),(623219,6),(642067,6),(946204,6),(710304,6),(744128,6),(947072,6),(721622,5),(820025,5),(852826,5),(709653,4)]) 0x7ffffffffffffffffffffffff 9824920946709367261104160 11969325060820689572993121 (J (F 0x811041c51862483092ca38c44d40e3cf4d0 nG) (J (F 0xc12023434842051862c74084892ca3cc48d3ce4d0 nH) (J (F 0xc12023434843451c630744830a2cb40c34d4d0 P7) (J (F 0xc10c21033442853864873c84c9 Bn) (J (F 0x411031841452464073c84c9 C1) (J (F 0x411032c42853864073c84c9 N7) (J (F 0x813024433454863473884c9 P6) (J (F 0x1c13024431442853c62473884c9 N7) (J (F 0x1c13024431842c54062473884c9 C1) (J (F 0x2013424831c43054462473884c9 P6) (J (F 0x811031c41852464474084c9 K6) (J (F 0xc10c21032041452464873c84c9 Im) (J (F 0x2010c24831841854062472484c9 K6) (J (F 0x810821033042853864473c84c9 Il) g6))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:c5 6334 65535 [15,240,3840,4369,8738,17476] 9:=a7 (ds:=[(47883,7),(56589,7),(53469,6),(48048,6),(56784,6),(61152,5)]) 0xffffffffffffffff 34905131040 39251228834 (J (F 0xc32042452c63073483c9 N5) (J (F 0x820c32042852c63073883c9 N5) (J (F 0x820c31041851c63073883c9 In) (J (F 0x1011421c32042452c63073483c9 T8) (J (F 0x1011821c32042852c63073883c9 Bl) (J (F 0x1411821c32442852c63473883c9 n8) g6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nN:c5 7134 65535 [15,240,3840,4369,8738,17476] 8:=c8 0xfffffffffffffff
lemma Sk:c5 119 511 [7,56,73,146] 4:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:c5 504117 1048575 [31,992,31744,33825,67650,135300,270600] 11:=a7 (ds:=[(777975,10),(913275,10),(1014750,10),(980925,9),(852826,7),(878618,7),(623219,6),(918428,6),(642067,6),(743446,6),(844825,6),(710304,6),(820025,5),(946204,5),(642656,5),(744128,5),(688821,4),(709653,4)]) 0x7ffffffffffffffffffffffff 164834820905867543762872899340320 200891180389069931963850045397089 (J (F 0x2821433c41453061c74482892ca44b40c38e40f4d0 Sd) (J (F 0xc12023434844852873c828a2cb40c48d40e4d0 Sj) (J (F 0xc13422034842053061c74483492ca44b40c34d38e40f4d0 Sj) (J (F 0xc12023434843451c630744848944a3cc34d44e4d0 nN) (J (F 0xc12024832041854062484c9 N5) (J (F 0xc13424833442c54062c73884c9 N5) (J (F 0x1423c31441854062484c9 T8) (J (F 0xc12024834841c54461c72484c9 In) (J (F 0x2823c32842c54062c73884c9 Bl) (J (F 0x813024433042c54062c73884c9 T8) (J (F 0xc13424832853c62873884c9 In) (J (F 0x1c13024431442853c62473884c9 N6) (J (F 0x1423c32054862072484c9 Sk) (J (F 0x813024433454863473884c9 Sk) (J (F 0x1412823c31842c54062473884c9 n8) (J (F 0x3011c24432c41854063872484c9 n8) (J (F 0x1423c33c41c54461c72484c9 Bm) (J (F 0x813024434442853c62873884c9 Bm) g6))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bo:c5 889 65535 [15,240,3840,4369,8738,17476] 8:=c8 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bp:c5 856 65535 [15,240,3840,4369,8738,17476] 8:=c8 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nP:c5 14706 1048575 [31,992,31744,33825,67650,135300,270600] 10:=a7 (ds:=[(777975,9),(913275,9),(980925,9),(1014750,9),(623219,5),(852826,5),(918428,5),(709653,5),(844825,5),(878618,5)]) 0xffffffffffffffffffffffff 585610922974906400 677112629688670305 (J (F 0x411042c528630738830928a38b38c40d3ce44f4d0 Io) (J (F 0x410c20c31041852062072482c934a38c40d48e3cf4d0 Bo) (J (F 0xc10c210434528630738828a38b38c48d3ce44f4d0 Bp) (J (F 0x410c21042c534630738830930a38b30c40d48e44f4d0 Bo) (J (F 0x411031841452464073c84c9 o7) (J (F 0x410c21031842052464074884c9 o7) (J (F 0xc10821032041c52464874484c9 Ij) (J (F 0x810821033042853864473c84c9 Ij) (J (F 0xc10c21033442853864873c84c9 Ij) (J (F 0x410c21032c43453864074884c9 o7) g6))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:c5 4715 65535 [15,240,3840,4369,8738,17476] 8:=c8 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nR:c5 81302 1048575 [31,992,31744,33825,67650,135300,270600] 10:=a7 (ds:=[(777975,9),(913275,9),(980925,9),(852826,6),(918428,5),(709653,5),(878618,5),(946204,5),(744128,5),(879424,5)]) 0xfffffffffffffffffffffffff 585610922974906400 677112629689456737 (J (F 0x410821042c530628738828938a30b38c40d44e3cf4d0 Si) (J (F 0x412c21834044053462074882c928a34b3cc40d38e4d0 nQ) (J (F 0x810c210430534628738838938a34b38c44d48e3cf4d0 Bo) (J (F 0x410c21031842052464074884c9 nI) (J (F 0x810c21031c42052464474884c9 o7) (J (F 0x810821033042853864473c84c9 o7) (J (F 0x412c24033454863473884c9 nJ) (J (F 0x810c21033043453864474884c9 o7) (J (F 0x2c11824033041c54463872484c9 o7) (J (F 0x2c11824033442054863872484c9 o7) g6))))))))))
lemma nS:c5 267 511 [7,56,73,146] 6:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ip:c5 1810 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:c5 837 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:c5 2957 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:c5 2477 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:c5 428 65535 [15,240,3840,4369,8738,17476] 8:=c8 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:c5 790 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:c5 2972 4095 [15,240,273,546,1092] 7:=c8 0x7ffffffff
lemma Ir:c5 855 65535 [15,240,3840,4369,8738,17476] 6:=c8 0x7fffffffffffffff
lemma nU:c5 854 65535 [15,240,3840,4369,8738,17476] 6:=c8 0xfffffffffffffff
lemma E9:c5 10 511 [7,56,73,146] 2:=c8 0x3fff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:c5 30291 1048575 [15,240,3840,61440,69905,139810,279620] 9:=a7 (ds:=[(987135,7),(1044735,7),(1048335,7),(1048560,7),(721083,4),(852189,4),(723723,4),(921102,4),(855504,4),(921312,4),(905229,4),(974862,4),(766128,4),(975072,4),(768768,4),(908544,4),(917742,3),(855309,3),(723888,3)]) 0x7ffffffffffffffffffffffff 10549428537975522800823865557780512 12527445131256052147179330927732898 (J (F 0x810822852062472c824928a48d40e44f4d0 nU) (J (F 0x30130210340438538648834930a38b44c3cd40e48f4d0 Ir) (J (F 0x34124344438524628748830934a30b40c3cd44e40f4d0 Ir) (J (F 0x38118228348434524744830934a30b40c3cd44e40f4d0 Ir) (J (F 0xc31041451c64074484c9 j6) (J (F 0x1011024031844054861c74c9 j6) (J (F 0x410c32442052c64474084c9 j6) (J (F 0x2414432844454862c72884c9 j6) (J (F 0x1811021c32842052c64874084c9 j6) (J (F 0x2811824832441454462c74c9 j6) (J (F 0x3013024033844054863c73884c9 j6) (J (F 0x3414433844454863c73884c9 j6) (J (F 0x3011024033441454463c74c9 j6) (J (F 0x3811824833441454463c74c9 j6) (J (F 0x3412424433042054063c72c84c9 j6) (J (F 0x3812824833042054063c72c84c9 j6) (J (F 0x810c31841451c64874484c9 E9) (J (F 0x810820c32842052c64874084c9 E9) (J (F 0x1411021c32442052c64474084c9 E9) g6)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Is:c5 862 65535 [15,240,3840,4369,8738,17476] 7:=c8 0x7fffffffffffffff
lemma Sp:c5 317 65535 [15,240,3840,4369,8738,17476] 6:=c8 0xfffffffffffffff
lemma Sq:c5 363 65535 [15,240,3840,4369,8738,17476] 6:=c8 0xfffffffffffffff
lemma Sr:c5 310 65535 [15,240,3840,4369,8738,17476] 6:=c8 0x7fffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:c5 78151 1048575 [31,992,31744,33825,67650,135300,270600] 9:=a7 (ds:=[(1014750,8),(777975,7),(913275,7),(980925,7),(743446,5),(879424,5),(709653,4),(878618,4),(946204,4),(744128,4),(947072,4),(820025,3),(918428,3),(623219,2),(721622,2),(852826,2)]) 0xffffffffffffffffffffffff 40242876197721568301482641440 49046000567477258509957605537 (J (F 0x2c118340434540620748830930a48b44c38d4d0 Is) (J (F 0x412c21834041853061c74482c928a30b3cc44d38e44f4d0 Sp) (J (F 0x411822c340440520634748834934a3cc40d4d0 Sq) (J (F 0xc10820c310434530628738838a30b38c48d44e3cf4d0 Sr) (J (F 0x412c24034043054463073884c9 o7) (J (F 0x1812c24032043454862473884c9 o7) (J (F 0x810821033042853864473c84c9 j6) (J (F 0x2c14033443454863873484c9 E7) (J (F 0x3010824433443454863873484c9 j6) (J (F 0x2c11824033041c54463872484c9 E7) (J (F 0x3412024833041c54463872484c9 j6) (J (F 0xc10c21032041452464873c84c9 E9) (J (F 0xc10821032041c52464874484c9 E9) (J (F 0x411824031841453c63c72484c9 E8) (J (F 0x411824034041c54461c72484c9 E8) (J (F 0x1814032042054862472084c9 E8) g6))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:c5 143687 1048575 [31,992,31744,33825,67650,135300,270600] 9:=a7 (ds:=[(1014750,8),(777975,7),(913275,7),(980925,7),(721622,5),(947072,5),(623219,4),(852826,4),(918428,4),(744128,4),(879424,4),(844825,3),(878618,3),(709653,2),(743446,2),(946204,2)]) 0xffffffffffffffffffffffff 40242876197721568301482641440 49046000567477258509957605537 (J (F 0x1c108230344420544634748834930a2cb40c4d0 Is) (J (F 0x811c23034441c51862c74083092ca3cc40d3ce4d0 Sp) (J (F 0xc10c31042051862483492ca38c48d40e3cf4d0 Sr) (J (F 0x813021c344444534620748848928a34b3cc44d38e4d0 Sq) (J (F 0x811c24431c41854062484c9 o7) (J (F 0x3011c24433442054863872484c9 o7) (J (F 0x411031841452464073c84c9 j6) (J (F 0x1814032042054862472084c9 j6) (J (F 0x1c10824432042054862472084c9 E7) (J (F 0x1c13024431842c54062473884c9 E7) (J (F 0x2011822433442c53864874084c9 j6) (J (F 0xc10c21033442853864873c84c9 E9) (J (F 0xc11033442c53864874084c9 E9) (J (F 0x813024434442853c62873884c9 E8) (J (F 0x813024433042c54062c73884c9 E8) (J (F 0x3010824433443454863873484c9 E8) g6))))))))))))))))
lemma Ss:c5 318 65535 [15,240,3840,4369,8738,17476] 6:=c8 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:c5 274759 1048575 [31,992,31744,33825,67650,135300,270600] 9:=a7 (ds:=[(1014750,8),(777975,7),(913275,7),(980925,7),(852826,5),(946204,5),(623219,4),(721622,4),(820025,4),(918428,4),(709653,4),(743446,4),(844825,4),(878618,4),(744128,3),(879424,2),(947072,2)]) 0xffffffffffffffffffffffff 2575544076654180371294889052192 3138924386551609324112305596577 (J (F 0xc12023434843451c630744830a2cb40c34d4d0 Is) (J (F 0x410821042c530628738828938a30b38c40d44e3cf4d0 nL) (J (F 0xc12023434842051862c74084892ca3cc48d3ce4d0 Ss) (J (F 0xc13422034842053061c744848928a30b3cc48d38e48f4d0 Ss) (J (F 0x2010c24831841854062472484c9 o7) (J (F 0x3410c24833044854463874884c9 o7) (J (F 0x411031841452464073c84c9 j6) (J (F 0x410821031841c52464074484c9 j6) (J (F 0xc12024831453c63c72484c9 E7) (J (F 0xc12024834841c54461c72484c9 E7) (J (F 0x810821033042853864473c84c9 j6) (J (F 0x811033042c53864474084c9 j6) (J (F 0xc13424832853c62873884c9 E7) (J (F 0xc13424833442c54062c73884c9 E7) (J (F 0x1c11822433042c53864474084c9 E9) (J (F 0x2013424831842c54062473884c9 E8) (J (F 0x3412024833041c54463872484c9 E8) g6)))))))))))))))))
lemma nZ:c5 67586 839068850 [50,3200,204800,33562754,537004064] 6:=c8 0x7ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:c5 67111239 654313959 [39,654311424,16777281,33554562,536872992] 7:=c8 0x7ffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:c5 2214594816 41439881600 [2432,155648,637534208,2181046400,4362092800] 7:=c8 0xffffffff
lemma Sv:c5 2155872262 40812150822 [38,9961472,2148007938,4296015876] 6:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:c5 2281766923 29444124699 [27,452984832,28991029248,2181046274,8724185096,17448370192] 9:=a7 (ds:=[(20719939603,8),(27263078425,8),(419532825,7),(20401172499,7),(29444124672,7)]) 0xfffffffffffffff 545392672 579479649 (J (F 0xc0491083243613a342045964f69170e75f Su) (J (F 0xc0c91083243633a23e142045f61e65d69c Su) (J (F 0x2004409c11415032441851d621 Sv) (J (F 0x2008111414e3244185237a1 Sv) (J (F 0x6012315f1e22902dc31d34544d61e646 nZ) g6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:c5 201328973 754977645 [45,754974720,16777281,134218248,536872992] 7:=c8 0xffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:c5 61739 65535 [4152,8640,19968,585,1170,2340] 9:=a7 (ds:=[(45567,8),(56895,8)]) 0x7fffffffffffffff 2080 2145 (J (F 0x704c08a0c11061041191de21c09329a05430335b3a93c93023055f13083683d8326 oC) (J (F 0x704c0880c11061020d309421825929e11a30336839b3c93053f130b3a9326 oA) g6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i5:c5 146 511 [21,42,67,140] 7:=c8 0x3ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma It:c5 690257984 698784320 [4032,258048,16515072,1090785345,8726282760] 7:=c8 0x7ffffffff
lemma k4:c5 4697669632 30534647808 [114688,30064771072,4362092544,8724185088] 6:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oE:c5 32970 45771 [63,4032,1090785345,2181570690] 6:=F 0x220500dc1011a11cf25b28732335105d35454258d k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:c5 2392256 2929344 [4032,16515072,1090785345,2181570690] 6:=F 0x530c210d18f1e125b2871113632883dd1140d012255c58e544 k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma T9:c5 2392266 2929355 [63,4032,16515072,1090785345,2181570690] 8:=a7 (ds:=[(45771,7),(2929344,7)]) 0x7ffffffff 2080 2145 (J (F 0x0 oE) (J (F 0x0 oF) g6))
lemma Sw:c5 4831838208 39268122624 [16515072,67645734912,4363141380] 4:=c8 0xff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oG:c5 4966105088 47983017984 [258048,67645734912,4363141380,8726282760] 6:=F 0x41445155e5a4716897 k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:c5 536887296 613564416 [258048,16515072,4363141380] 4:=F 0x3a1464 Sw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N8:c5 4968202240 47994552320 [258048,16515072,67645734912,4363141380,8726282760] 8:=a7 (ds:=[(39268122624,5),(47983017984,7),(613564416,5)]) 0xfffffffff 133152 145507 (J (F 0x0 Sw) (J (F 0x0 oG) (J (F 0x0 oH) g6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bq:c5 2359498 11274987 [43,2752,262209,524418,2097672] 7:=c8 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma x8:c5 1809 2047 [7,56,448,585,1170] 8:=c8 0x3fffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I8:c5 402703368 469878556 [28,1792,114688,67125508,134251016] 8:=c8 0xfffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I9:c5 402703360 469878528 [1792,469762048,67125504,134251008] 7:=c8 0xfffff
lemma As:c5 402687104 436315776 [1664,106496,33562752,134251008] 6:=c8 0xfffff
lemma Gy:c5 402703360 469878528 [1792,114688,67125504,134251008] 6:=c8 0xfffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:c5 402703488 503441280 [1920,122880,33562752,67125504,134251008] 8:=a7 (ds:=[(436315776,7),(469878528,7)]) 0xfffffffff 2080 2145 (J (F 0x0 As) (J (F 0x0 Gy) g6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A6:c5 482 1023 [71,184,265,18,548] 7:=c8 0x1ffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:c5 65041 65535 [519,1080,2496,4169,8338,16676] 7:=c8 0x7fffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:c5 1011729 1012223 [4103,8248,16832,65609,131218,262436] 7:=F 0x25a29b2dd30a34b38c3e940d44e48f4d04254674a842c46d4af4f1 Gz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iI:c5 65297 65535 [519,1080,2496,4169,8338,16676] 7:=c8 0xfffffffffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iJ:c5 1030161 1031743 [4103,8248,36352,66057,132114,264228] 7:=F 0x1941d52172472882c930a34b3a83cc40d44e48f41045b41d66546742966c46d4af431651 iI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iK:c5 1038337 1040327 [4103,16832,36352,66113,132226,264452] 7:=F 0x430da11d15b1c92442862c530a36938c3cb40d44f48e4d04254e746842c4ed46f4b14d24d3 Gz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:c5 1042448 1044472 [8248,16832,36352,66120,132240,264480] 7:=F 0x1d05a09b0c31011421891c72462842c532934a38c3cb40f44d48e4d04a54e74284ac4ed42f4714914d2 Gz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:c5 1046545 1048575 [4103,8248,16832,36352,66121,132242,264484] 9:=a7 (ds:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) 0x7ffffffffffffffffffffffff 8521760 8788065 (J (F 0x0 iH) (J (F 0x0 iJ) (J (F 0x0 iK) (J (F 0x0 iL) g6))))
abbrev gA:W Nat:=[63,4032,258048,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:O b6 (N 3063) 14 (N 3063):=x6 3063 0 14 gA (fun w:Nat=>w) (v7 (L:=[(1005567680,179058240,11)]) (by decide +kernel) (J (F 0x1812c22431c42853064473c834940a60b74c6cd64e70f4905d15524d3594 nO) g6))
abbrev gB:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1108237910536,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:O b6 (N 3071) 14 (N 3071):=x6 3071 6 14 gB (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=8726282760 then 1108237910536 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(2804627279104,2753082426368,8),(2873333124352,2203318223872,7),(2817512180992,549764203520,7),(916975609216,350039843840,8),(1332933136384,1178029002752,8),(1332933136384,215956328448,8),(3150372670848,281329271808,9),(1581001060352,1305837842432,8),(1580548077248,68719490624,8),(2542633954432,343606305792,8),(3288885628352,7525368896,10),(1581001060352,1237118365696,8),(2164109871040,153712854592,10)]) (by decide +kernel) (J (F 0x8018c28835045c55862072c82899caa4b x8) (J (F 0x2018022c38c42858869c7a48909 i5) (J (F 0x2c15c2203504285586a479c8909 i5) (J (F 0x3833444051ca80f7d08919db99c91d I8) (J (F 0x78f8508926156d671895ba1c91e321424 N8) (J (F 0x84f790892795316418a1b95c91e961622724 N8) (J (F 0x9814c27c41c590d58e8902919d951a81c21da5f5e08e22e3 oB) (J (F 0x60130294464734898a70d40e9106d3914a16 T9) (J (F 0x30f190952195256a1841b29c91e3611e29a4 N8) (J (F 0x4433444052c91ca5cf4d0591a5b99c91d I8) (J (F 0x2011822c31c42858067878c87c988a50b48c5cd4ce58f9d0951a52993914 nP) (J (F 0x3c13023434046c5606647708a0994a98b90c Sh) (J (F 0x2011822431c42856866076c864970a80b78c84d7ce88f9d0951a12993914 nR) g6))))))))))))))
abbrev gC:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:O b6 (N 3583) 14 (N 3583):=x6 3583 6 14 gC (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(893588079488,824801493504,7),(481036382912,343597396544,7),(893353255808,549755822592,7),(481220931584,206326214656,7),(481220932288,68887261760,8),(3912715210496,2211908158976,8),(3912730935296,1112407015424,8),(1031043871680,1030959936064,9),(3981450415872,12895389184,9),(2542620813952,2199023264256,7),(2543325284992,2474068935168,7),(2680781191872,2680227377728,9),(2025077204864,358629778944,9)]) (by decide +kernel) (J (F 0x1ca1cb9cf99091165c65d I9) (J (F 0x1c11822433443053c6987948909 E6) (J (F 0x1c13422033842453c69879c8909 i5) (J (F 0x6013029436443459866c73c8909 E6) (J (F 0x6016426c43073483ca94d98e910953994916 T9) (J (F 0x8012029c3884285a068c72c8a4984a84b x8) (J (F 0x8015029c38c45c5a46887588a0984a54b x8) (J (F 0x1c164234398418560630794868a38b9cc68d6ce3cf910 P7) (J (F 0x2012c22832445055c65875488098ca88b84c9cda4ea0f910 Sf) (J (F 0x1c13422c34442453c6987a48909 i5) (J (F 0x2c91ca1cba4f99091175b65c65d I9) (J (F 0x1c16423439841856063079482c974a44ba4c74d6ce3cf910 P7) (J (F 0x7c18828038441c528620724834940a38b3cc98da0e9cf910 Sg) g6))))))))))))))
abbrev gD:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:O b6 (N 3967) 14 (N 3967):=x6 3967 6 14 gD (fun w:Nat=>if w=1090785345 then 138529738817 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(893588135936,824801501184,7),(756098794176,206326202944,7),(755914289856,618475303488,7),(893353255808,274877915648,7),(756098839232,68887261760,8),(3631409004544,1105962991616,8),(3367254568064,2199023264768,7),(3367267672064,3298543804416,7),(1031043871680,1030959936064,9),(1855878969024,756082030144,9),(3141780824064,15043403776,9),(3141780824064,564799217664,9),(3505549163712,3504726881344,9)]) (by decide +kernel) (J (F 0x3893ca34b98f9d091165d I9) (J (F 0x6011829436c42459c6647909 E6) (J (F 0x3c12429c3304185946347909 E6) (J (F 0x3c12423832043451c69c7988909 i5) (J (F 0x6016c264424894d9ce9109539149d6 T9) (J (F 0x8015029838c45c5a46887588a097ca4cb x8) (J (F 0x4012824432c43451c6a07a48909 i5) (J (F 0x40944a34ba0fa5091159b5dc4dd I9) (J (F 0x3c16c22439c430560694838968a38b98c34d64e94f910 P7) (J (F 0x3c16c22439c430560694840970aa0c34d64e94f910 q23) (J (F 0x8418c28037c45455c65074c83c944a38b34c9cda4e98f910 Ik) (J (F 0x8418c28037c45455c65074c83c944a38b34c9cda4e98f910 Sd) (J (F 0x3416421c330460518640770828944a74b94da0ea4f910 oD) g6))))))))))))))
abbrev gE:W Nat:=[63,4032,258048,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:O b6 (N 4023) 14 (N 4023):=x6 4023 0 14 gE (fun w:Nat=>w) (v7 (L:=[(1005567680,179058240,11)]) (by decide +kernel) (J (F 0x2812c22431c41854064473c834930a70b74c6cd64e60f5905d15524d3 nM) g6))
abbrev gF:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,139620524162,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:O b6 (N 4031) 14 (N 4031):=x6 4031 6 14 gF (fun w:Nat=>if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(481036366272,412316872768,7),(756098794176,206326202944,7),(481153778112,274911461440,7),(756098838528,618643075072,7),(756098839232,68887261760,8),(3630321110336,2204391965760,8),(3630335000576,1104888987648,8),(1031043871680,1030959936064,9),(3699054480704,5377360960,9),(1718406451200,1099645849600,7),(2405768890560,2199056810048,7),(2405181831360,2336462221376,7),(2955659098816,2955105284672,9),(1605629904320,213708178496,9)]) (by decide +kernel) (J (F 0x1ca18b98f95091199b35c31d I9) (J (F 0x1c12421836446c56069479c8909 E6) (J (F 0x1c1642203684185606947988909 i5) (J (F 0x3c13423036c46456069c7948909 E6) (J (F 0x3c13423046c764860a9cd94e9106136546d6 T9) (J (F 0x801202983884285a068c72c8a4978a8cb x8) (J (F 0x8015029838c45c5a46887588a0978a48b x8) (J (F 0x1c13426439442453c66c79c838a68b98c6cd6ce60f910 P7) (J (F 0x2012c22831845055c65874888098ca88b78c98da4ea0f910 Sf) (J (F 0x3c16c24037043056069c7a08909 i5) (J (F 0x1c16422c3744185606947a48909 i5) (J (F 0x2c91ca18ba4f95091145b35c31d I9) (J (F 0x1c13426439442453c66c79c82c944a74ba4c6cd6ce60f910 P7) (J (F 0x7c18828037841c528620720864970a68b60c94da0e98f910 Sg) g6)))))))))))))))
abbrev gG:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:O b6 (N 4063) 14 (N 4063):=x6 4063 6 14 gG (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else w) (v7 (L:=[(1430237744384,1378692891648,8),(914828117248,554050782208,7),(1481773156608,279181262848,7),(1496809213056,345753781248,8),(2564431021312,2203318223872,7),(3118549009920,627199444480,8),(1050119578770,70866969618,8),(3106553254720,14092866112,9),(3115277440320,2822867260480,9),(3110915347520,2268816479296,8),(3119639533120,78517376576,9)]) (by decide +kernel) (J (F 0x2815828832c45c58c620750880998aa0b x8) (J (F 0x4012823832049c5986887808909 i5) (J (F 0x2c15c2203504985a068c7808909 i5) (J (F 0x2882c928a98b58e5cf4d0a1189a8db7dc91d Qo) (J (F 0x701282683204a45986887808909 i5) (J (F 0x7036c4a454093ca9cb9cf99189b85c91d I8) (J (F 0x10f0509524153569d889b7dc91e2a11e29a4 N8) (J (F 0x1816023037842456c63c784868a38b80c98da4e9cf910 Ik) (J (F 0x30160218378438568620780840970a88c9cda4e98f910 Zu) (J (F 0x4033049c570960aa4ba4f19099189b79c91d I8) (J (F 0x1816023037842456c63c784828970a40b88c98da4e9cf910 Sa) g6))))))))))))
abbrev gH:W Nat:=[137438953535,274877910976,549756071936,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:O b6 (N 4087) 14 (N 4087):=x6 4087 6 14 gH (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(2529749372160,2478204519424,8),(893365980160,549764203520,7),(2581284784384,279181262848,7),(2566248727936,350040359936,8),(1443926903808,1099520017408,7),(1993273869824,618611607040,8),(1030796944530,68720010258,8),(1993563609664,144970304,9),(3647586173248,1173600075840,8),(3695580548160,3368336753728,9),(1993290913344,68856059456,9)]) (by decide +kernel) (J (F 0x8012025038842855868c72c85c9a4a98b x8) (J (F 0x4012824432c49c59865875c8909 i5) (J (F 0x2018022c38c4985a465075c8909 i5) (J (F 0x28828a98b88e80f7d0a5159a51b4dc91d Qo) (J (F 0x7012827432c4a059865875c8909 i5) (J (F 0x7036c4a054093ca9cb9cf99159b55c91d I8) (J (F 0x10f0509524153569d859b4dc91e2a11e29a4 N8) (J (F 0x1816023034842456c63c75482c974a44b5cc98da0e9cf910 Ik) (J (F 0x20318498568960aa0b80f790a5151b49c91d I8) (J (F 0x7816021834848c57462c75c888970a58ca4da0e98f910 Zu) (J (F 0x1816023034842456c63c754828970a40b58c98da0e9cf910 Sa) g6))))))))))))
abbrev gI:W Nat:=[137438953535,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:O b6 (N 4093) 14 (N 4093):=x6 4093 6 14 gI (fun w:Nat=>if w=63 then 137438953535 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(2804627279104,2753082426368,8),(2564095558912,279172875264,7),(2553358099072,354334810624,7),(2869050739712,2199031645184,7),(2858310699392,2274194096128,8),(1443159355584,1168264671296,7),(3389064742144,1103806596096,7),(1443293606592,167785024,8),(1443293606592,68887261760,8)]) (by decide +kernel) (J (F 0x8015022038c45c52c6887588289a4a9cb x8) (J (F 0x381802403884985a46207288909 i5) (J (F 0x3c13429838447c5a46247909 E6) (J (F 0x8c15c2883584a459c62c7288909 i5) (J (F 0x4cf7d01d28162189dba5c91e2218e22e4 N8) (J (F 0x6013021836443451c6a07988909 E6) (J (F 0x681802703884a05a46207288909 i5) (J (F 0x3c13023439846c5606647a0824964aa0b90c Sh) (J (F 0x3c16c224434764864a98da0e910993614a16 T9) g6))))))))))
abbrev gJ:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,140754940920848,281509881841696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:O b6 (N 4095) 14 (N 4095):=x6 4095 13 14 gJ (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else if w=67645734912 then 4465692246016 else if w=1090785345 then 8797183807553 else if w=2181570690 then 17594367615106 else if w=4363141380 then 35188735230212 else if w=8726282760 then 70377470460424 else if w=17452565520 then 140754940920848 else if w=34905131040 then 281509881841696 else w) (v7 (L:=[(318033751969024,36558770013184,7),(321388107795712,286152196097024,7),(176767969084672,176475911226368,7),(318072402479360,316938530062336,7),(180547540221972,140810502799380,6),(318102467250432,318033746722816,7),(211999585830400,70987219469824,6),(57524644479360,17873506402304,6),(318102467250432,35459258384384,7),(176815213724928,35734127903744,7),(213649255826944,2267876951552,6),(180684979176704,145208549311488,6),(291714187397184,343606034496,6),(80058190434880,70437463659072,6),(180959857164288,141291539136512,7),(424755891014656,283673999967232,7),(180959857164288,145689585647616,6),(81707608834624,8864946717248,6),(110307645063936,356482286080,6),(152351365206016,142936511614976,7),(92988189483008,70448201080832,6),(163365523628032,145137682358272,6),(321302208446500,4471060955172,6),(50651706949632,11000484986880,6),(163090645648512,17937930912768,6),(427005648571392,285873023222784,7),(215873646233088,140814797768192,6),(53601191945600,36009005818880,7),(440698004515968,439804651119616,7),(177364974699776,36283883717632,7),(322401729511460,5501861494820,7),(53532472401926,35253091573766,6),(300510280681600,17935792340992,6),(90503718634112,17661073293824,6),(57799522410496,624917749760,6),(321439647402240,281754149584896,7),(211999585830400,70918499993088,6),(82257364685376,79233690899008,7),(463293840887040,4677227774976,8),(229591771883136,87960930231808,7),(56418792636800,54219701223424,7),(498482508992000,4406646932992,8),(462950243500032,146239349850112,8),(99574706384896,79165004984320,7),(152076487230528,11063835755584,6),(46798047563776,46179488370688,6),(251612069218048,562640717312,8),(427830294872064,145135543255040,7),(322539168467200,5776739401728,7),(81982486777856,11063969976320,6),(58624157680000,1380832509952,7),(66871567086016,35191888293952,8),(340133502519680,281329270784,8),(57524644479360,17942225879040,6),(44873818329408,35527969476672,6),(154293478884416,4467839730752,6),(99299828433600,26388446839360,7),(168019120698560,158329674413120,7),(29205827956736,8864846065664,6),(161972113376384,160597451211776,7),(190581663073600,1104880600128,8),(463293840887040,5501861495808,8),(189482145940800,4747012604992,7),(169943584813056,149533614944256,7),(423655586663424,141905727849472,6),(150426934645824,68719481920,6),(108302113492992,37933285380096,7),(104259441963712,11978945088,9),(240587341149888,8796260808256,9),(425855415225344,425579727815680,7),(300785158725632,618484211712,6),(47072925471040,46523085754432,7),(375597048700928,74777539125248,8),(231516353437696,211106400313344,7),(240587341149888,17592353830464,9),(441247773232256,19035303969792,7),(44873818329408,35802847383616,6),(150976694846528,140806208095296,6),(46729462337536,37933285380096,7),(117166925991936,114349343510528,7),(191681521517888,2204391965760,8),(339858624610304,5572728979456,7),(89678919802880,70437466284032,6),(198279312704896,158336116851712,7),(112781747601408,71000238587904,8),(240587341149888,70368911963712,9),(178464816628992,37383395345408,7),(176746494256512,36009005818880,7),(180891137688832,176475911226368,7),(463843596913920,463792051848192,9),(150426934645824,140806207837248,6)]) (by decide +kernel) (J (F 0x2012822c35045855c6987a08b49c0a A6) (J (F 0x2c12822038c4885806987a88c09b4a A6) (J (F 0x381802203404885286b47bc89c998a A6) (J (F 0x2018025032c48c55c6b47c08989a0a A6) (J (F 0x8f110951b5bbdc91d8a2aa3 k4) (J (F 0x2ca98bb4fc1091151b5dca1d I9) (J (F 0x4093ca9cb9cf991bdbb9c91d Gy) (J (F 0x1c17c2b03204805b46987a88909 Bk) (J (F 0x2c15c2203504985a06c07b48909 i5) (J (F 0x4012823832049c5986bc7b48909 i5) (J (F 0x24f6d0b9199ba5c91d2a1922be3 k4) (J (F 0x80888aa8b20ea90991b5abdc91d As) (J (F 0x48f190ad1a1b99c91d5e12e2c23 k4) (J (F 0x18f250991adbb9c91d3212629e3 k4) (J (F 0x3818024038849c5a86b47bc8909 i5) (J (F 0x7012827432c4a45986bc7c08909 i5) (J (F 0x881802a834043859c6bc7b48909 N5) (J (F 0x24f190991b9badc91dae1622a63 k4) (J (F 0x84f250b91a9b99c91d222b63 k4) (J (F 0x601302703404a459c6ac7bc8909 i5) (J (F 0x7cf850a91b1bb9c91d3619e3 k4) (J (F 0x8817c2a834043459c6bc7b08909 Bk) (J (F 0x8f810b5195ba9c91d1618e2c23 k4) (J (F 0x601782ac3684805b46a47a88909 Bk) (J (F 0x28828a98b88e7d0a91bdab1c91d As) (J (F 0x8812828c32c4a85986bc7c08909 i5) (J (F 0x24f290991b9bbdc91d8618a2aa3 k4) (J (F 0x2012821c33844053469879c8b49b0a A6) (J (F 0x1c12822c39843454064479c8b09bcac0b90c Ip) (J (F 0x581282503204a05986bc7b48909 i5) (J (F 0x501082804b465c7b488cac0ca13954a96918 Bq) (J (F 0x4f090951b1bb5c91d3610629e3 k4) (J (F 0x1c14c2b032c45c5c06987a08909 K5) (J (F 0x6cf650a51b9bb1c91d2611e29a3 k4) (J (F 0x7cf350b11a9b9dc91d7e2b63 k4) (J (F 0x2018022c38c4985a86b47c08909 i5) (J (F 0x3c1242b83404285bc69c7988909 Bk) (J (F 0x3073ca9cc60d6d0a526136d6998ad9b9c91e It) (J (F 0x2c12022839848c5806887a885c950a58ba0cc0db4ebcf910 Sn) (J (F 0x1c12422839843453c64079c8b09b8abcb90c So) (J (F 0x4c11c2643b04505206687b48a0998aa4b90c Sl) (J (F 0x8418828c3a845455865c7a0824928a2cb98cb8dbcec0f910 Io) (J (F 0x801502b438c45c5c06887588bc9a8aa0b x8) (J (F 0x3c13423049c66c764860aa4cb93b14ad6918 Bq) (J (F 0x601182ac3704285bc6a47988909 K5) (J (F 0x601302ac3684385b46a479c8909 N5) (J (F 0x3c13824039c424520628798884980a88ba8cb8db4ebcf910 Bp) (J (F 0x8c15c2883584a85a06c07bc8909 i5) (J (F 0x501802203b445c58c62c7c08a09a8a98b90c Ip) (J (F 0x601302ac36c43c5b86a479c8909 Bn) (J (F 0x4c11c27c3b04505206807b48a0998aa8b90c Iq) (J (F 0x801382203b44785306ac87c934aacbb0ca8d9ce98f910 Bo) (J (F 0x1c12022c39844c55065c7a087c980a8cba8cb0db4ec0f910 Bp) (J (F 0x1ca98b80f7d0a91b5bb1c91d Gy) (J (F 0x2011829833843059c6b47ac8909 K5) (J (F 0x18f790ad199ba9c91d2a18a2be3 k4) (J (F 0x1c12421849866476c860aa4cb13b94ad6918 Bq) (J (F 0x1c118228498634730840a9ccb13ad4bd6918 Bq) (J (F 0x34f3109d1b1badc91d661622a63 k4) (J (F 0x6411c24c3b04705286587bc8a4998aa0b90c Sm) (J (F 0x481502583a0418520628798878980a88ba8cacdb4ebcf910 Io) (J (F 0x8818c2803a845855c6507a082892ca98cbcdc0eb4f910 Sn) (J (F 0x28788abcc20d810b52293796ad8999a9c91e It) (J (F 0x3014023439c4605706647a48ac9bcab0b90c Iq) (J (F 0x5c858aa0b2cea10991c1abdc91d As) (J (F 0x1812829833044059c6ac7bc8909 nS) (J (F 0x3813023c36846056c69c7a48b49b8a A6) (J (F 0x1812421c39843053c63479c86096ca64ba4c78d84e7cfa90ad1b92b13914 nV) (J (F 0x2811822431c49854063073c83499ca70b60c6cd64ea4fbd0ad1b92b13914 nW) (J (F 0x581702283bc45c57462c7c08a09a4a98b90c nT) (J (F 0x4cf350b11a1b9dc91d5e1462c23 k4) (J (F 0x181602303ac4205686387b48989a4a9cb90c Sl) (J (F 0x8417c28c3a845454c65c7a083c934a44b9ccb8db0ec0f910 Si) (J (F 0x6c1702643a443c54063479c8b89bcab0b90c Iq) (J (F 0x2811822431c49854063073c83499ca70b60c6cd64ea4fbd0ad1b92b13914 nY) (J (F 0x4c15825c3a041c52862c7988b09bcac0b90c Sm) (J (F 0x3813029c3204185986b47ac8909 K5) (J (F 0x18f290991adbbdc91d4a15a2a23 k4) (J (F 0x6816c26033843c5306a479c8b49aca A6) (J (F 0x3c13023839c46c5606687a48b89acab4b90c Ip) (J (F 0x601682703a4418520628798878980a88ba8cacdb4ebcf910 Bp) (J (F 0x80750ab4c8cd5d0c127d34d6b18a99a1c91e It) (J (F 0x4cf550a11b1bb9c91d3615629e3 k4) (J (F 0x8817c2803a842851c6207988bc9b0ab4b90c So) (J (F 0x6836c4a453893ca9cb80f850a91b5bb9c91d I8) (J (F 0x2811822431c49854063073c83499ca70b60c6cd64ea4fbd0ad1b92b13914 nX) (J (F 0x701282683204a45986bc7b48909 i5) (J (F 0x3813424032041c52869c7988b49bca A6) (J (F 0x401282883384205806bc7b489c9a8a A6) (J (F 0x8018828c32042852c638740844950a58b5cca8d98e9cfa10b51bd2c13914 iM) (J (F 0x18f290991adbbdc91d3219a29e3 k4) g6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev I (M a k:Nat):=c5 e9 M (N a) k
abbrev N3 (a:Nat) (ds:W (Nat×Nat)):=∀ p ∈ ds,I p.1 a (p.2-1)
lemma V {a:Nat}:N3 a []:=g6
lemma B {M a k:Nat} {ds:W (Nat×Nat)} (p:I M a k) (q:N3 a ds):N3 a ((M,k+1)::ds) :=
 J (P:=fun x:Nat×Nat=>I x.1 a (x.2-1)) p q
lemma G {M a b k:Nat} (p:I M b k)
 (ok:At 0 M M e9 e9 (N a) (N b)=true:=by decide +kernel):I M a k :=
 F 0 p ok
lemma a9 {T a:Nat} {ds:W (Nat×Nat)} (p:N3 a ds)
 (ok:ds.all (fun x=>(T&&&x.1)==(e9&&&x.1))=true:=by decide +kernel) :
 ∀ x ∈ ds,c5 T x.1 (N a) (x.2-1):=by
 intro x hx;have e:=beq_iff_eq.mp (bk.mp ok x hx);simpa only[c5,e] using p x hx
lemma a5 {M a k:Nat} (p:c5 (e9&&&M) M (N a) k):I M a k:=by
 simpa only[I,c5,be,ce] using p
lemma c4 {M a k:Nat} {e:W Nat} {ds:W (Nat×Nat)}
 (d gd bi:Nat) (p:N3 a ds)
 (ok:p8 M (e9&&&M) (M^^^(e9&&&M)) d gd bi k ds=true:=by decide +kernel)
 (hd:(k8 d gd bi k e M (i4 M (e9&&&M) ds (N a))).all
 (fun s=>!d4 M (e9&&&M) (M^^^(e9&&&M)) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel) :
 O M (N a) k e:=Z3 ok p hd
lemma T4 {M a k:Nat} {ds:W (Nat×Nat)} (d gd bi:Nat) (p:N3 a ds)
 (ok:p8 M (e9&&&M) (M^^^(e9&&&M)) d gd bi k ds=true:=by decide +kernel)
 (hd:([⟨0,Nat.sub bi (e8 (i4 M (e9&&&M) ds (N a))),i4 M (e9&&&M) ds (N a)⟩]:W g1).all
 (fun s=>!d4 M (e9&&&M) (M^^^(e9&&&M)) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel) :
 O M (N a) k (N a):=bA ok p hd
lemma b7 (w:ℕ) {M K:ℕ} {A d c:W ℕ}
 (g:O M d K c) (f:O M A K (w::c))
 (e:A.all (fun a=>a==w||d.contains a)=true:=by decide +kernel):O M A K c:=q28 w e g f
lemma b8 {M K:ℕ} {A d c:W ℕ} (h:O M A K c)
 (e:c.all (fun r=>d.contains r)=true:=by decide +kernel):O M A K d:=q27 e h
lemma N1 {M_sub K_sub K m:ℕ} (p:m2 M_sub (N m) K_sub)
 (h:Ew M_sub K_sub K (N m)=true:=by decide +kernel):O b6 (N m) K (N m) :=
 aP Pa dB h p
abbrev cx:=N 4091
abbrev cy:=N 3839
abbrev cz:=N 4094
abbrev da:=N 4079
abbrev db:=N 2047
abbrev dc:=N 4093
abbrev dd:=N 3835
abbrev de:=N 3831
abbrev df:=N 3823
abbrev dg:=N 2043
abbrev dh:=N 3838
abbrev di:=N 3837
abbrev dj:=N 3071
abbrev dk:=N 4087
abbrev dl:=N 4063
abbrev dm:=N 4027
abbrev dn:=N 3967
abbrev dp:=N 3963
abbrev dq:=N 3583
abbrev dr:=N 3579
abbrev dt:=N 2046
abbrev du:=N 4031
abbrev dv:=N 4030
abbrev dw:=N 3966
abbrev dx:=N 3070
abbrev dy:=N 3067
abbrev dz:=N 2031
abbrev ea:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev eb:=8726282760
abbrev ec:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ed:=0xfffffffffffffffffffffffff
abbrev ee:=34905131040
abbrev ef:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev eg:=0x7ffffffffffffffffffffffff
abbrev eh:=2181570690
abbrev ei:=17452565520
abbrev ej:=1090785345
abbrev ek:=67645734912
abbrev el:=1056964608
abbrev em:=4363141380
abbrev en:=16515072
abbrev eo:=66588503936
abbrev ep:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev er:=68719476672
abbrev et:=51254590400
abbrev eu:=0xffffffffffffffffffffffff
abbrev ev:=0x820820820820820820820820820820
abbrev ew:=0xffffffffffffffff
abbrev ex:=33806219200
abbrev ey:=0x7fffffffffffffff
abbrev ez:=258048
abbrev fa:=66537905984
abbrev fb:=0x20820820820820820820820820820820820820820820820820820
abbrev fc:=31625172800
abbrev fd:=0xffffffffffffffffffffffffffffffffffff
abbrev fe:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ff:=33806219231
abbrev fg:=34359738367
abbrev fh:=59992968640
abbrev fi:=8521760
abbrev fj:=0x20820820820820820820820820
abbrev fk:=51266911168
abbrev fl:=59993193920
abbrev fm:=31632774976
abbrev fo:=801045440
abbrev fp:=0x7ffffffffffffffffffffff
abbrev fq:=0xfffffffffffffff
abbrev fs:=0x820820820820820820
abbrev ft:=66521915261
abbrev fu:=9150170671482912
abbrev fv:=0x820820820820820
abbrev fw:=0x820820820820
abbrev fx:=68719476735
abbrev fy:=46892497643
abbrev fz:=25082033623
abbrev ga:=0x20c39269e7937d4818897
abbrev gb:=25082033600
abbrev gc:=16285185600
abbrev gf:=0x18a20c31c35a39e41d45b6107967d48188978d5
abbrev gg:=2233928386592
abbrev gh:=52434291072
abbrev gi:=133152
abbrev gj:=0x7fffffffffffffffffffffffffffffffffff
abbrev gk:=0x24735a39b3d941d45e55385f
abbrev gl:=545392672
abbrev gm:=255652800
abbrev gn:=42540468672
abbrev gp:=0x20820820820820820820
abbrev gq:=8795006622
abbrev gu:=494262080
abbrev gv:=4294967295
abbrev gw:=62292471424
abbrev gx:=57996438966
abbrev gy:=49085337600
abbrev ia:=32715696000
abbrev ib:=0x29a688619249a69a6a28a289279e79e38e58a29239249218a4927
abbrev ic:=0x1041001000041041001041040000000001000040001000000000
abbrev ie:=0x1041000041041041000000001041040000040000000040001041
abbrev ig:=0x1041000000001000040041000000000000000040000000000000
abbrev ii:=0x1041000000000040000000001041040001040000000040001040
abbrev ij:=0x1000000040000041041041001001040040000000041000040041
abbrev ik:=0x40000001040000041041040041040001001000040040000001
abbrev il:=251720640
abbrev im:=0x1000000001000041041000000001000000041000001001000
abbrev io:=54096526136343
abbrev ip:=0x40000000000000000001040000000000000000000000000
abbrev iq:=64340868800
abbrev ir:=59978776000
abbrev it:=49404373888
abbrev iu:=24696157655
abbrev iv:=1048575
abbrev iw:=0x40000001041040001000040000000001041000040001
abbrev ix:=0x1040000041001040041001040001000000000000001
abbrev iy:=869219520
abbrev iz:=0x7fffffffffffff
abbrev ja:=0x3fffffffffffff
abbrev jb:=0x18a31c35a39b41d6107a2
abbrev jc:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jd:=67612438400
abbrev je:=59978776055
abbrev jf:=55629843648
abbrev jg:=49404373934
abbrev jh:=49392315264
abbrev ji:=27917395584
abbrev jj:=262143
abbrev jk:=23991420288
abbrev jl:=23628088704
abbrev jm:=23622411648
abbrev jn:=20719862976
abbrev jo:=15043405312
abbrev jp:=0x19f2232622a139169d
abbrev jq:=971480640
abbrev jr:=0x20820820820820820
abbrev js:=1005567680
abbrev jt:=0x9a69a69a69a6a288a28e28649248a6
abbrev ju:=0x9a69a68a28a38e39669a3965965961
abbrev jv:=0x41041040001000000000001000040
abbrev jw:=0x41000000001000000000001000000
abbrev jx:=0x40040001000040001040040001000
abbrev jy:=721599168
abbrev jz:=453097152
abbrev ka:=318846144
abbrev kb:=255652815
abbrev kc:=179057216
abbrev kd:=151032384
abbrev ke:=0xffffffffffffff
abbrev kf:=0x1001000040001041040000040000
abbrev kg:=64440487680
abbrev kh:=55848422656
abbrev ki:=53700201600
abbrev kj:=53448281152
abbrev kk:=53448278016
abbrev kl:=51545098624
abbrev km:=47256174592
abbrev kn:=40359055360
abbrev ko:=32220243840
abbrev kp:=25087968704
abbrev kq:=24696157632
abbrev kr:=22900987200
abbrev ks:=22548579648
abbrev kt:=20842657181
abbrev ku:=14297945111
abbrev kv:=0x40000000040001000040000000
abbrev kw:=0x238e59658648a49649249248e5
abbrev kx:=0x1000000001040040000000000
abbrev ky:=12249984
abbrev kz:=0x2c944f49f4e05625a35e175b
abbrev la:=0x18a49661064e68f7117527a2
abbrev lc:=9217204889246
abbrev ld:=721599211
abbrev lf:=621988224
abbrev lg:=486659904
abbrev lh:=436315776
abbrev li:=436209280
abbrev lj:=385971648
abbrev lk:=251720655
abbrev ll:=184595136
abbrev lm:=184550080
abbrev ln:=153391104
abbrev lp:=0x30e4946086896ca74c7a0
abbrev lq:=0x24735a39b3d941d6cd85f
abbrev lr:=0x20c3924e05245625a35e1
abbrev lu:=0x20c39249f4e052456269e
abbrev lv:=0x19f2622a12e440f59571b
abbrev lw:=0x18a49661068f7117527a2
abbrev lx:=0x18a49661064e7117527a2
abbrev ly:=0x18a31c35a39b3d941d7a2
abbrev lz:=0x418a31c35a39b41d610
lemma s0:I 419534400 4093 5:=a5 <| c8 iv
lemma s1:I 27263080000 4093 7:=a5 (a7 fg 32 33 (a9 (B s0 V)))
lemma f4:I 31625054016 3583 7:=F 0x1a229c3213c941b623 s1
lemma m4:I 3271557312 4031 4:=a5 <| c8 255
lemma o9:I 79040 4093 4:=F 0x18b1d161164e78b7cd m4
lemma Y5:I 21474837780 3071 4:=F 0x1851e3303361409 o9
lemma Q8:I ks 4063 4:=F 2266100385 Y5
lemma Nl:I 30064772864 4093 4:=F 28733921171338 Q8
lemma G7:I 87381 4030 4:=a5 <| c8 jj
lemma q2H:I 27262977600 3581 4:=F 0xa08b1071a222329f31c39d419 G7
lemma Zw:I kd 3583 4:=F 0x18a1d029c30a34a419 o9
set_option maxHeartbeats 0 in
lemma q29:O fc (N 3581) 9 []:=e6 [] (show I fc 3581 9 from a5 (a7 ew gl 613554465 (a9 (B (G f4) (B (G Nl) (B (G s1) (B q2H (B (G Zw) V))))))))
lemma My:I 31138633536 4031 7:=F 0x25f28d3e36096e170f s1
lemma v3:I 50331843 4031 4:=F 7870402 m4
lemma q2a:I kd 4031 4:=F 0x704a18d1d065c v3
lemma G5:I ks 4093 4:=F 6964785825 Q8
lemma q2b:I 26843649600 4029 4:=F 0x708b10a19f2232a2391410 G7
set_option maxHeartbeats 0 in
lemma q2c:O fc (N 4029) 9 [eb]:=c4 ew gl 613566561 (B (G s1) (B (G My) (B (G q2a) (B (G G5) (B q2b V)))))
lemma Zx:I lg 4093 6:=a5 (a7 fg 32 32 (a9 (B s0 V)))
lemma C3:I 21474919680 4093 4:=a5 <| c8 255
lemma Ee:I 218157056 4031 4:=a5 <| c8 255
lemma q2d:I 38664145152 4087 4:=F 0x31838c3e46156896e1 Ee
lemma q2e:I 39268122624 4087 4:=F 0x31839e3e46156e1 Ee
lemma X8:I 40358906176 2039 7:=a5 (a7 fg 2080 2210 (a9 (B (G q2d) (B (G q2e) V))))
lemma q2f:I 30534649600 3069 7:=F 0x19c21b2dd48a51b5cb61068f7517a28e3 X8
lemma Zy:I kr 3069 7:=F 0x18d20f2d148d50f5cb75d8e3 X8
set_option maxHeartbeats 0 in
lemma q2g:O fc (N 3069) 9 [ej,eb]:=c4 ew ee 35996715106 (B (G Zx) (B (G s1) (B (G C3) (B (G G5) (B q2f (B Zy V))))))
lemma Mz:I 21810382080 4093 4:=F 3781661 C3
lemma t4:I 117469632 3835 5:=a5 <| c8 iv
lemma q2h:I 218157888 3837 5:=F 0x18d1d020f34a65c t4
lemma q2i:I 14913024 3579 5:=F 0x18b1d721130a35639060c658692 t4
lemma q2j:I 60144455168 3579 7:=a5 (a7 fg 32 33 (a9 (B q2i V)))
lemma Ef:I 49073541120 2015 7:=F 0x25f28d2d93e441245e5625a45dc86188f8db q2j
lemma Zz:I lg 3837 7:=F 0x39145169d75d78780b84a8c9 Ef
set_option maxHeartbeats 0 in
lemma q2k:O fc di 9 [ej,eb,ei]:=c4 ew gl 562972964 (B (G C3) (B (G Mz) (B (G G5) (B q2h (B Zz V)))))
set_option maxHeartbeats 0 in
lemma q2l:O fc dc 9 [ej,em,eb,ei]:=c4 ew fi 9586787 (B s0 (B s1 (B G5 (B Nl V))))
lemma q2m:O fc dc 9 [ej,eb,ei]:=b7 em q2k (b8 q2l)
lemma q2n:O fc dc 9 [ej,eb]:=b7 ei q2g (b8 q2m)
lemma q2o:O fc dc 9 [eb]:=b7 ej q2c (b8 q2n)
lemma q2p:O fc dc 9 []:=b7 eb q29 (b8 q2o)
lemma Na:I fc 4093 9:=h9 q2p
lemma Q2:I jq 4031 9:=F 0x21925328d39d3d760c69e6d8712793818856897 Na
lemma aA:I jq 4087 9:=F 0x19629c2d031841e599 Q2
lemma X9:I 42540466176 3967 7:=F 0x19421525329831a39b3d941e7a08608a4 My
lemma K7:I 7635468736 4063 7:=F 0x4df5195c76617498c8 X9
lemma Nb:I 45108341376 4087 7:=F 0x18a20c4a24e052461064e692796818 K7
lemma aB:I 38177343680 4087 7:=F 0x24735a3d945e55385f Nb
lemma C4:I 83220 3838 3:=a5 <| c8 511
lemma Nc:I 87381 3838 4:=a5 (a7 jj 32 32 (a9 (B C4 V)))
lemma q2q:I 44722028544 2039 4:=F 0x160981131a222429f31c39e419 Nc
lemma q2r:I 44034330624 2039 4:=F 0x1309811619f2242a2392410 Nc
lemma Q3:I 218157069 4094 5:=F 0x18124428340f71b s0
lemma q2s:I 251719695 3838 6:=a5 (a7 gv 32 32 (a9 (B (G Q3) V)))
lemma q2t:I 11451072 2039 6:=F 0x140530980d630e39260864768c6ca q2s
lemma q2u:I 956538432 4093 6:=F gq Zx
lemma q5:I 218157888 4095 4:=a5 <| c8 iv
lemma G6:I 27263078400 4095 4:=F 0x19f22326239169d q5
lemma aC:I 688036416 4095 4:=F 0x41271e78784a88c G6
lemma aD:I 62159822400 4093 8:=a5 (a7 ey gi 145504 (a9 (B s1 (B q2u (B (G aC) V)))))
lemma q2v:I 62174760960 4087 8:=F 0x1932562982d741271e8a4 aD
lemma o8:I jm 4095 5:=a5 <| c8 iv
lemma C5:I jl 4095 5:=F ku o8
lemma Q4:I ki 4095 5:=F 0x20c4e05245a3818 C5
lemma t5:I 13315200 4095 5:=F 33529862354 Q4
lemma K8:I 851971200 4095 5:=F 14399165534 t5
lemma q2w:I 37590141120 2039 4:=F 0x1309811419f2242a031f38c408 Nc
lemma q2x:I kj 2039 7:=F 0x19f2232e451769d80b X8
lemma C6:I lm 4031 4:=a5 <| c8 255
lemma Q5:I 20401095872 3967 4:=F 0x1a01e325f62364b6e0 C6
lemma Eg:I ks 3071 4:=F 0x19f1e32a17e1889 Q5
lemma aE:I 12848192 2047 4:=F 0x19321729879381888c Eg
lemma Nd:I 7633633728 4063 5:=F 0x19f2602a131f3c84096da71b s0
lemma q2y:I 596379840 4087 5:=F 0x20c69e7937d4818 Nd
lemma q2z:I 21810464000 4093 5:=a5 (a7 4095 32 32 (a9 (B Mz V)))
lemma q2A:I 52357499904 4087 5:=F 0x21729839d41e6a372481888c q2z
lemma aG:I 630458688 2039 4:=a5 <| c8 jj
lemma q2B:I kk 2039 4:=F 0x19f2232e451769d aG
set_option maxHeartbeats 0 in
lemma Nf:I jf 2039 9:=a5 (a7 ew fu 0x248e39219238e1 (a9 (B (G aB) (B (G Q4) (B (G K8) (B q2w (B q2x (B (G aE) (B (G q2y) (B (G q2A) (B q2B V)))))))))))
lemma aH:I gw 2039 9:=F lx Nf
lemma C7:I 117469639 4094 7:=F 0x48d4ce50f7817c2803 K7
lemma q2C:I 14180208640 4063 7:=F 0x19f2622a140f71b793856895 s1
lemma Q6:I 218157901 4094 7:=F 0x48750954a781803844 q2C
lemma Y0:I 117440967 4094 5:=F 32237168643 Nd
lemma K9:I 58254 4094 5:=F 0x1842422833023c84096086ce70f s0
lemma Ng:I 234939278 4094 7:=F 0x18a49c4da51b61064e68f7847c2803 K7
set_option maxHeartbeats 0 in
lemma aI:I lk 3838 9:=a5 (a7 fq ee 36030003297 (a9 (B (G C7) (B (G Q6) (B (G Y0) (B (G Q3) (B (G K9) (B (G Ng) V))))))))
lemma aJ:I ld 2046 9:=F lc aI
lemma aK:I 732871360 2039 9:=F 1307080221016 aJ
lemma q2D:I 698781696 4087 5:=F 0x530980d61d921e25c34d392 K9
set_option maxHeartbeats 0 in
lemma aL:I 64356335296 2039 12:=a5 (a7 ef jr 0x268a28a48e59e7922 (a9 (B (G aA) (B (G aB) (B q2q (B q2r (B q2t (B (G q2v) (B (G Nb) (B aH (B Nf (B aK (B (G q2D) V)))))))))))))
lemma q2E:O er (N 2039) 13 []:=e6 [] (show I er 2039 13 from a5 (a7 ec 32 32 (a9 (B aL V))))
lemma Nh:I 55848209664 2015 7:=a5 <| c8 jj
lemma Y1:I gn 3967 9:=F 0x1a025f2a12e431a3d941b45e4945545956086e0709764 Q2
lemma Q7:I gn 4063 9:=F 0x1981e421e4df519661 Y1
lemma Eh:I gy 4063 9:=F 0x18d1d020f2d24d665c7e2 Q7
lemma Ni:I it 4063 9:=F lp Eh
lemma q2F:I 40812150784 4063 4:=F 0x1a01e42a1314358415 o9
lemma Nj:I 31625170944 3039 7:=F 18546546915 Ef
lemma aM:I ky 3831 7:=F 0x30e39241260868c6ca709794818856895 Nj
lemma q2G:I jh 2015 7:=F 0x20c3924e05245625e1 aM
lemma oV:I lj 3835 7:=a5 (a7 fg 32 33 (a9 (B t4 V)))
set_option maxHeartbeats 0 in
lemma U1:I gb 3835 9:=a5 (a7 ew gi 145633 (a9 (B oV (B t4 (B (G o8) V)))))
lemma Te:I gw 2015 9:=F 0x18a20c3223603a44236106606927237967d4818897 U1
lemma Bw:I 74898 4093 4:=a5 <| c8 255
lemma B0:I 9814708224 4091 4:=F 0x6211f1d028d35c419 Bw
lemma Jc:I km 2047 4:=F 0x3183e46156e1796 B0
lemma oW:I 57982283136 4063 6:=a5 (a7 gv 32 32 (a9 (B (G o8) V)))
lemma Tf:I 57797512512 4093 6:=a5 (a7 gv 32 33 (a9 (B G5 V)))
lemma oX:I 64440483840 4063 6:=F 0x1a22242a12e361069270f7517968188958d7 Tf
lemma oY:I 64424759040 4063 6:=F 0x41250954a58c5cb8a4 oX
set_option maxHeartbeats 0 in
lemma Tg:I eo 2015 11:=a5 (a7 eg fw 0x9249a18e6863 (a9 (B Nh (B (G Ni) (B (G q2F) (B q2G (B Te (B (G Jc) (B (G oW) (B (G oY) V))))))))))
lemma Th:I fh 2015 11:=F gk Tg
lemma Ti:I 68719218624 2015 12:=a5 (a7 gj 32 32 (a9 (B Th V)))
lemma oZ:O er (N 2015) 13 [en]:=c4 ec 32 32 (B Ti V)
lemma Jd:I 41449684992 3967 5:=F 0x1a025429a3213d541b6246d871e s0
lemma J2:I 40812306432 3967 5:=F 27085305682 Jd
lemma U2:I fc 4031 9:=F 0x19f2622a12e340f44f49f5625895e171b75b Q2
lemma Bx:I it 3967 9:=F 0x19421525629830e4126086956d670c7a08a4 U2
lemma Je:I 49404370944 3967 7:=F 0x49661064e68f7527a2 X9
lemma Tj:I 83886405 3838 3:=F 17671764161561 C4
lemma Jf:I 83906565 3838 3:=F 1626639 Tj
lemma Jg:I 335545620 3838 3:=F 3781661 C4
lemma U3:I 352408917 3838 6:=a5 (a7 fx gi 141474 (a9 (B Jf (B Jg (B C4 V)))))
lemma pA:I 62292467712 3963 6:=F 0x1408e1201962102a23183924246176a4723 U3
lemma pB:I 32220241920 3963 6:=F 0x2008e1141a2210296321415623695717 U3
lemma By:I 50344128 4093 4:=F 7938037454 C6
lemma U4:I ka 4093 6:=a5 (a7 iv 2080 2145 (a9 (B By (B o9 V))))
lemma Bz:I 6923904 3967 6:=F 0x19428e31634a41061764a710 U4
lemma Jh:I 323749056 3967 6:=F 0x24735a3d941d553 Bz
lemma O2:I jn 3967 6:=F 19852559779 Jh
lemma Ca:I 3271557312 3967 4:=F 6880597920 m4
lemma pC:I 38664290304 4063 4:=F 0x2242a1392412818895 C3
lemma Ji:I 369100160 3967 4:=F 0x39b44951d5cb81a8c8 pC
lemma Tk:I 21480080640 4063 4:=F 37600848606229 C3
lemma J3:I 13634816 2047 4:=F 8984299660 Tk
lemma Tl:I 117440960 3967 4:=F 0x2872c851b5995da J3
lemma Tm:I 25081939392 3951 8:=a5 (a7 fx fi 9320673 (a9 (B (G O2) (B (G Ca) (B (G Ji) (B (G Tl) V))))))
lemma Tn:I 32212379520 3963 8:=F 0x18a61064e68f7117a2 Tm
lemma To:I 15445632 3963 8:=F 0x18a20c61064e6927117967d4818897 Tm
lemma Cb:I 47256354816 4095 4:=F 0x1a22102563213d56246926d8 q5
lemma U5:I 40812153216 4095 4:=F 0x3893c844c554860 Cb
lemma U6:I 5768576 3967 4:=F 2917844 J3
lemma Tp:I 53687094400 3967 4:=F 36029949167011 U6
set_option maxHeartbeats 0 in
lemma Tq:I 57996217728 3967 7:=a5 (a7 fg gl 579479649 (a9 (B (G Q4) (B (G C5) (B (G U5) (B U6 (B Tp V)))))))
lemma Jj:I 57996438912 3967 8:=a5 (a7 fq fi 8530082 (a9 (B (G o8) (B (G t5) (B J2 (B Tq V))))))
set_option maxHeartbeats 0 in
lemma Tr:I eo 3963 11:=a5 (a7 eg fv 0x8a28a4923865965 (a9 (B (G o8) (B (G t5) (B (G J2) (B (G Bx) (B (G Je) (B pA (B pB (B Tn (B To (B (G Jj) V))))))))))))
lemma Ts:I fh 3951 11:=F gk Tr
lemma Tt:I 68719218624 3951 12:=a5 (a7 gj 32 32 (a9 (B Ts V)))
lemma pD:O er (N 3951) 13 []:=e6 [] (show I er 3951 13 from a5 (a7 ec 32 32 (a9 (B Tt V))))
lemma Jk:I 41610 4093 4:=a5 <| c8 255
lemma Cc:I kd 4079 4:=F 0x470ca1d925c34d Jk
lemma F5:I 45760 4093 4:=F 2663440 o9
lemma Jl:I 184594432 4079 4:=F 28182923559694 F5
lemma pE:I lm 4079 4:=F 6886639562 m4
lemma Jm:I ll 3951 7:=a5 <| c8 jj
lemma Cd:I ll 3567 7:=F 27289419310684 Jm
lemma pF:I 419532800 3583 4:=F 0x21029c39141d80d899 C3
lemma Jn:I li 4079 4:=F 0x19a61d64b79c7ca m4
lemma Jo:I ji 3551 6:=a5 <| c8 iv
lemma Tu:I lh 3567 6:=F 33730971805 Jo
lemma Tv:I 167813760 3583 4:=F 7887490717386318 v3
set_option maxHeartbeats 0 in
lemma Tw:I jz 3567 9:=a5 (a7 fg fw 0x922924864924 (a9 (B (G Cc) (B (G Jl) (B (G pE) (B Cd (B (G pF) (B (G Jn) (B Tu (B (G Tv) V))))))))))
lemma Tx:I 990101184 3567 10:=a5 (a7 ke 32 32 (a9 (B Tw V)))
lemma pG:O er (N 3567) 13 [eh]:=c4 ec 32 34 (B Tx V)
lemma B1:I ka 4095 5:=a5 <| c8 iv
lemma u7:I 117469632 4095 4:=F 0x18d20f24e3c86da q5
lemma Ce:I 60129775104 4095 3:=a5 <| c8 jj
lemma B2:I 7456512 4095 3:=F 0x2c944f8568978d5 Ce
lemma Jp:I 352408896 4095 3:=F 0x24739b3d941d51b54d59d B2
lemma B3:I lj 4095 6:=a5 (a7 fg gi 141408 (a9 (B B1 (B u7 (B Jp V)))))
lemma O3:I 391906752 4095 6:=F io B3
lemma O4:I 55616474304 4095 6:=F 0x20c49f4e05245a369e O3
lemma F6:I 855850176 4095 6:=F gq B3
lemma Ty:I fc 4093 8:=a5 (a7 ew fi 8534243 (a9 (B G5 (B (G q5) (B Nl (B s1 V))))))
lemma pH:I fc 3583 8:=F 0x1a221029c32141b623 Ty
lemma pI:O fc dq 8 []:=e6 [] pH
lemma U7:I 218157901 4095 5:=a5 <| c8 fg
lemma Cf:I 48330362880 4095 5:=F 0x1f08d0d31a22102563213d56246926d8 U7
lemma Jq:I 41886157248 4095 5:=F 0x3073893c844c554860 Cf
lemma pJ:I 51118272 4093 4:=F 0x5411328735a419 Bw
lemma J4:I 426086400 4095 4:=F 32539764887 G6
lemma Tz:I 357827904 4095 3:=F 0x24739b3d941d553 B2
lemma Ua:I 835129344 4095 3:=F 0x19321729848d51159269d71e Tz
lemma B4:I 971476992 3071 6:=a5 (a7 fg 2080 2209 (a9 (B (G J4) (B (G Ua) V))))
lemma O5:I 40812308864 4093 6:=F 0x3183e440c4945605885ce6156e170974f B4
lemma Cg:I 41449687424 4093 6:=F 14398633054 O5
lemma Ub:I 3271557312 4093 4:=F 0x6011f28735a419 Bw
lemma U8:I lg 4095 5:=a5 (a7 fg 32 32 (a9 (B q5 V)))
lemma pK:I 40358906176 4095 5:=F 0x19f21925329f32139b3d541962469e6d870c U8
lemma Jr:I 10119552 4095 3:=F 0x2152542983953c840c54e592 B2
lemma Uc:I 41439725952 4095 3:=F 0x20c35a39e45b4e05245e1 Jr
lemma Js:I 647498112 4095 3:=F 14398633054 Jr
set_option maxHeartbeats 0 in
lemma Jt:I gn 4093 8:=a5 (a7 ew gg 2513135605986 (a9 (B (G Jq) (B pJ (B Cg (B Ub (B (G pK) (B (G Uc) (B (G Js) V)))))))))
lemma Ch:I fc 3071 8:=F 0x18b1e32112dd48a4e25105dc61166168f74f78b7cb80d8d1 Jt
lemma pL:O fc dj 8 [eb]:=e6 [eb] Ch
lemma Ud:I fc 4031 8:=F 0x19f21925f28d32139b3d941b62369d6e17a2 Ty
lemma pM:O fc du 8 [eb,ei]:=e6 [eb,ei] Ud
lemma Ue:I ks 3839 4:=F 0x3213c96236cb847 B0
lemma pN:I 30064772864 3839 4:=F 0x1a11e326260964b6e2 C6
lemma F7:I lg 3839 6:=F 0x40f44f48754a5895cb71b75b B4
lemma Ci:I 31625170944 4095 5:=F jp U8
lemma Uf:I 469878528 4095 3:=F 21933442461 B2
set_option maxHeartbeats 0 in
lemma pO:O fc cy 8 [ej,eb,ei]:=c4 ew gg 2510971353316 (B (G Jp) (B (G q5) (B Ue (B pN (B F7 (B (G Ci) (B (G Uf) V)))))))
lemma U9:I 22900901184 4095 4:=F 0x1d921b2dd4c751b5cb7df8e3 U5
lemma Cj:I 30064887552 4095 4:=F 0x18a61068f7117a2 U9
lemma pP:I 31138633536 4095 5:=F 0x45148750954a5cb8e3 Cf
lemma Ju:I 42540466176 4095 5:=F 0x19a1d921b2de4947a0 Jq
lemma Ug:I 31625054016 4095 5:=F 0x4874ca5095cb65c75d7e28e3 Ju
set_option maxHeartbeats 0 in
lemma pQ:O fc d5 8 [ej,em,eb,ei]:=c4 (a:=4095) ew fw 0x8a28e38a38a3 (B G6 (B U8 (B q5 (B Ci (B U9 (B Cj (B pP (B Ug V))))))))
lemma pR:O fc d5 8 [ej,eb,ei]:=b7 em pO (b8 pQ)
lemma pS:O fc d5 8 [eb,ei]:=b7 ej pM (b8 pR)
lemma pT:O fc d5 8 [eb]:=b7 ei pL (b8 pS)
lemma pU:O fc d5 8 []:=b7 eb pI (b8 pT)
lemma u8:I fc 4095 8:=C0 (h9 pU)
lemma Jv:I jq 4095 8:=F 0x20c39269e793818856897 u8
lemma t1:I gy 4095 8:=F lv Jv
lemma B5:I it 4095 8:=F lp t1
lemma F8:I 62277267072 4095 6:=F 0x18a61064e7117527a2 O4
lemma J5:I 323749056 4095 5:=F 13207159831 B1
lemma O6:I 6923904 4095 5:=F 0x18a49661064e711 J5
lemma J6:I lh 4095 5:=F 20842923421 O6
lemma Uh:I 2663040 4091 4:=F 0x30e6086ca794856 B0
lemma Ui:I 954437120 4091 6:=F 0x30b3d745d48a5dc60c B4
set_option maxHeartbeats 0 in
lemma pV:I 988524160 4091 8:=a5 (a7 ew gl 562964642 (a9 (B (G J6) (B (G O6) (B (G t5) (B Uh (B Ui V)))))))
lemma Ck:I ia 4091 8:=F 0x2c944f4e05625a35e175b pV
lemma Jw:I ko 4091 8:=F 0x6546956d6717 Ck
lemma Uj:I gw 4091 8:=F 0x20c3924e05245625a3818 Jw
lemma pW:I 14683648 2047 4:=F 0x19621729878a81888c Eg
lemma pX:I 55848206336 2047 4:=F 37600847873303 J3
lemma Uk:I kg 2047 8:=a5 (a7 fq fi 9320675 (a9 (B pW (B pX (B Jc (B J3 V))))))
lemma J7:I 13634816 3071 4:=F 8944976599 J3
lemma Ul:I 55848206336 3839 4:=F 37600847873303 J7
lemma pY:I 55834578176 3839 4:=F 0x2242a12e35235a45e1 J7
lemma Cl:I kh 3839 6:=a5 (a7 134217727 2080 2145 (a9 (B Ul (B pY V))))
lemma Jx:I kh 3071 6:=F 0x2232a12e4391517 Cl
lemma pZ:I kh 2047 6:=F 0x2152982d74128a4 Jx
set_option maxHeartbeats 0 in
lemma qA:O eo dg 10 []:=e6 [] (show I eo 2043 10 from a5 (a7 eg ee 38143412449 (a9 (B (G B5) (B (G F8) (B (G t5) (B (G Uj) (B (G Uk) (B (G pZ) V)))))))))
lemma x9:I jn 4095 5:=F 19852559779 J5
lemma Um:I 7456512 3837 4:=a5 <| c8 jj
lemma Un:I 53435436096 4015 4:=F 0x21924729f39e3cc42451d55f5a3 Um
lemma Uo:I kk 4015 4:=F 0x21925329f39d3d742351e5585a4 Um
lemma Jy:I 834931776 4015 5:=F 0x18b1d721d30b35339960c65869e t4
lemma Jz:I kj 4015 7:=F 0x19321925329f31839e3cc42461769d6df723 Zz
lemma Up:I 51118272 4031 4:=F 77908 v3
lemma Uq:I 587204800 4031 4:=F 0x21928739e40c81a888 C3
set_option maxHeartbeats 0 in
lemma Cm:I jf 4015 9:=a5 (a7 ew gg 2513118841123 (a9 (B (G x9) (B Un (B Uo (B Jy (B Jz (B (G Up) (B (G Uq) V)))))))))
lemma Ur:I gw 3579 9:=F lx Cm
lemma qB:O eo dr 10 [ee]:=c4 eg 32 32 (B Ur V)
lemma Us:I 91520 3071 4:=F 48949999769038 J7
lemma Ut:I 208000 3071 4:=F 0x21228e2d15115885ce J3
lemma Cn:I jm 4093 6:=a5 (a7 iv 32 33 (a9 (B C3 V)))
lemma Uu:I jl 4093 6:=F ku Cn
lemma qC:I ki 4093 6:=F 0x20c4e05245a3818 Uu
lemma Co:I ki 3071 6:=F 7905097184 qC
lemma Cp:I jl 3071 6:=F 0x2c94e05a35e18d5 Co
lemma Ka:I jm 3071 6:=F 20641281425 Cp
lemma Kb:I 13315200 3071 6:=F 33529862354 Co
lemma Uv:I 55834578176 3071 4:=F 36031090537953 J7
lemma Uw:I 53687094400 3071 4:=F 0x20c2c85245a35e0 J7
lemma Kc:I 5768576 3071 4:=F 7904252564 U6
set_option maxHeartbeats 0 in
lemma Kd:I 57996217728 3071 8:=a5 (a7 fg ee 35996448995 (a9 (B Uv (B Uw (B J7 (B Kc (B Cp (B Co V))))))))
set_option maxHeartbeats 0 in
lemma V0:I 57996438912 3071 9:=a5 (a7 fq ee 34939218212 (a9 (B Us (B Ut (B Ka (B Kb (B Jx (B Kd V))))))))
lemma Cq:I eo 3071 10:=a5 (a7 eg 32 32 (a9 (B V0 V)))
lemma qD:O eo dy 10 [eb,ee]:=e6 [eb,ee] (G Cq)
lemma qE:I 66572251008 3963 9:=a5 (a7 ja 32 32 (a9 (B Tn V)))
lemma qF:O eo dp 10 [eb,ei,ee]:=c4 eg 32 32 (B qE V)
lemma V1:I 937168320 4095 7:=a5 (a7 ja 2080 2081 (a9 (B K8 (B O3 V))))
lemma Cr:I 16510848 4095 7:=F 0x18a49661064e68f711752 V1
lemma qG:I 57811406144 2047 8:=F 0x24739b3d941d45e55385f Uk
lemma V2:I 57811406144 3839 8:=F 0x20c49f5245a35e169e qG
lemma Cs:I kg 3839 8:=F lw V2
set_option maxHeartbeats 0 in
lemma qH:O eo dd 10 [eh,eb,ei,ee]:=c4 eg ee 35996186913 (B (G B5) (B (G o8) (B (G Cl) (B (G Cr) (B (G Jw) (B (G Cs) V))))))
lemma Ke:I 60144451584 4095 3:=F 0x2562982d74128a4 Ce
lemma qI:I 49404370944 4095 5:=F 13124585376 Cf
lemma Ux:I 60144455168 4091 6:=F 0x1d02112d23623a34644d65177ca80b O5
lemma qJ:I 10737459840 4091 4:=F 53764541949856 B0
lemma Ct:I 47994552320 4091 6:=F 0x1d020f2d235c39b45e4d67e2 O5
lemma Kf:I 30072227584 4091 6:=F 0x45150954a5cb6896ca7578e3 Ct
lemma Cu:I 30072225792 4095 3:=F 0x44f5625a35e18d5 Ke
set_option maxHeartbeats 0 in
lemma qK:O eo cx 10 [eh,em,eb,ei,ee]:=c4 eg jr 0x268e5865863925866 (B (G Ke) (B (G B5) (B (G Cb) (B (G qI) (B Ux (B Jw (B qJ (B Uj (B Uh (B Kf (B (G Cu) V)))))))))))
lemma qL:O eo cx 10 [eh,eb,ei,ee]:=b7 em qH (b8 qK)
lemma qM:O eo cx 10 [eb,ei,ee]:=b7 eh qF (b8 qL)
lemma qN:O eo cx 10 [eb,ee]:=b7 ei qD (b8 qM)
lemma qO:O eo cx 10 [ee]:=b7 eb qB (b8 qN)
lemma Uy:O eo cx 10 []:=b7 ee qA (b8 qO)
lemma Kg:I 20401095872 4093 4:=F 13408535587 o9
lemma Uz:I jn 4093 6:=F 13408535587 U4
lemma Va:I kq 4093 7:=a5 (a7 fg gi 141472 (a9 (B Cn (B G5 (B o9 V)))))
lemma V3:I jk 4093 6:=F kt Uu
lemma Kh:I lj 4093 7:=a5 (a7 fg 32 32 (a9 (B U4 V)))
lemma Cv:I 302064768 4093 4:=a5 <| c8 511
set_option maxHeartbeats 0 in
lemma J8:I gb 4093 9:=a5 (a7 ew fu 0x24862862924924 (a9 (B G5 (B Mz (B By (B Kg (B Uz (B Va (B V3 (B Kh (B Cv V)))))))))))
lemma V4:I kp 4093 9:=F io J8
lemma J9:I iy 4093 9:=F ga J8
lemma Vb:I jf 4093 9:=F 54921361765476 J9
lemma Vc:I fh 4093 10:=a5 (a7 eg 2080 2080 (a9 (B V4 (B Vb V))))
lemma qP:I eo 4093 10:=F la Vc
lemma qQ:O eo dc 10 [ez]:=e6 [ez] qP
lemma V5:I 58902187392 3071 9:=F 58976800724062 V0
lemma qR:O fh (N 3039) 10 []:=e6 [] (show I fh 3039 10 from a5 (a7 eg 32 32 (a9 (B (G V5) V))))
lemma qS:O fh dl 10 [ei]:=c4 eg 32 32 (B Q7 V)
lemma qT:O fh dl 10 []:=b7 ei qR (b8 qS)
lemma Ki:I fh 4063 10:=h9 qT
lemma Cw:I fh 4087 10:=F 0x20c49f4e05245a35e169e Ki
lemma Kj:I eo 4087 10:=F la Cw
lemma Vd:I eo 4063 10:=F lr Kj
lemma qU:O eo dl 10 [4032,ez]:=e6 [4032,ez] Vd
lemma qV:O eo dk 10 [4032,ez,ek]:=e6 [4032,ez,ek] Kj
lemma qW:I eo 3967 10:=a5 (a7 eg 32 32 (a9 (B Bx V)))
lemma qX:O eo dn 10 [4032,ez,en,ek]:=e6 [4032,ez,en,ek] qW
lemma qY:O eo dj 10 [4032,ez,en,ek,eh]:=e6 [4032,ez,en,ek,eh] Cq
lemma qZ:O fh de 10 []:=e6 [] (G Cw)
lemma rA:O fh (N 3807) 10 [en]:=e6 [en] (G Ki)
lemma B6:I gn 4095 8:=F 0x24735a39b3d945e55385f B5
lemma F9:I jk 4095 5:=F kt C5
lemma Kk:I gb 4079 8:=F lq Ck
lemma V6:I kp 4079 8:=F io Kk
lemma Ve:I 56720624896 3839 6:=F 15489684574 Cl
set_option maxHeartbeats 0 in
lemma rB:O fh df 10 [en,ek]:=c4 eg ee 38143662369 (B (G B6) (B (G F9) (B (G V2) (B (G V1) (B (G V6) (B (G Ve) V))))))
lemma rC:O fh di 10 [en,el,ek]:=e6 [en,el,ek] (G Vc)
lemma Vf:I 40812150784 3839 4:=F 0x1941d52987a07e18a4 Q5
set_option maxHeartbeats 0 in
lemma rD:O fh cy 10 [4032,en,el,ek]:=c4 eg ee 40358791265 (B (G B6) (B V2 (B (G F9) (B (G C5) (B Ul (B Vf V))))))
lemma rE:O fh cy 10 [en,el,ek]:=b7 4032 rC (b8 rD)
lemma rF:O fh cy 10 [en,ek]:=b7 el rB (b8 rE)
lemma rG:O fh cy 10 [en]:=b7 ek rA (b8 rF)
lemma rH:O fh cy 10 []:=b7 en qZ (b8 rG)
lemma Kl:I fh 3839 10:=h9 rH
lemma Km:I eo 2047 10:=F 0x18a20c4a24e05245a35e161064e69271174f796 Kl
lemma rI:O eo db 10 [4032,ez,en,ek,eh,ei]:=e6 [4032,ez,en,ek,eh,ei] Km
lemma Kn:I it 3583 9:=F 0x18e1d020f2d24944d661064a68f7527a07e2 Y1
lemma rJ:O eo dq 10 [4032,ez,en,ek,eh,ei,ee]:=c4 eg 32 32 (B Kn V)
lemma rK:I km 3839 4:=F 0x3213d56246d87a2856 B0
lemma K0:I 7989120 4095 6:=F 0x2c944f7d48568978d5 F8
set_option maxHeartbeats 0 in
lemma rL:O eo cy 10 [4032,ez,en,ek,eh,eb,ei,ee]:=c4 eg gg 2441228736865 (B Cs (B Vf (B rK (B (G o8) (B (G C5) (B (G B5) (B (G K0) V)))))))
lemma G0:I ji 4095 5:=F 20943611299 O6
lemma V7:I 45097331328 4095 4:=F 0x18a20c3223603a4610660692 u7
lemma Cx:I 14913024 4095 4:=F 0x1d724b2d13583d17d684b8d1 V7
lemma Cy:I 22906406208 4095 5:=F 0x3213953c941b6236976cb813847 Ci
lemma Ko:I ky 4095 5:=F 0x19420828e49850c59260c68870f79680a890 Cy
lemma Vg:I 40358903808 4095 4:=F 0x19321529871e8a4 U9
lemma Vh:I 834931776 4095 4:=F 0x21925330b39d3d760c69e6d8 q5
lemma Kp:I 57811406144 4095 7:=a5 (a7 fq gi 141474 (a9 (B Vg (B U9 (B Vh V)))))
lemma Kq:I kg 4095 7:=F lw Kp
lemma Vi:I 13315250 4095 6:=a5 (a7 fg 32 32 (a9 (B t5 V)))
lemma Vj:I 23628088726 4095 6:=F 0x1432c93544174554e05a35e1 Vi
lemma Kr:I 23622411670 4095 6:=F 20641281425 Vj
lemma V8:I kq 4095 6:=F 0x5f08d1071e3211361 Kr
lemma Ks:I 24702092736 4095 6:=F io V8
lemma Cz:I 32220120960 4095 6:=F 6615033762 Ks
set_option maxHeartbeats 0 in
abbrev Sz:=[(47256354816,5),(7989120,7),(13315200,6),(jm,6),(ji,6),(ki,6),(jl,6),(14913024,5),(ky,6),(kg,8),(6923904,6),(it,9),(40812153216,5),(30064887552,5),(45097331328,5),(62277267072,7),(32220120960,7)]
abbrev oI:=i4 eo jo Sz d5
abbrev oL:=Ar eo jo kl eg fj
abbrev Ix:=k8 eg fj kw 10 [4032,ez,en,ek,eh,em,eb,ei,ee] eo oI
abbrev Bs:=Ix.flatMap (fun s=>r7 eo eg fj 9 (true,s))
abbrev Au:=Al eo jo kl eg fj 9
set_option maxHeartbeats 0 in
def rssProofgX:PLift ((Bs.take 11).all (Au)=true):=⟨by decide +kernel⟩
lemma gX:(Bs.take 11).all (Au)=true:=rssProofgX.down
set_option maxHeartbeats 0 in
def rssProofgY:PLift (((Bs.drop 11).take 54).all (Au)=true):=⟨by decide +kernel⟩
lemma gY:((Bs.drop 11).take 54).all (Au)=true:=rssProofgY.down
set_option maxHeartbeats 0 in
def rssProofgZ:PLift ((Bs.drop 65).all (Au)=true):=⟨by decide +kernel⟩
lemma gZ:(Bs.drop 65).all (Au)=true:=rssProofgZ.down
lemma iT:Bs.all (Au)=true:=Ej gX (v4 gY gZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR:Ix.all (oL 10)=true:=Y7 eo jo kl eg fj 7 Ix (by decide +kernel) iT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rM:O eo d5 10 [4032,ez,en,ek,eh,em,eb,ei,ee]:=Z3 (show p8 eo jo kl eg fj kw 10 Sz=true from by decide +kernel) (B (a:=4095) Cb (B K0 (B t5 (B o8 (B G0 (B Q4 (B C5 (B Cx (B Ko (B Kq (B O6 (B B5 (B U5 (B Cj (B V7 (B F8 (B Cz V))))))))))))))))) oR
lemma rN:O eo d5 10 [4032,ez,en,ek,eh,eb,ei,ee]:=b7 em rL (b8 rM)
lemma rO:O eo d5 10 [4032,ez,en,ek,eh,ei,ee]:=b7 eb rJ (b8 rN)
lemma rP:O eo d5 10 [4032,ez,en,ek,eh,ei]:=b7 ee rI (b8 rO)
lemma rQ:O eo d5 10 [4032,ez,en,ek,eh]:=b7 ei qY (b8 rP)
lemma rR:O eo d5 10 [4032,ez,en,ek]:=b7 eh qX (b8 rQ)
lemma rS:O eo d5 10 [4032,ez,ek]:=b7 en qV (b8 rR)
lemma rT:O eo d5 10 [4032,ez]:=b7 ek qU (b8 rS)
lemma rU:O eo d5 10 [ez]:=b7 4032 qQ (b8 rT)
lemma rV:O eo d5 10 []:=b7 ez Uy (b8 rU)
lemma rW:I eo 4095 10:=C0 (h9 rV)
lemma Kt:I fh 4095 10:=F gk rW
lemma K1:I il 3835 8:=a5 (a7 fx 32 34 (a9 (B t4 V)))
lemma V9:I il 3823 8:=F 0x18a31c35a39b3d9 K1
lemma Vk:I jy 2031 8:=F gq V9
lemma O7:I 31625170944 3071 6:=F jp F7
lemma Ku:I 42530245056 2047 6:=F 0x3073893c840c6da71e8608a4 O7
lemma Vl:I 49073541120 2047 6:=F 17489324196 O7
lemma Vm:I 956538432 2047 6:=F gq F7
lemma Vn:I jf 4079 8:=F 0x20c49f4e05245a369e818 V6
lemma W0:I 973319808 4095 6:=F 0x20c3924da51e55c59d K0
lemma Vo:I 30534649600 4091 6:=F 0x45150954a5cb75d8e3 Ct
lemma Vp:I 47983017984 4095 3:=F 0x41251b55c59e8a4 Cu
lemma Vq:I jh 2047 6:=F 0x18a61064e68f7527a2 Ku
set_option maxHeartbeats 0 in
lemma rX:O jd dg 9 []:=e6 [] (show I jd 2043 9 from a5 (a7 eu gl 580266146 (a9 (B (G W0) (B (G Vo) (B (G F8) (B (G Vp) (B (G Vq) V))))))))
lemma rY:O jd cx 9 [ee]:=c4 eu 32 32 (B Ck V)
lemma rZ:O jd cx 9 []:=b7 ee rX (b8 rY)
lemma Vr:I jd 4091 9:=h9 rZ
lemma Vs:I ir 4079 9:=F 0x24735a39b3d941d45e6cd85f Vr
lemma Vt:I ir 3835 10:=a5 (a7 eu 32 32 (a9 (B U1 V)))
lemma Vu:I 1056698240 2031 10:=F gf Vt
lemma Kv:I gy 4087 9:=F 0x39249f5245625e169e Eh
lemma sA:O fa de 11 []:=e6 [] (show I fa 3831 11 from a5 (a7 ef 32 33 (a9 (B (G Kv) V))))
lemma Da:I fc 4063 9:=F jp Na
lemma sB:O fa (N 3807) 11 [en]:=c4 ef 32 33 (B (G Da) V)
lemma Db:I 766955520 3839 6:=F 17437382427 B4
lemma Kw:I 22906406208 4079 6:=F 0x1d921b2dd4c751b5cb6537577df8e3 Cg
lemma Vv:I 40358906176 4079 6:=F 0x1d921b2de4d36477df Cg
lemma Kx:I 630458688 4095 3:=F 0x21525329839b3d941e54758c B2
set_option maxHeartbeats 0 in
lemma sC:O fa df 11 [en,ek]:=c4 ef fv 0x9e79249248a2922 (B (G V2) (B (G Ve) (B (G t1) (B (G u8) (B (G F7) (B (G Db) (B (G Kw) (B (G Vv) (B (G Tz) (B (G Kx) V))))))))))
lemma sD:O fa di 11 [en,el,ek]:=c4 ef 32 33 (B (G Na) V)
lemma Vw:I 41886316992 4093 7:=a5 (a7 ey 32 32 (a9 (B O5 V)))
lemma Vx:I 48330365760 4091 7:=F 0x18d1d020f2d234a4d67e2 Vw
set_option maxHeartbeats 0 in
lemma sE:O fa dd 11 [4032,en,el,ek]:=c4 ef fw 0x9249228e2922 (B (G Cs) (B (G Cl) (B (G u8) (B (G Vx) (B (G t1) (B (G Kf) (B (G Db) (B (G F7) V))))))))
lemma sF:I 39738146816 3839 4:=F 0x19f2242a1793818895 Eg
set_option maxHeartbeats 0 in
lemma sG:O fa cy 11 [4032,ez,en,el,ek]:=c4 ef ee 41382717602 (B Cs (B (G u8) (B V2 (B sF (B (G t1) (B Ue V))))))
lemma sH:O fa cy 11 [4032,en,el,ek]:=b7 ez sE (b8 sG)
lemma sI:O fa cy 11 [en,el,ek]:=b7 4032 sD (b8 sH)
lemma sJ:O fa cy 11 [en,ek]:=b7 el sC (b8 sI)
lemma sK:O fa cy 11 [en]:=b7 ek sB (b8 sJ)
lemma sL:O fa cy 11 []:=b7 en sA (b8 sK)
lemma O8:I fa 3839 11:=h9 sL
lemma O9:I fa 2047 11:=F 0x20c39249f5245625a35e169e O8
set_option maxHeartbeats 0 in
lemma sM:O er dz 13 [eh,eb]:=c4 ec gp 0x218a39269a69249229a6 (B (G O4) (B (G F6) (B (G Kt) (B (G B6) (B (G t1) (B Vk (B (G Ku) (B (G Vl) (B (G Vm) (B (G Vn) (B (G Vs) (B Vu (B (G O9) V)))))))))))))
lemma Ky:I gn 4031 9:=F 0x19a1d921b2de4947a0 Y1
lemma Vy:I 40358903808 4015 5:=F 0x1981e421e31335f399615661 t4
lemma Dc:I 352408896 4015 4:=a5 <| c8 jj
lemma Vz:I 22900985856 4015 4:=F 0x19f2232a139169d Dc
lemma Wa:I 22900901184 4015 5:=F 0x18b1e321d30b35f39961d661 t4
lemma Wb:I 630607872 4015 4:=F 0x19321529841271e Dc
lemma Dd:I kr 4015 7:=F 0x3213c941b6236cb847 Nj
lemma Wc:I 835132480 4015 7:=F 0x20c39269e793818897 Dd
lemma Wd:I kn 4015 7:=F 0x19321529841271e8a4 Dd
lemma We:I iy 4015 9:=F 0x78d7ce8918d2 Cm
lemma Kz:I ia 3579 9:=F 0x18a2c94a24e05a35e161064e71174f79c7ce8918db Cm
lemma Wf:I gb 4015 9:=F lq Kz
set_option maxHeartbeats 0 in
lemma Wg:I fl 4015 12:=a5 (a7 ef fs 0x9228a49249e69e69a2 (a9 (B (G Ky) (B Jy (B Vy (B Vz (B Wa (B Wb (B Wc (B Wd (B Dd (B We (B Wf (B Jz V))))))))))))))
lemma sN:O er (N 4015) 13 [eh,eb,ee]:=c4 ec 32 32 (B Wg V)
lemma La:I 7633662400 4063 7:=F 19550496015 K7
lemma P0:I ll 4095 5:=a5 <| c8 jj
lemma P1:I 318846163 4095 6:=a5 (a7 gv 32 32 (a9 (B B1 V)))
lemma W1:I 29444015808 4095 6:=F 0x2204a11c1a029a31f360419623 P1
lemma De:I 7190208 4095 6:=F 0x1304710d19428e31634a41061764a710 P1
lemma Df:I 28991141568 4095 6:=F 81316084589987 De
set_option maxHeartbeats 0 in
lemma B7:I 29444126400 4095 8:=a5 (a7 fq fw 0x8e18628a28a2 (a9 (B J6 (B P0 (B B1 (B x9 (B G0 (B W1 (B Df (B G6 V))))))))))
lemma sO:I 20401095872 4063 4:=F 2132000 Q8
lemma sP:I 27917289088 4063 4:=F 27084205991968 Q8
lemma Wh:I 15267324800 4063 7:=F 0x18a49c4da51b61064e68f7a2 K7
set_option maxHeartbeats 0 in
lemma sQ:O ex dl 10 []:=e6 [] (show I ex 4063 10 from a5 (a7 eg ee 34940016738 (a9 (B La (B (G B7) (B sO (B sP (B Wh (B Da V)))))))))
lemma Wi:I 10737459840 3967 4:=F 0x18e1d061064a7a07e2 m4
lemma Wj:I 27917289088 3967 4:=F 1615778 Q5
lemma Lb:I ji 3967 6:=F 0x18a61064e7117a2 O2
lemma Wk:I lm 3967 4:=F 6880596572 C6
lemma Wl:I li 3967 4:=F 0x19a1dd25c61d64b C6
lemma Wm:I 167813760 3967 4:=F 0x1a05c18e1d061064a v3
lemma Wn:I 50344128 3967 4:=F 963366199769 v3
lemma Wo:I 45760 3967 4:=F 1192022606 Jk
lemma Wp:I 79040 3967 4:=F 1192284814 Bw
lemma Lc:I ka 3967 6:=F 32438544529 O2
lemma Wq:I lh 3967 6:=F 20842923421 Bz
set_option maxHeartbeats 0 in
lemma W2:I jz 3967 8:=a5 (a7 fg fw 0x8618e38e38e3 (a9 (B Wk (B Wl (B Wm (B Wn (B Wo (B Wp (B Lc (B Wq V))))))))))
set_option maxHeartbeats 0 in
lemma Dg:I 29444126400 3967 9:=a5 (a7 fq gg 2236110489892 (a9 (B Wi (B Ca (B Q5 (B Wj (B O2 (B Lb (B W2 V)))))))))
lemma Dh:I 460175040 3967 9:=F 0x7937d4856897 Dg
lemma Wr:I js 3967 10:=a5 (a7 eg 32 32 (a9 (B Dh V)))
lemma Ld:I ex 3967 10:=F kz Wr
lemma sR:O ex dp 10 []:=e6 [] (G Ld)
lemma sS:O ex dr 10 [eh]:=c4 eg 32 32 (B Kz V)
lemma Ws:I il 3567 8:=a5 (a7 fx 32 32 (a9 (B Cd V)))
lemma Le:I il 4027 8:=F 0x18a31c35a39b3d9 Ws
lemma sT:O ex dm 10 [eh,eb]:=c4 eg 32 33 (B Le V)
lemma sU:O ex dd 10 [ej,eh,eb]:=c4 eg 32 33 (B K1 V)
lemma Wt:I 79040 4091 4:=F 6662460046 o9
lemma G1:I 3728256 4095 4:=F 0x2c944f7d48568d5 V7
lemma Di:I 6817408 4087 4:=F 6197541513295435 v3
lemma Lf:I 30072227584 4095 5:=F 0x18a49661068f7117a2 Cy
lemma sV:I ko 4087 8:=a5 (a7 ew fi 9058530 (a9 (B (G C5) (B (G G1) (B Di (B (G Lf) V))))))
lemma Dj:I gb 4091 8:=F 0x24735a39b3d941d4da51b54d59d85f sV
set_option maxHeartbeats 0 in
lemma sW:O ex cx 10 [ej,eh,em,eb]:=c4 eg gg 2303805757732 (B (G J6) (B (G G0) (B (G u8) (B (G B7) (B Wt (B Ck (B Dj V)))))))
lemma sX:O ex cx 10 [ej,eh,eb]:=b7 em sU (b8 sW)
lemma sY:O ex cx 10 [eh,eb]:=b7 ej sT (b8 sX)
lemma sZ:O ex cx 10 [eh]:=b7 eb sS (b8 sY)
lemma tA:O ex cx 10 []:=b7 eh sR (b8 sZ)
lemma Lg:I ex 4091 10:=h9 tA
lemma Dk:I ex 4079 10:=F ly Lg
lemma tB:O ex da 10 [ek]:=e6 [ek] Dk
lemma tC:O ex cx 10 [el,ek]:=e6 [el,ek] Lg
lemma Wu:I ia 4093 9:=F jb J8
lemma tD:I ex 4093 10:=a5 (a7 eg 2080 2080 (a9 (B J8 (B Wu V))))
lemma tE:O ex dc 10 [ez,el,ek]:=e6 [ez,el,ek] tD
lemma tF:O ex dn 10 [4032,ez,el,ek]:=e6 [4032,ez,el,ek] Ld
lemma Lh:I jk 3071 6:=F kt Cp
lemma Li:I jz 3071 7:=a5 (a7 fg 2080 2145 (a9 (B (G J6) (B (G B1) V))))
set_option maxHeartbeats 0 in
lemma Lj:I ex 3071 10:=a5 (a7 eg fw 0x8a38e1864923 (a9 (B O7 (B (G G0) (B (G x9) (B Ch (B (G B7) (B Lh (B Ka (B Li V))))))))))
lemma tG:O ex dj 10 [4032,ez,el,ek,eh]:=e6 [4032,ez,el,ek,eh] Lj
lemma P2:I 234939264 4095 4:=F 20842657116 G1
lemma B8:I il 4095 6:=a5 (a7 fx fi 8788064 (a9 (B P0 (B q5 (B P2 (B u7 V))))))
lemma Wv:I 117469639 4095 5:=F 0xc218d20f24e3c86da U7
lemma Ww:I 234939278 4095 5:=F 0x1831db2cf4824da51b5ce7847dc80a8d0 Jq
lemma Lk:I lk 4095 7:=a5 (a7 fq fi 8788064 (a9 (B B8 (B U7 (B Wv (B Ww V))))))
lemma W3:I 16357848000 4095 7:=F 2131915051234 Lk
lemma Dl:I 503441280 4095 6:=F 85371523548573 K0
set_option maxHeartbeats 0 in
lemma tH:O ex cy 10 [4032,ez,el,ek,eh,ei]:=c4 eg fv 0x8e38e3924965862 (B (G W3) (B (G u8) (B (G P2) (B (G u7) (B (G o8) (B (G F9) (B (G B8) (B F7 (B (G B3) (B (G Dl) V))))))))))
lemma tI:O ex du 10 [4032,ez,el,ek,eh,em,ei]:=c4 eg 32 32 (B U2 V)
lemma Ll:I fc 3583 9:=F 0x18a31c39b3d941d7a2 U2
lemma tJ:O ex dq 10 [4032,ez,el,ek,ej,eh,em,ei]:=c4 eg 32 32 (B Ll V)
set_option maxHeartbeats 0 in
lemma tK:O ex d5 10 [4032,ez,el,ek,ej,eh,em,eb,ei]:=c4 (a:=4095) eg gp 0x23921924924923921962 (B W3 (B G6 (B u8 (B B1 (B W1 (B F9 (B P0 (B x9 (B J6 (B G0 (B B7 (B o8 (B V8 V)))))))))))))
lemma tL:O ex d5 10 [4032,ez,el,ek,ej,eh,em,ei]:=b7 eb tJ (b8 tK)
lemma tM:O ex d5 10 [4032,ez,el,ek,eh,em,ei]:=b7 ej tI (b8 tL)
lemma tN:O ex d5 10 [4032,ez,el,ek,eh,ei]:=b7 em tH (b8 tM)
lemma tO:O ex d5 10 [4032,ez,el,ek,eh]:=b7 ei tG (b8 tN)
lemma tP:O ex d5 10 [4032,ez,el,ek]:=b7 eh tF (b8 tO)
lemma tQ:O ex d5 10 [ez,el,ek]:=b7 4032 tE (b8 tP)
lemma tR:O ex d5 10 [el,ek]:=b7 ez tC (b8 tQ)
lemma tS:O ex d5 10 [ek]:=b7 el tB (b8 tR)
lemma tT:O ex d5 10 []:=b7 ek sQ (b8 tS)
lemma W4:I ex 4095 10:=C0 (h9 tT)
lemma W5:I js 4095 10:=F 0x20c39269e7937d4818856897 W4
lemma Lm:I 1005563904 3071 7:=a5 (a7 ke 32 32 (a9 (B B4 V)))
lemma Ln:I 369100160 3071 4:=F 0x1dd21b29a4da51b59d U6
lemma Lo:I 22906404864 4095 3:=F 0x19f2232a131339741569d Jp
set_option maxHeartbeats 0 in
lemma Wx:I kp 3055 9:=a5 (a7 ew ee 40341747874 (a9 (B (G Lh) (B (G Kw) (B (G J5) (B (G x9) (B (G Ln) (B (G Lo) V))))))))
lemma Wy:I 33814218688 3055 10:=a5 (a7 eu 32 32 (a9 (B Wx V)))
lemma tU:I 64356093632 3055 10:=F 0x20c49f4e05245625a369e818 Wy
lemma Wz:I fa 3071 11:=F 0x19f2232622a12e439151769d O8
set_option maxHeartbeats 0 in
lemma tV:O er (N 3055) 13 [ej,eh,eb,ee]:=c4 ec jr 0x218a29629638a69e7 (B (G x9) (B (G J5) (B (G O7) (B (G W5) (B (G V5) (B (G Li) (B (G Dk) (B (G Lm) (B tU (B Wy (B (G Wz) V)))))))))))
lemma Xa:I 664537536 3839 6:=F 0x3073c840944c5545956da71b B4
lemma Xb:I ia 3823 9:=F jb U1
lemma Xc:I 937393600 4079 9:=F 0x20c24735a39e3d941d45b6cd7d48188538978d5 Vr
set_option maxHeartbeats 0 in
lemma tW:O er df 13 [ej,eh,eb,ei,ee]:=c4 ec gp 0x238e49218a49a69a69a4 (B V9 (B (G F7) (B (G B3) (B (G Db) (B (G O3) (B (G Xa) (B (G B6) (B (G Kl) (B (G O8) (B (G V6) (B (G t1) (B Xb (B (G Xc) V)))))))))))))
lemma tX:I et 3567 10:=a5 (a7 ed 32 33 (a9 (B Ws V)))
lemma tY:O et (N 3567) 9 []:=e6 [] (Nk (by decide) (tX))
lemma Dm:I gm 3835 9:=a5 (a7 ey 32 32 (a9 (B K1 V)))
lemma Lp:I gm 3823 9:=F 0x18e1d020f24d31a35c39b3d94944d6 Dm
lemma Xd:I 46892497600 2031 9:=F lu Lp
lemma tZ:O et dz 9 [eb]:=c4 ed 32 31 (B Xd V)
lemma uA:I il 3951 8:=a5 (a7 fx 32 32 (a9 (B Jm V)))
lemma uB:O et (N 3951) 9 [eb,ee]:=c4 ed 32 32 (B uA V)
lemma Xe:I 357827904 4015 4:=F 13207426071 Dc
lemma Dn:I gu 4015 8:=a5 (a7 ey gi 145635 (a9 (B (G Cc) (B (G Ee) (B Xe V)))))
lemma Xf:I 42530404800 4015 8:=F 0x19f2242602a131f38c3c842449f51254e58c69e6da71e Dn
lemma uC:O et (N 4015) 9 [eh,eb,ee]:=c4 ed 32 32 (B Xf V)
lemma uD:O et df 9 [ej,eh,eb,ee]:=c4 ed 32 32 (B V9 V)
lemma uE:O et da 9 [ej,eh,em,eb,ee]:=c4 ed 0 0 V
lemma uF:O et da 9 [ej,eh,eb,ee]:=b7 em uD (b8 uE)
lemma uG:O et da 9 [eh,eb,ee]:=b7 ej uC (b8 uF)
lemma uH:O et da 9 [eb,ee]:=b7 eh uB (b8 uG)
lemma uI:O et da 9 [eb]:=b7 ee tZ (b8 uH)
lemma uJ:O et da 9 []:=b7 eb tY (b8 uI)
lemma uK:I 49073544000 3579 8:=F 0x1a222425f2a131c39e3d941b49f50c5625a469271e Dn
lemma uL:O et dr 9 [el]:=c4 ed 32 32 (B uK V)
lemma uM:I jh 3963 7:=F 0x1a12cf4a05085ce62468f7527a280a8d0 X8
lemma uN:O et dp 9 [el,eb]:=c4 ed 32 33 (B uM V)
lemma Lq:I jy 2043 8:=F gq K1
lemma uO:O et dg 9 [el,eh,eb]:=c4 ed 32 32 (B Lq V)
lemma uQ:O et dm 9 [el,eh,eb,ee]:=c4 ed 32 32 (B Le V)
lemma uR:O et dd 9 [el,ej,eh,eb,ee]:=c4 ed 32 32 (B K1 V)
lemma uS:O et cx 9 [el,ej,eh,em,eb,ee]:=c4 ed 0 0 V
lemma uT:O et cx 9 [el,ej,eh,eb,ee]:=b7 em uR (b8 uS)
lemma uU:O et cx 9 [el,eh,eb,ee]:=b7 ej uQ (b8 uT)
lemma uV:O et cx 9 [el,eh,eb]:=b7 ee uO (b8 uU)
lemma uW:O et cx 9 [el,eb]:=b7 eh uN (b8 uV)
lemma uX:O et cx 9 [el]:=b7 eb uL (b8 uW)
lemma uY:I 42530404800 3965 8:=F 0x1a022425f2a131a39e3d941b48e51255a59e60868c6e0724 Dn
lemma uZ:O et (N 3965) 9 [ez,el]:=c4 ed 32 32 (B uY V)
lemma vA:I jy 2045 8:=F 0x18d1d024e2d265c Lq
lemma vB:O et (N 2045) 9 [ez,el,eh]:=c4 ed 32 32 (B vA V)
lemma vC:I jh 3581 7:=F 0x1a120f2cf4a25105ca62469274f7a080e8c8 X8
lemma vD:O et (N 3581) 9 [ez,el,eh,ee]:=c4 ed 32 33 (B vC V)
lemma Xg:I il 3837 8:=F 0x18d1d020f24e65c K1
lemma vE:O et di 9 [ez,el,eh,eb,ee]:=c4 ed 32 32 (B Xg V)
lemma vF:O et dc 9 [ez,el,eh,em,eb,ee]:=c4 ed gi 149796 (B Ub (B By (B F5 V)))
lemma vG:O et dc 9 [ez,el,eh,eb,ee]:=b7 em vE (b8 vF)
lemma vH:O et dc 9 [ez,el,eh,ee]:=b7 eb vD (b8 vG)
lemma vI:O et dc 9 [ez,el,eh]:=b7 ee vB (b8 vH)
lemma vJ:O et dc 9 [ez,el]:=b7 eh uZ (b8 vI)
lemma vK:I 50164067200 4063 8:=F 0x1a02622a12e430e40f6086e270976479a89b aD
lemma vL:O et dl 9 [4032,ez,el]:=c4 ed 2080 2081 (B La (B vK V))
lemma vM:O gm df 8 []:=e6 [] (Nk (by decide) (Lp))
lemma Lr:I 221564928 3831 5:=F 0x18d1d020f31335639565c t4
lemma vN:I 3728256 3831 5:=F 0x18a316354395610654695 t4
lemma vO:I 119275968 3831 5:=F 13207159701 t4
lemma vQ:O gm de 8 [el]:=c4 ey gi 141474 (B Lr (B vN (B vO V)))
lemma vR:O gm dd 8 [en,el]:=e6 [en,el] (Nk (by decide) (Dm))
lemma B9:I 221564928 4095 4:=F 0x1d921b25c34d4d3 G1
lemma W6:I 119275968 4095 4:=F 13207159701 u7
lemma vS:O gm cy 8 [ez,en,el]:=c4 ey fi 8796387 (B (G B9) (B (G G1) (B (G W6) (B (G B8) V))))
lemma vT:O gm cy 8 [en,el]:=b7 ez vR (b8 vS)
lemma vU:O gm cy 8 [el]:=b7 en vQ (b8 vT)
lemma vV:O gm cy 8 []:=b7 el vM (b8 vU)
lemma Do:I gm 3839 8:=h9 vV
lemma Xh:I 46892497600 2047 8:=F lu Do
lemma vW:O et db 9 [4032,ez,el,ek]:=c4 ed 32 32 (B Xh V)
lemma W7:I jy 4095 6:=F gq B8
set_option maxHeartbeats 0 in
lemma vX:O et d5 9 [4032,ez,el,ek,ee]:=c4 (a:=4095) ed ee 36012968228 (B q5 (B u7 (B P2 (B B8 (B W7 (B W3 V))))))
lemma vY:O et d5 9 [4032,ez,el,ek]:=b7 ee vW (b8 vX)
lemma vZ:O et d5 9 [4032,ez,el]:=b7 ek vL (b8 vY)
lemma wA:O et d5 9 [ez,el]:=b7 4032 vJ (b8 vZ)
lemma wB:O et d5 9 [el]:=b7 ez uX (b8 wA)
lemma wC:O et d5 9 []:=b7 el uJ (b8 wB)
lemma Dp:I et 4095 9:=C0 (h9 wC)
lemma W8:I fo 4095 9:=F 0x20c39269e7937d48188568d5 Dp
lemma wD:O kb dh 9 []:=e6 [] (show I kb 3838 9 from a5 (a7 fp 32 31 (a9 (B aI V))))
lemma wE:O kb cy 9 [63]:=c4 fp 32 32 (B Do V)
lemma wF:O kb cy 9 []:=b7 63 wD (b8 wE)
lemma wG:I kb 3839 9:=h9 wF
lemma wH:I 46903769792 2047 9:=F 0x130540980d620c39249f4e052456269e wG
lemma wI:I 664537536 3831 7:=F 0x30738c3c844969e6da7938188548d5 Ef
lemma wJ:I 766955520 3831 7:=F 0x39269e7938188568d5 Ef
lemma wK:O fo de 10 []:=e6 [] (show I fo 3831 10 from a5 (a7 ed fi 9054369 (a9 (B (G Do) (B wI (B wJ (B aM V)))))))
lemma wL:O fo df 10 [en]:=c4 ed 32 33 (B V9 V)
lemma wM:O fo dd 10 [en,el]:=c4 ed 32 32 (B Dm V)
lemma wN:O fo di 10 [ez,en,el]:=c4 ed 32 33 (B Xg V)
lemma wO:I ky 3839 6:=F 0x1d52cf3587d680a8d0 O5
lemma Xi:I 221565760 3839 5:=a5 (a7 fx 2080 2080 (a9 (B (G B9) (B (G q5) V))))
lemma Dq:I gu 3839 7:=a5 (a7 ey gi 133218 (a9 (B (G B9) (B Xi (B F7 V)))))
lemma wP:I 784001920 3839 7:=F 0x19421525629830e41249a51b55c59e60870c Dq
lemma wQ:I 664697280 3839 7:=F 0x1932152542983133953c840c54e5926da71e Dq
lemma wR:I 766958400 3839 7:=F 0x19321525629841258c71e Dq
lemma Xj:I 11717376 4095 3:=F 0x21525629841258c B2
lemma Xk:I 749912064 4095 3:=F 0x21525629841251b55c59e B2
lemma wS:I 630607872 4095 3:=F 0x21525329839b3d941e51b54d592 B2
set_option maxHeartbeats 0 in
abbrev Ta:=[(gm,9),(218157888,5),(117469632,5),(234939264,5),(221564928,5),(119275968,5),(il,7),(10119552,4),(647498112,4),(3728256,5),(ky,7),(664537536,7),(766955520,7),(784001920,8),(664697280,8),(766958400,8),(11717376,4),(630458688,4),(749912064,4),(630607872,4)]
def Sx:List H:=[⟨3008,0x3ffc000000ff,0x1c30c1c0c1c31c00004441077,0x3ffc00000088,0x1c30c1c0c1c31fffc04441088,0x1c30c1c0c1c31c00004441000,jw,0,jw,0x41041040041041041040041041⟩,⟨0x2f000,0x3ffc0000000ff00,0x61c306070e000031c4090e780,0x3ffc00000001800,0x61c306070e3ffc31c40901880,0x61c306070e000031c40900080,kv,0,kv,0x41001041041001040041001041041⟩,⟨0xbc0000,0xfffffffc00000003ff0000,0x8200000000042042001290000,0xfffffffc00000002d60000,0x820fffffffc42042002d60000,0x8200000000042042000000000,0x1000041040,0,0x1000041040,0x41041041041041041040041000001⟩,⟨0x2f000000,0xfff00000000000003fc000000,0xc38383038c38c3ba020808,0xfff0000000000000044000000,0xfffc38383038c38c046020808,0xc38383038c38c002020808,kx,0,kx,0x41040041041040001001041041041⟩,⟨0x1041040,0x3fc0fc0fc00030f0f,0x4080800080080088020808,0x3fc0fc0fc00010707,0x408083fc8fc8fc88010707,0x4080800080080088000000,kf,0,kf,0x40040041001040000001041001041⟩,⟨0x2082080,0x3f0003fc03f000003c0cf000,0x400404000400400004041011,0x3f0003fc03f000003808e000,0x7f0407fc07f040003808e011,0x400404000400400000000011,jv,0,jv,0x1040041041041040041001⟩,⟨0x8208200,0xfc003fc0000003f03c03000f0,0x82000204000000840104280,0xfc003fc0000003f0380200070,0xfc823fc2040003f0b80204270,0x82000204000000800004200,jx,0,jx,0x1001040041001040001001040041⟩,⟨0x20820800,0xfc00000000000003c00000,0x51202524a9229229222c08444,0xfc00000000000001000000,0x512fe524a9229229221008444,0x51202524a9229229220008444,0x40001041041041,0,0x40001041041041,0x41041041041041001040000000000⟩]
set_option maxHeartbeats 0 in
lemma iO:Sx=i4 fo kc Ta cy:=by decide +kernel
abbrev oM:=Ar fo kc lf ed ev
abbrev Iy:=k8 ed ev ju 10 [4032,ez,en,el] fo Sx
abbrev F0:=Iy.flatMap (fun s=>r7 fo ed ev 9 (true,s))
abbrev E5:=Al fo kc lf ed ev 9
set_option maxHeartbeats 0 in
def rssProofhC:PLift ((F0.take 5).all (E5)=true):=⟨by decide +kernel⟩
lemma hC:(F0.take 5).all (E5)=true:=rssProofhC.down
set_option maxHeartbeats 0 in
def rssProofhE:PLift (((F0.drop 5).take 6).all (E5)=true):=⟨by decide +kernel⟩
lemma hE:((F0.drop 5).take 6).all (E5)=true:=rssProofhE.down
set_option maxHeartbeats 0 in
def rssProofhH:PLift (((F0.drop 11).take 2).all (E5)=true):=⟨by decide +kernel⟩
lemma hH:((F0.drop 11).take 2).all (E5)=true:=rssProofhH.down
set_option maxHeartbeats 0 in
def rssProofhI:PLift (((F0.drop 13).take 6).all (E5)=true):=⟨by decide +kernel⟩
lemma hI:((F0.drop 13).take 6).all (E5)=true:=rssProofhI.down
set_option maxHeartbeats 0 in
def rssProofhJ:PLift (((F0.drop 19).take 8).all (E5)=true):=⟨by decide +kernel⟩
lemma hJ:((F0.drop 19).take 8).all (E5)=true:=rssProofhJ.down
set_option maxHeartbeats 0 in
def rssProofhM:PLift (((F0.drop 27).take 11).all (E5)=true):=⟨by decide +kernel⟩
lemma hM:((F0.drop 27).take 11).all (E5)=true:=rssProofhM.down
set_option maxHeartbeats 0 in
def rssProofhO:PLift ((F0.drop 38).all (E5)=true):=⟨by decide +kernel⟩
lemma hO:(F0.drop 38).all (E5)=true:=rssProofhO.down
lemma iU:F0.all (E5)=true:=Ej hC (v4 hE (v4 hH (v4 hI (v4 hJ (v4 hM hO)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:Iy.all (oM 10)=true:=Y7 fo kc lf ed ev 7 Iy (by decide +kernel) iU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wT:O fo cy 10 [4032,ez,en,el]:=On iO (show p8 fo kc lf ed ev ju 10 Ta=true from by decide +kernel) (B (a:=3839) Do (B (G q5) (B (G u7) (B (G P2) (B (G B9) (B (G W6) (B (G B8) (B (G Jr) (B (G Js) (B (G G1) (B wO (B Xa (B Db (B wP (B wQ (B wR (B (G Xj) (B (G Kx) (B (G Xk) (B (G wS) V)))))))))))))))))))) oS
lemma wU:O fo cy 10 [ez,en,el]:=b7 4032 wN (b8 wT)
lemma wV:O fo cy 10 [en,el]:=b7 ez wM (b8 wU)
lemma wW:O fo cy 10 [en]:=b7 el wL (b8 wV)
lemma wX:O fo cy 10 []:=b7 en wK (b8 wW)
lemma Xl:I fo 3839 10:=h9 wX
lemma Xm:I et 2047 10:=F 0x20c39249f4e05245625e169e Xl
set_option maxHeartbeats 0 in
lemma wY:O fk db 11 []:=e6 [] (show I fk 2047 11 from a5 (a7 ef ee 34922178722 (a9 (B (G B5) (B (G t1) (B (G B6) (B (G W8) (B wH (B Xm V)))))))))
lemma Xn:I gy 3583 9:=F 0x1a225f2a12e431c3d941b45e49659570f Q2
lemma wZ:O fk dq 11 [ee]:=c4 ef 2080 2145 (B Xn (B Kn V))
lemma xA:O fk dn 11 [eb,ee]:=c4 ef 2080 2145 (B Bx (B Y1 V))
lemma xB:I gy 4031 9:=F lv Q2
lemma xC:O fk du 11 [eh,eb,ee]:=c4 ef 2080 2145 (B Ky (B xB V))
lemma Ls:I gn 4087 9:=F 0x20c49f4e05245e169e Q7
lemma xD:O fk dk 11 [ej,eh,eb,ee]:=c4 ef 32 33 (B Ls V)
lemma xE:O fk dl 11 [en,ej,eh,eb,ee]:=c4 ef 32 33 (B Q7 V)
lemma xF:O fk cy 11 [en,ek,ej,eh,eb,ee]:=c4 ef 32 32 (B Xl V)
lemma Xo:I 44711448576 4095 4:=F 17489324196 G6
lemma Lt:I 38168168640 4095 4:=F 0x1e421e4df5195c781a U5
lemma xG:O fm dq 9 []:=e6 [] (show I fm 3583 9 from a5 (a7 ed 32 31 (a9 (B Ll V))))
lemma xH:O fm du 9 [eb]:=c4 ed 32 31 (B U2 V)
lemma Lu:I 31632773120 3071 7:=F 0x19f2232622a139151769d Dq
lemma xI:I 27269632000 3071 5:=F 0x19f22326239151769d Xi
lemma xJ:O gu de 7 []:=e6 [] (show I gu 3831 7 from a5 (a7 ey 32 33 (a9 (B Lr V))))
lemma xK:I ln 4031 4:=F 0x18d1d065c7937d6 m4
lemma xL:O gu (N 4023) 7 [em]:=c4 ey 32 34 (B (G xK) V)
lemma xM:O gu dk 7 [ej,em]:=c4 ey 32 34 (B (G J4) V)
lemma xN:O gu dk 7 [em]:=b7 ej xL (b8 xM)
lemma xO:O gu dk 7 []:=b7 em xJ (b8 xN)
lemma Xp:I gu 4087 7:=h9 xO
set_option maxHeartbeats 0 in
lemma xP:O fm (N 3063) 9 [ej,eb]:=c4 ed gi 137441 (B (G Lu) (B (G xI) (B (G Xp) V)))
lemma xQ:O fm dj 9 [en,ej,eb]:=c4 ed 32 32 (B Ch V)
lemma xR:O fm dj 9 [ej,eb]:=b7 en xP (b8 xQ)
set_option maxHeartbeats 0 in
lemma xS:O fm de 9 [ej,eb,ei]:=c4 ed 32 35 (B Lr V)
lemma xT:O fm cy 9 [en,ej,eb,ei]:=c4 ed 32 32 (B (G u8) V)
lemma xU:O fm cy 9 [ej,eb,ei]:=b7 en xS (b8 xT)
lemma Dr:I 419534425 4095 4:=a5 <| c8 gv
lemma Lv:I 41886314496 4095 4:=F 0x200d410e19f25328d3213d540f6246d8712 Dr
lemma Xq:I kn 4095 5:=F 0x1d521b2612cf35839e3e44d351955f5cd Ko
lemma Lw:I 42540625920 4095 6:=a5 (a7 ey gi 133216 (a9 (B Ju (B Lv (B Xq V)))))
lemma Ds:I 31632656192 4095 6:=F 0x3133563954574874ca5095cb65c75d7e28e3 Lw
lemma Xr:I 31146235712 4095 6:=F 0x18a49661068f6cd7117a2 Ds
lemma Xs:I 31146116928 4095 4:=F 0xa0e211625f2933133e34176096e1715 Dr
lemma Xt:I 494260224 4087 5:=a5 (a7 gv 2080 2080 (a9 (B (G B9) (B (G J4) V))))
lemma xV:I 31632773120 4087 7:=a5 (a7 ey gi 137378 (a9 (B (G B9) (B (G J4) (B Xt V)))))
set_option maxHeartbeats 0 in
lemma xW:O fm dk 9 [ej,em,eb,ei]:=c4 ed fu 9436253142534306 (B (G Xr) (B (G Ds) (B (G Xs) (B (G B9) (B (G J4) (B (G Lf) (B (G Cy) (B xV (B Xp V)))))))))
lemma xX:O fm d5 9 [en,ej,em,eb,ei]:=c4 (a:=4095) ed 32 32 (B u8 V)
lemma xY:O fm d5 9 [ej,em,eb,ei]:=b7 en xW (b8 xX)
lemma xZ:O fm d5 9 [ej,eb,ei]:=b7 em xU (b8 xY)
lemma yA:O fm d5 9 [ej,eb]:=b7 ei xR (b8 xZ)
lemma yB:O fm d5 9 [eb]:=b7 ej xH (b8 yA)
lemma yC:O fm d5 9 []:=b7 eb xG (b8 yB)
lemma Xu:I fm 4095 9:=C0 (h9 yC)
lemma Lx:I 42540628416 4095 9:=F 0x1932152542983133953c840c54e5926da71e8608a4 Xu
lemma yD:I 49085340480 4095 9:=F 0x19321525629841258c71e8a4 Xu
lemma yE:I 50176125824 4095 9:=F 0x18a31c35a39b45e4966107a2 Lx
set_option maxHeartbeats 0 in
lemma yF:O fk d5 11 [en,ek,ej,eh,em,eb,ee]:=c4 (a:=4095) ef fj 0x218618669a68a69a28a1964926 (B Xo (B B8 (B W7 (B P0 (B W8 (B B6 (B B5 (B G1 (B W6 (B t1 (B B9 (B Lt (B V7 (B Lx (B yD (B yE (B Dp V)))))))))))))))))
lemma yG:O fk d5 11 [en,ek,ej,eh,eb,ee]:=b7 em xF (b8 yF)
lemma yH:O fk d5 11 [en,ej,eh,eb,ee]:=b7 ek xE (b8 yG)
lemma yI:O fk d5 11 [ej,eh,eb,ee]:=b7 en xD (b8 yH)
lemma yJ:O fk d5 11 [eh,eb,ee]:=b7 ej xC (b8 yI)
lemma yK:O fk d5 11 [eb,ee]:=b7 eh xA (b8 yJ)
lemma yL:O fk d5 11 [ee]:=b7 eb wZ (b8 yK)
lemma yM:O fk d5 11 []:=b7 ee wY (b8 yL)
lemma yN:I fk 4095 11:=C0 (h9 yM)
lemma Ly:I 460175040 4095 8:=F 0x7937d4856897 B7
lemma yO:I 486659933 3839 7:=F 0x1831c920f2db30534b39145d4844ca5105dc7817c38058d9 Vw
lemma Xv:I 31632656192 4079 7:=F 0xa09c0e211621925f29331339d3e34176e1715 yO
lemma yP:O iq db 9 []:=e6 [] (show I iq 2047 9 from a5 (a7 ed 32 32 (a9 (B Xh V))))
lemma yQ:O iq d5 9 [ee]:=c4 (a:=4095) ed 32 32 (B B7 V)
lemma yR:O iq d5 9 []:=b7 ee yP (b8 yQ)
lemma W9:I iq 4095 9:=C0 (h9 yR)
lemma Xw:I 9814708224 4079 4:=F 13358700450 B0
lemma Xx:I ln 4079 4:=F 54717236996179 B0
lemma yS:I 835132480 4079 6:=F 0x3183cc41e5475996cb B4
lemma yT:I kj 4079 6:=F 0x3183cc41e4645475995df6cb763 B4
lemma yU:I kn 4079 6:=F 0x1d921b2de34d4d37df O5
lemma yV:I kr 4079 6:=F 0x3213c941b6236cb847 O7
lemma yW:I iy 4079 8:=F ga Kk
lemma yX:O fa dr 11 []:=e6 [] (show I fa 3579 11 from a5 (a7 ef 32 33 (a9 (B (G Xn) V))))
lemma yY:O fa dg 11 [eb]:=e6 [eb] (G O9)
lemma yZ:O fa dm 11 [eb,ee]:=c4 ef 32 33 (B (G U2) V)
lemma zA:O fa dy 11 [ej,eb,ee]:=e6 [ej,eb,ee] (G Wz)
lemma zB:O fa dd 11 [ej,eb,ei,ee]:=e6 [ej,eb,ei,ee] (G O8)
lemma zC:I ln 4091 4:=F 7944278 B0
lemma Xy:I jq 3071 8:=F 0x18b1d721d2d148b4cb5195cd61164d69e75278a7d681c8d0 Jt
lemma zD:I jq 4091 8:=F 0x25328d2d93d745d5dc Xy
lemma zE:I kd 4091 4:=F 7895114 B0
lemma zF:I 47256357632 4091 6:=F 28075403084 Ct
lemma zG:I 47244823296 4095 3:=F 0x2622a12e440f889 Ce
set_option maxHeartbeats 0 in
lemma zH:O fa cx 11 [ej,em,eb,ei,ee]:=c4 ef 0x20820820820820820820820820820820 0x239e79e49269a79a68a28a79a4924927 (B (G Ke) (B Ux (B Kf (B Vo (B Ct (B zC (B (G B2) (B (G t1) (B zD (B (G u8) (B zE (B (G Cb) (B (G Ce) (B (G Cx) (B (G Cj) (B zF (B Ui (B (G Xj) (B (G Cu) (B (G zG) (B Vx V)))))))))))))))))))))
lemma zI:O fa cx 11 [ej,eb,ei,ee]:=b7 em zB (b8 zH)
lemma zJ:O fa cx 11 [ej,eb,ee]:=b7 ei zA (b8 zI)
lemma zK:O fa cx 11 [eb,ee]:=b7 ej yZ (b8 zJ)
lemma zL:O fa cx 11 [eb]:=b7 ee yY (b8 zK)
lemma zM:O fa cx 11 []:=b7 eb yX (b8 zL)
lemma Xz:I fa 4091 11:=h9 zM
lemma Ya:I fa 4079 11:=F 0x18a31c39b3d941d45e4967a2 Xz
lemma Lz:I 91520 3967 4:=F 48949999769038 J3
set_option maxHeartbeats 0 in
lemma zN:I fl 3967 11:=a5 (a7 ef ee 37137553766 (a9 (B Lz (B (G t5) (B Y1 (B Lc (B J2 (B Jj V))))))))
lemma zO:O fl dp 11 []:=e6 [] (G zN)
lemma P3:I 91542 4094 5:=F 3307516881 K9
lemma X0:I 108160 4095 3:=a5 <| c8 511
lemma Ma:I 108186 4095 4:=a5 (a7 jj 32 32 (a9 (B X0 V)))
lemma Mb:I 23622321558 4095 4:=F 0x450c51031e32602a13613e3409 Ma
lemma K2:I 23622411670 4094 7:=a5 (a7 fg 2080 2209 (a9 (B P3 (B (G Mb) V))))
lemma Mc:I kq 4031 7:=F 0x5f08d1071e3211361 K2
lemma Dt:I 24702092736 4031 7:=F io Mc
lemma Yb:I 22554084672 4031 5:=F 0x3533954574c75095cb7df8e3 J2
lemma P4:I 22548665664 4031 5:=F 19550762385 Yb
lemma Yc:I 13048896 4031 5:=F 0x20c392793818897 P4
lemma Yd:I 39738298368 4031 5:=F 0x1932152984128a4 P4
lemma Du:I 54774205632 4031 7:=F 0x20c49f4e05245a3818 Dt
lemma Ye:I 41886157248 4031 7:=F 0x49460864768974c7a0 X9
lemma X1:I 55848206388 4094 5:=F 0x4c65246456a37577c3 Jd
lemma P5:I 13634868 4094 5:=F 0x450c61d721525834b3953cc K9
lemma K3:I 55834578228 4094 5:=F 0x1832a130638c424785 P4
lemma K4:I 55848209716 4094 7:=a5 (a7 fx gi 137313 (a9 (B X1 (B P5 (B K3 V)))))
lemma Yf:I 56922213696 4031 7:=F 0x8711f1532a12d55a4 K4
lemma Md:I 13581504 4031 7:=F 0x78d7ce8918d2 Du
set_option maxHeartbeats 0 in
lemma Me:I 59070447040 4031 10:=a5 (a7 ed fu 9722056338983202 (a9 (B Dt (B Yc (B P4 (B Yd (B Du (B Mc (B Ye (B Yf (B Md V)))))))))))
lemma zP:I fl 4031 11:=a5 (a7 ef 2080 2081 (a9 (B Ky (B Me V))))
lemma zQ:O fl dm 11 [eh]:=e6 [eh] (G zP)
lemma Yg:I iy 2043 9:=F ga U1
lemma zR:O fl dg 11 [ej,eh]:=c4 ef 32 33 (B Yg V)
lemma Dv:I fl 3071 11:=a5 (a7 ef 2080 2145 (a9 (B V5 (B V0 V))))
lemma zS:O fl dy 11 [ej,eh,ee]:=e6 [ej,eh,ee] (G Dv)
lemma zT:O fl dd 11 [ej,eh,ei,ee]:=c4 ef 32 32 (B Vt V)
lemma zU:I iy 4091 8:=F ga Dj
lemma Yh:I 654473664 4091 5:=F 0x3073893c840c48750954e5926da71e Xt
lemma zV:I 922975680 4091 7:=a5 (a7 0x3ffffffffffff gi 137248 (a9 (B (G B3) (B (G F6) (B Yh V)))))
lemma Dw:I 587348160 4095 4:=F gq u7
lemma zW:I 42530404800 4091 7:=a5 (a7 ey gi 141410 (a9 (B (G u7) (B Yh (B (G Dw) V)))))
set_option maxHeartbeats 0 in
lemma Yi:I ir 4091 9:=a5 (a7 eu gl 612767778 (a9 (B (G F6) (B Dj (B zV (B zW (B (G Dw) V)))))))
lemma zX:I 937393600 4091 9:=F 0x20c39269e7937d48188978d5 Yi
set_option maxHeartbeats 0 in
lemma zY:O fl cx 11 [ej,eh,em,ei,ee]:=c4 ef gp 0x259218668a4925966862 (B zU (B (G Lx) (B Wt (B (G t5) (B (G o8) (B (G B3) (B (G F6) (B Dj (B (G Lv) (B zX (B Yi (B (G Lw) (B (G Xq) V)))))))))))))
lemma zZ:O fl cx 11 [ej,eh,ei,ee]:=b7 em zT (b8 zY)
lemma qb:O fl cx 11 [ej,eh,ee]:=b7 ei zS (b8 zZ)
lemma qc:O fl cx 11 [ej,eh]:=b7 ee zR (b8 qb)
lemma qd:O fl cx 11 [eh]:=b7 ej zQ (b8 qc)
lemma qe:O fl cx 11 []:=b7 eh zO (b8 qd)
lemma qf:I fl 4091 11:=h9 qe
lemma qg:I 67628691328 4079 11:=F 0x18a31c35a39b41d45e4966107a2 qf
lemma qh:I kk 4095 3:=F 0x39e3d941d52455f5a3818853 Cu
set_option maxHeartbeats 0 in
abbrev Tb:=[(ka,6),(jf,9),(gn,9),(js,11),(fk,12),(kp,9),(jq,9),(460175040,9),(fo,10),(gy,9),(ex,11),(fh,11),(31632656192,8),(iq,10),(et,10),(323749056,6),(jn,6),(jk,6),(851971200,6),(fc,9),(9814708224,5),(ln,5),(kd,5),(184594432,5),(835132480,7),(kj,7),(kn,7),(kr,7),(gb,9),(iy,9),(fa,12),(67628691328,12),(40358903808,5),(22906404864,4),(kk,4)]
def Sy:List H:=[⟨4032,0x7ffffffe0000000000007fff,0xe0300300701c030180380180380603800000000120010410100777,0x7ffffffe0000000000007888,0xe0300300701c030180380180380603fffffffe0120010410107888,0xe0300300701c030180380180380603800000000120010410100000,ig,0,ig,0x41041040041001000041041041041041001041041041041⟩,⟨0x3f000,0x7ffff800000000000000001ff8000,0x701c03c0780e03c0e01c01e03c000000380701e4200200881e78880,0x7ffff800000000000000000180000,0x701c03c0780e03c0e01c01e03c7ffff8380701e4200200880180880,0x701c03c0780e03c0e01c01e03c000000380701e4200200880000880,ii,0,ii,0x41041041001041041040000001040001041041001040001⟩,⟨0xfc0000,0xfffffffffff8000000000000000000fffe000000,0x180200c0180300c0000000000000180c040180600400003366001000,0xfffffffffff8000000000000000000cc98000000,0x180200c0180300c0fffffffffff8180c04018060040000cc98001000,0x180200c0180300c0000000000000180c040180600400000000001000,ix,0,ix,0x1041041040001041000040001000040001040041041041041040⟩,⟨0xfc0000000,0x1fffffffffff00000000000000000000000000001fffc000000000000,0xc0300806006006006018040600c01b0d8008000004000,0x1fffffffffff000000000000000000000000000004f24000000000000,0x1fffffffffffc0300806006006006018040600c004f24008000004000,0xc0300806006006006018040600c000000008000004000,iw,0,iw,0x1041041001041040000001040041001041041040000041001040⟩,⟨0x41041040,0xfff00000000000007ff801ff80000ffe001c00000e0f800f,0x20040100000000001002002000002000080200000004420008080008,0xfff00000000000007ff801ff80000ffe0018000006078007,0x20040100fff00000100200207ff821ff88020ffe0018420006078007,0x20040100000000001002002000002000080200000000420000000000,ip,0,ip,0x1041001041041041041041040001041041041041041041041041⟩,⟨0x82082080,0xfff000003ff000007ff8007fe000000000000e01f0071f00000,0x201000001004000080080000080000800000000020010010100111,0xfff000003ff000007ff8007fe000000000000c01e0061e00000,0x201fff001007ff00800fff800ffe008000000000c01e0061e00111,0x201000001004000080080000080000800000000000000000000111,ic,0,ic,0x40041000000040000001041041040041001040041041041⟩,⟨0x104104100,0x1ff000000000000000000000000000000000003f00000000000000,0x4940024528a128452304504284504a15148490a20f00841122208222,0x1ff000000000000000000000000000000000003000000000000000,0x495ff24528a128452304504284504a15148490a23000841122208222,0x4940024528a128452304504284504a15148490a20000841122208222,ij,0,ij,0x41041001041000000000040040001001041041000041001000⟩,⟨0x208208200,0x1ffe00000000ffc00007ff80000000000007ff001c003e003800000f0,0x4008010000080400000400800000010000044000200080410080,0x1ffe00000000ffc00007ff80000000000007ff0018003c00300000070,0x1ffe04008010ffc08047ff80400800000017ff0058003c00300410070,0x4008010000080400000400800000010000040000000000410000,ie,0,ie,0x41000000000041041040000001041001041041001040000⟩,⟨0x410410400,0x7f8000000000000000007f00,0x920a849052064190c8288288290290a8002925489049082244827800,0x7f8000000000000000000700,0x920a849052064190c8288288290290a87fa925489049082244820700,0x920a849052064190c8288288290290a8002925489049082244820000,im,0,im,0x1040041041040041000000041041040041041000041040040041⟩,⟨0x820820800,0xff8000000000000000000000000000fc00000000,0x10491282284489222005125115225054262504a11209210cc01040444,0xff80000000000000000000000000003000000000,0x10491282284489222ffd125115225054262504a112092103001040444,0x10491282284489222005125115225054262504a112092100001040444,ik,0,ik,0x1001041040001041000000001000001040040041001001041040⟩]
set_option maxHeartbeats 0 in
lemma iP:Sy=i4 er gc Tb da:=by decide +kernel
abbrev oN:=Ar er gc gh ec fb
abbrev Iz:=k8 ec fb ib 13 [ej,eh,em,eb,ei,ee] er Sy
abbrev J0:=Iz.flatMap (fun s=>r7 er ec fb 12 (true,s))
abbrev I7:=Al er gc gh ec fb 12
set_option maxHeartbeats 0 in
def rssProofhQ:PLift ((J0.take 3).all (I7)=true):=⟨by decide +kernel⟩
lemma hQ:(J0.take 3).all (I7)=true:=rssProofhQ.down
set_option maxHeartbeats 0 in
def rssProofhV:PLift (((J0.drop 3).take 3).all (I7)=true):=⟨by decide +kernel⟩
lemma hV:((J0.drop 3).take 3).all (I7)=true:=rssProofhV.down
set_option maxHeartbeats 0 in
def rssProofhW:PLift (((J0.drop 6).take 7).all (I7)=true):=⟨by decide +kernel⟩
lemma hW:((J0.drop 6).take 7).all (I7)=true:=rssProofhW.down
set_option maxHeartbeats 0 in
def rssProofhZ:PLift (((J0.drop 13).take 3).all (I7)=true):=⟨by decide +kernel⟩
lemma hZ:((J0.drop 13).take 3).all (I7)=true:=rssProofhZ.down
set_option maxHeartbeats 0 in
def rssProofiA:PLift (((J0.drop 16).take 2).all (I7)=true):=⟨by decide +kernel⟩
lemma iA:((J0.drop 16).take 2).all (I7)=true:=rssProofiA.down
set_option maxHeartbeats 0 in
def rssProofiB:PLift ((J0.drop 18).all (I7)=true):=⟨by decide +kernel⟩
lemma iB:(J0.drop 18).all (I7)=true:=rssProofiB.down
lemma iV:J0.all (I7)=true:=Ej hQ (v4 hV (v4 hW (v4 hZ (v4 iA iB))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oT:Iz.all (oN 13)=true:=Y7 er gc gh ec fb 10 Iz (by decide +kernel) iV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qi:O er da 13 [ej,eh,em,eb,ei,ee]:=On iP (show p8 er gc gh ec fb ib 13 Tb=true from by decide +kernel) (B (a:=4079) (G B1) (B Vn (B (G B6) (B (G W5) (B (G yN) (B V6 (B (G Jv) (B (G Ly) (B (G W8) (B (G t1) (B Dk (B (G Kt) (B Xv (B (G W9) (B (G Dp) (B (G J5) (B (G x9) (B (G F9) (B (G K8) (B (G u8) (B Xw (B Xx (B Cc (B Jl (B yS (B yT (B yU (B yV (B Kk (B yW (B Ya (B qg (B (G Vg) (B (G Lo) (B (G qh) V))))))))))))))))))))))))))))))))))) oT
lemma qj:O er da 13 [ej,eh,eb,ei,ee]:=b7 em tW (b8 qi)
lemma qk:O er da 13 [ej,eh,eb,ee]:=b7 ei tV (b8 qj)
lemma ql:O er da 13 [eh,eb,ee]:=b7 ej sN (b8 qk)
lemma qm:O er da 13 [eh,eb]:=b7 ee sM (b8 ql)
lemma qn:O er da 13 [eh]:=b7 eb pG (b8 qm)
lemma qo:O er da 13 []:=b7 eh pD (b8 qn)
lemma G2:I er 4079 13:=h9 qo
lemma qp:O er dz 13 [en,ek]:=e6 [en,ek] (G G2)
lemma G3:I er 4091 13:=F 0x18a31c35a39b3d941d45e4967a2 G2
lemma qq:O er dg 13 [en,el,ek]:=e6 [en,el,ek] (G G3)
lemma qr:I 23991510400 4093 7:=a5 (a7 fg 32 32 (a9 (B V3 V)))
lemma qs:I 53700406400 4093 7:=F 0x20c3926606a47237d4818897 qr
lemma Yj:I 56720624896 2015 8:=a5 (a7 134217727 32 32 (a9 (B Nh V)))
lemma Yk:I kh 2045 8:=F 0x2232a12e451769170f752 Yj
lemma qt:I 54774205632 4093 7:=F 0x20c31f3603a44237937d4818897 Va
lemma qu:I 55616474304 4093 7:=F 0x20c31f3603a442369e Kh
lemma qv:I 855850176 4093 7:=F gq Kh
set_option maxHeartbeats 0 in
lemma qw:I ir 4093 10:=a5 (a7 eu ee 37086967843 (a9 (B Tf (B J8 (B Cn (B V3 (B qu (B qv V))))))))
set_option maxHeartbeats 0 in
lemma Yl:I fl 2045 12:=a5 (a7 ef fu 9440719908002147 (a9 (B (G Jt) (B (G V3) (B (G Cg) (B (G Vb) (B (G qs) (B Yk (B (G qt) (B (G J9) (B (G qw) V)))))))))))
lemma qx:O er (N 2045) 13 [ez,en,el,ek]:=c4 ec 32 32 (B Yl V)
set_option maxHeartbeats 0 in
abbrev Tc:=[(855850176,7),(fh,11),(gn,9),(gy,9),(it,9),(fa,12),(js,11),(fo,10),(et,11),(eo,11),(km,5),(12848192,5),(62277267072,7),(55616474304,7),(42530245056,7),(49073541120,7),(jy,7),(973319808,7),(956538432,7),(jh,7)]
abbrev oJ:=i4 er gc Tc db
abbrev oO:=Ar er gc gh ec ev
abbrev Ja:=k8 ec ev jt 13 [4032,ez,en,el,ek] er oJ
abbrev Bt:=Ja.flatMap (fun s=>r7 er ec ev 12 (true,s))
abbrev Av:=Al er gc gh ec ev 12
set_option maxHeartbeats 0 in
def rssProofiC:PLift ((Bt.take 8).all (Av)=true):=⟨by decide +kernel⟩
lemma iC:(Bt.take 8).all (Av)=true:=rssProofiC.down
set_option maxHeartbeats 0 in
def rssProofiD:PLift (((Bt.drop 8).take 5).all (Av)=true):=⟨by decide +kernel⟩
lemma iD:((Bt.drop 8).take 5).all (Av)=true:=rssProofiD.down
set_option maxHeartbeats 0 in
def rssProofiE:PLift ((Bt.drop 13).all (Av)=true):=⟨by decide +kernel⟩
lemma iE:(Bt.drop 13).all (Av)=true:=rssProofiE.down
lemma iW:Bt.all (Av)=true:=Ej iC (v4 iD iE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oU:Ja.all (oO 13)=true:=Y7 er gc gh ec ev 10 Ja (by decide +kernel) iW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qy:O er db 13 [4032,ez,en,el,ek]:=Z3 (show p8 er gc gh ec ev jt 13 Tc=true from by decide +kernel) (B (a:=2047) (G F6) (B (G Kt) (B (G B6) (B (G t1) (B (G B5) (B O9 (B (G W5) (B (G W8) (B Xm (B Km (B Jc (B aE (B (G F8) (B (G O4) (B Ku (B Vl (B (G W7) (B (G W0) (B Vm (B Vq V)))))))))))))))))))) oU
lemma qz:O er db 13 [ez,en,el,ek]:=b7 4032 qx (b8 qy)
lemma q10:O er db 13 [en,el,ek]:=b7 ez qq (b8 qz)
lemma q11:O er db 13 [en,ek]:=b7 el qp (b8 q10)
lemma q12:O er db 13 [en]:=b7 ek oZ (b8 q11)
lemma q13:O er db 13 []:=b7 en q2E (b8 q12)
lemma X2:I er 2047 13:=h9 q13
lemma q14:I 38664142884 3839 4:=F 0x1831d52a1306358424 o9
lemma q15:I 21474837780 3839 4:=F 2233610913 Y5
lemma Dx:I 55848209716 3838 8:=a5 (a7 fx gi 145634 (a9 (B (G P5) (B (G q14) (B (G q15) V)))))
lemma q16:I 55848422708 3838 9:=a5 (a7 ja 32 32 (a9 (B Dx V)))
lemma Ym:I 55848422708 2046 9:=F 0x8620c3925245a35e1 q16
lemma Yn:I 24966 3838 3:=F 17738469270536 C4
lemma X3:I 369100182 4094 5:=F 0x18b61d7857c2803 Nd
set_option maxHeartbeats 0 in
lemma X4:I 385971671 3838 9:=a5 (a7 ey fu 0x238e58a58e5961 (a9 (B (G C7) (B Jf (B Jg (B (G Y0) (B C4 (B U3 (B Yn (B (G X3) (B (G P3) V)))))))))))
lemma q17:I 973319866 2046 9:=F 0x408618a20c31c35a39e41d610692 X4
lemma q18:I 201375756 3838 3:=F 17876109607952 C4
lemma q19:I 49932 3838 3:=F 4680711205706 Yn
lemma q1a:I 469878556 3838 6:=F 0x418a31c39b41d610 U3
set_option maxHeartbeats 0 in
lemma Mf:I 486659933 3838 9:=a5 (a7 ey fv 0x8a2863965965965 (a9 (B C4 (B q18 (B Jf (B Tj (B Jg (B q19 (B (G Q3) (B (G Q6) (B q1a (B U3 V))))))))))))
lemma Yo:I 664537575 3838 9:=F 0xc21061932152542983133953c840c6da71e Mf
lemma Yp:I 766955565 3838 9:=F 0x4418d1d020f2d24d665c Yo
lemma Yq:I 49073541165 2046 9:=F 0x8639249f5245625e169e Yp
lemma Yr:I 55616474355 2046 9:=F 0x8620c31f3603a442369e X4
lemma q1b:O b6 dt 14 dt:=T4 ea fi 9586980 (B Ym (B q17 (B Yq (B Yr V))))
lemma q1c:I 27263078400 3039 5:=F 0x18d1d021131f3623a365c69d t4
lemma Ys:I 14683648 4087 4:=F 0x1961d725831834b3cc F5
lemma Yt:I 15445632 3063 8:=a5 (a7 fx gi 145633 (a9 (B (G Kb) (B (G Di) (B (G Ys) V)))))
lemma q1d:I 32212379520 3039 8:=F 0x2c944f4e05625a35e1 Yt
lemma Yu:I 33286125504 3039 9:=a5 (a7 ja 32 32 (a9 (B q1d V)))
lemma q1e:I 33806092224 3039 9:=F ly Yu
lemma q1f:I gw 3063 9:=a5 (a7 ew 32 32 (a9 (B Yt V)))
lemma Yv:I gb 3039 9:=F 0x2472c935a3d941d45b4e055f5a35e17da84d89d8cf q1f
lemma q1g:I ia 3039 9:=F jb Yv
set_option maxHeartbeats 0 in
lemma q1h:I ex 3039 11:=a5 (a7 eg fv 0x8618618e5862965 (a9 (B (G G0) (B (G x9) (B (G B7) (B (G Da) (B q1c (B Nj (B Yu (B q1e (B Yv (B q1g V))))))))))))
lemma q1i:O b6 (N 3039) 14 (N 3039):=N1 q1h
lemma q1j:I 4981952 4087 4:=F 0x1931d725431334b3d7 F5
lemma q1k:I 184595147 4030 7:=a5 (a7 134217727 32 34 (a9 (B (G v3) V)))
set_option maxHeartbeats 0 in
lemma Dy:I lk 4030 9:=a5 (a7 fq gl 562972769 (a9 (B (G C7) (B (G Q6) (B (G v3) (B (G Q3) (B q1k V)))))))
lemma Mg:I ld 3966 9:=F 0x208619a1d921e25c30e39268c Dy
lemma q1l:I 732871360 3959 9:=F 1307080221016 Mg
lemma Yw:I gb 3935 9:=a5 (a7 ew fi 8796386 (a9 (B (G O2) (B (G o8) (B (G F9) (B (G La) V))))))
lemma q1m:I 988524160 3959 9:=F 0x18a20c31c35a39e41d6106927967d4818897 Yw
lemma q1n:I iy 3959 9:=F ga Yw
set_option maxHeartbeats 0 in
lemma Yx:I js 3959 11:=a5 (a7 eg fv 0x8618669a4921965 (a9 (B (G K8) (B (G t5) (B (G Dh) (B (G Jh) (B (G Bz) (B (G Di) (B (G q1j) (B q1l (B q1m (B q1n V))))))))))))
lemma q1o:I ex 3935 11:=F kz Yx
lemma q1p:I 6923904 3575 6:=F 33630283927 Jo
lemma q1q:I 64440241920 3575 8:=F 0x9610a1622172e35e1 Dx
lemma q1r:I km 4087 4:=F 0x1a22242a1796818895 Q8
lemma q1s:I 62292233856 3583 7:=F 6615033762 Du
lemma q1t:I 49404185472 3583 7:=F 0x4944d660864a68974c7a07e2 X9
lemma q1u:I 30064772864 4063 4:=F 1615778 Q8
lemma Yy:I 32715573120 3583 7:=F 0x18a49c4da51b59d7a2 Dt
lemma q1v:I ia 3551 9:=a5 (a7 ew fi 8788258 (a9 (B Jo (B (G q1u) (B (G Yy) (B (G Wh) V))))))
lemma q1w:I gw 3575 9:=F 0x20c3926606a46e27237d4818856897 q1v
lemma q1x:I 30534534912 3583 5:=F 0x18a31c39b41d7a2 P4
lemma Yz:I 30534647808 3567 4:=F 0x1a120f2db4a25105dc62369175d aG
lemma q1y:I 469878528 3567 4:=F 0x39169d80b84a889 Yz
set_option maxHeartbeats 0 in
lemma q1z:I ia 3567 9:=a5 (a7 ew gg 2513169430689 (a9 (B (G Yy) (B Tu (B (G q1x) (B (G Tv) (B (G Jn) (B Yz (B q1y V)))))))))
lemma q1A:I ko 3575 9:=F 0x6546956d6717 q1z
set_option maxHeartbeats 0 in
lemma Za:I eo 3575 11:=a5 (a7 eg fv 0x8618e39a69a2921 (a9 (B (G Kn) (B q1p (B q1q (B (G q1r) (B (G Ys) (B (G Di) (B (G q1s) (B (G q1t) (B q1w (B q1A V))))))))))))
lemma Zb:I eo 3551 11:=F lr Za
lemma q1B:I 67662512064 3551 12:=a5 (a7 gj 32 32 (a9 (B Zb V)))
lemma q1C:I fh 3999 11:=F gk Zb
lemma Dz:I er 3839 13:=F 0x20c39249f4e05245625a35e169e X2
lemma q1D:I 33814345664 3967 11:=a5 (a7 ef 2080 2145 (a9 (B Dg (B Dh V))))
lemma q1E:I 6817408 3071 4:=F 27170355627734 C6
lemma q1F:I 33814343680 3071 8:=a5 (a7 eg 32 32 (a9 (B Lu V)))
lemma q1G:I li 4093 4:=F 27088832013341 o9
lemma q1H:I lm 4093 4:=F 7943530460 m4
lemma q1I:I 167813760 4093 4:=F 368860 Jk
lemma q1J:I lh 4093 6:=F 0x18a31c35a41d610 U4
lemma Mh:I 528349120 4095 9:=F 0x2c944f75b7937d48568978d5 W9
lemma q1K:I 21480080640 4093 4:=F 9179895063 Tk
lemma Mi:I jl 3069 7:=a5 (a7 iv 2080 2210 (a9 (B (G Kc) (B (G q1K) V))))
lemma Zc:I jm 3069 7:=F 20641281425 Mi
lemma Zd:I kq 3069 8:=a5 (a7 fg 32 32 (a9 (B Zc V)))
lemma Ze:I jk 3069 7:=F kt Mi
lemma q1L:I 19327427712 4093 4:=F 6686499 Cv
set_option maxHeartbeats 0 in
lemma Zf:I gb 3069 10:=a5 (a7 ew fv 0x9628658e38a5965 (a9 (B (G Kg) (B (G o9) (B (G C3) (B Zy (B (G U4) (B (G Uz) (B (G Ln) (B Zd (B Ze (B (G q1L) V))))))))))))
lemma Mj:I 5768598 4094 5:=F 0xc524b3543953d7 K9
lemma Mk:I 19327354002 3071 4:=F 0x18b6236607857c2 m4
lemma Zg:I 74898 3071 4:=F 8942264576145 Y5
lemma Zh:I 21474918420 3070 3:=F 9148870300561 C4
lemma Ml:I 23622411670 3070 8:=a5 (a7 fg fi 9324771 (a9 (B (G Y5) (B (G Zg) (B Zh (B (G Mk) V))))))
lemma Mm:I 23628088726 3070 8:=F ku Ml
lemma Zi:I 53700201650 3070 8:=F 0x8620c4e05245a3818 Mm
lemma Zj:I 55848209716 3070 8:=F 0x852232a12e4517 Dx
set_option maxHeartbeats 0 in
lemma q1M:I 57996217782 3070 10:=a5 (a7 ey gl 562436452 (a9 (B (G Mj) (B (G Mk) (B Mm (B Zi (B Zj V)))))))
lemma Zk:I ir 3069 11:=a5 (a7 eu 32 32 (a9 (B Zf V)))
lemma q1N:I 1056698240 3069 11:=F gf Zk
lemma q1O:I 79040 3071 4:=F 0x18b24b61164e6cd C6
lemma q1P:I li 3071 4:=F 1619485 C6
lemma q1Q:I 33806217216 3071 7:=F 0x44f49f4e05625a35e175b Lm
lemma q1R:O b6 (N 3575) 14 (N 3575):=N1 Za
lemma Zl:I ll 3581 7:=F 28182923559694 Cd
set_option maxHeartbeats 0 in
lemma Zm:I jz 3581 9:=a5 (a7 fg fw 0x864924924962 (a9 (B (G q1J) (B (G X0) (B (G F5) (B (G Zw) (B (G q1I) (B (G q1H) (B (G q1G) (B Zl V))))))))))
lemma X5:I 41610 3967 4:=F 6478422788 F5
lemma Zn:I 7722816 4031 5:=a5 <| c8 fx
lemma y3:I 22906404885 4094 5:=F 0x18121925f29330539d3e341748351b56159b Zn
lemma y4:I 352408917 4094 5:=F 0x8548d51158f69d78780b889 y3
lemma Mn:I 40802347430 4094 5:=F 0x20861061a02242a130e39241260868c724 y4
lemma Ea:I 45097331370 4094 7:=F 20440171974 Nb
lemma Zo:I 3728270 3966 7:=a5 (a7 fg 32 34 (a9 (B (G X5) V)))
set_option maxHeartbeats 0 in
lemma q1S:O jg dw 10 []:=e6 [] (show I jg 3966 10 from a5 (a7 eu ee 37087226149 (a9 (B (G X5) (B (G J2) (B (G Je) (B (G Mn) (B (G Ea) (B Zo V)))))))))
lemma q1T:O jg dn 10 [63]:=c4 eu 32 32 (B Bx V)
lemma q1U:O jg dn 10 []:=b7 63 q1S (b8 q1T)
lemma Zp:I jg 3967 10:=h9 q1U
lemma Eb:I 50478382016 4063 10:=F 0x5f08d0d31471e42122583613d54e2 Zp
lemma Zq:I 31625172829 4031 10:=F 0x1831c920f2612db30534b3913e345d4844e15235625dc7817c38058418d9 Eb
lemma Mo:I ft 4031 11:=a5 (a7 fe 32 32 (a9 (B Zq V)))
lemma q1V:I ft 3583 11:=F 0x418a31c39b3d941d45e7a2 Mo
lemma q1W:O ft (N 3582) 11 []:=e6 [] (G q1V)
lemma q1X:O ft dt 11 [eb]:=c4 fe 32 33 (B Yq V)
lemma q1Y:O ft dv 11 [eb,ee]:=e6 [eb,ee] (G Mo)
lemma Zr:I 31625170973 3070 9:=F 0x8519f2232622a139169d Mf
lemma q1Z:O ft dx 11 [ej,eb,ee]:=c4 fe 32 33 (B Zr V)
lemma q20:O ft dh 11 [ej,eb,ei,ee]:=c4 fe 32 33 (B Mf V)
lemma X6:I 44711448617 4094 7:=F 0x18124428641271e8a4 s1
lemma X7:I 688036457 4094 7:=F 0x18124428641271e78184488c s1
lemma Mp:I 47244823340 4094 5:=F 0x410648a50958c61068f7127a28a4 y3
lemma Mq:I 40349356069 4094 5:=F 0x10648d50f59271e8a4 y3
lemma Ec:I 22900985877 4094 5:=F 19550762385 y3
lemma Mr:I 822287473 4094 5:=F lc y4
lemma G4:I 56908537205 4094 7:=a5 (a7 ey 32 33 (a9 (B K3 V)))
lemma Ms:I 469878556 4094 5:=F 0x418a31c39b41d610 y4
lemma Ed:I 60129775160 4094 5:=F 0x408618a20c3223a4423610692723 y4
lemma Mt:I 939757112 4094 5:=F 35912276190 Ed
lemma Mu:I 40349206885 4094 5:=F 0x10648750958c71e8a4 y3
lemma Zs:I 53435436145 4094 5:=F 0x8620c31f3a442369e y4
lemma Mv:I 30534647836 4094 5:=F 0x449c51b59d61068f7117a2 y3
lemma Qq:I 47983018028 4094 5:=F 0x410649c51b59e61068f7127a28a4 y3
lemma He:I 65431146300 4094 7:=F 0x418a31c39b41d45e7a2 G4
set_option maxHeartbeats 0 in
lemma iX:O ft cz 11 [ej,em,eb,ei,ee]:=c4 fe 0x820820820820820820820820820 0x8e59659659658e59659658e3963 (B X6 (B K3 (B Q6 (B X7 (B Mp (B Mq (B Ec (B Mr (B y4 (B G4 (B Ms (B Mt (B Mu (B Zs (B Mv (B Ed (B Qq (B He V))))))))))))))))))
lemma iY:O ft cz 11 [ej,eb,ei,ee]:=b7 em q20 (b8 iX)
lemma iZ:O ft cz 11 [ej,eb,ee]:=b7 ei q1Z (b8 iY)
lemma jA:O ft cz 11 [eb,ee]:=b7 ej q1Y (b8 iZ)
lemma jB:O ft cz 11 [eb]:=b7 ee q1X (b8 jA)
lemma jC:O ft cz 11 []:=b7 eb q1W (b8 jB)
lemma Az:I ft 4094 11:=h9 jC
lemma Qr:I ld 3582 9:=F 0x408618a20c31c35a39e3d9692 Dy
lemma jD:O je dt 11 []:=e6 [] (show I je 2046 11 from a5 (a7 fe 32 33 (a9 (B Yr V))))
lemma jE:I ji 4093 6:=F 10203227107 Lb
lemma jF:I 28991141568 4093 7:=a5 (a7 gv fi 8530082 (a9 (B Kg (B F5 (B o9 (B jE V))))))
lemma Hf:I 27917395610 3967 7:=F 0x18226028e3053e3784 jF
lemma Hg:I 318846163 3967 7:=F 0xc124735a3d941d7da84d89d Hf
lemma Ba:I 301991058 3967 4:=F 0x18225a30534b3dd F5
lemma Bb:I 385971671 3966 9:=a5 (a7 ey fi 9574625 (a9 (B (G C7) (B (G P3) (B (G Hg) (B (G Ba) V))))))
lemma jG:O fz dw 10 []:=e6 [] (show I fz 3966 10 from a5 (a7 eu 32 32 (a9 (B Bb V))))
lemma Qs:I iu 3070 9:=a5 (a7 iz 32 32 (a9 (B Ml V)))
lemma jH:O fz dx 10 [eh]:=c4 eu 32 32 (B Qs V)
lemma jI:O fz dh 10 [eh,ei]:=c4 eu 32 32 (B X4 V)
lemma jJ:O iu cz 7 []:=e6 [] (show I iu 4094 7 from a5 (a7 iz 32 31 (a9 (B K2 V))))
lemma jK:O iu d5 7 [63]:=c4 (a:=4095) iz 32 32 (B V8 V)
lemma jL:O iu d5 7 []:=b7 63 jJ (b8 jK)
lemma Bc:I iu 4095 7:=C0 (h9 jL)
lemma Bd:I 22548664341 4030 4:=F 0x8519f2232a1391 G7
set_option maxHeartbeats 0 in
lemma jM:O fz dv 10 [eh,em,ei]:=c4 eu gl 629823653 (B G7 (B (G C7) (B (G v3) (B (G Bc) (B Bd V)))))
lemma Hh:I 23991420310 4094 7:=F 14398632989 K2
lemma Qt:I 7722845 4031 6:=a5 <| c8 fq
lemma Hi:I 25082032151 4094 6:=F 0x209a0e010e18221925f28d30e39d3e349a51b56159d Qt
set_option maxHeartbeats 0 in
lemma Qu:I 385971671 4094 8:=a5 (a7 ey gl 579217442 (a9 (B y4 (B C7 (B X3 (B (G P1) (B P3 V)))))))
set_option maxHeartbeats 0 in
lemma jN:O fz cz 10 [ej,eh,em,ei]:=c4 eu fu 9444981589297378 (B C7 (B (G P1) (B X3 (B Hh (B y4 (B Ec (B K2 (B Hi (B Qu V)))))))))
lemma jO:O fz cz 10 [eh,em,ei]:=b7 ej jM (b8 jN)
lemma jP:O fz cz 10 [eh,ei]:=b7 em jI (b8 jO)
lemma jQ:O fz cz 10 [eh]:=b7 ei jH (b8 jP)
lemma jR:O fz cz 10 []:=b7 eh jG (b8 jQ)
lemma Hj:I fz 4094 10:=h9 jR
lemma jS:O je cz 11 [ee]:=c4 fe 32 32 (B Hj V)
lemma jT:O je cz 11 []:=b7 ee jD (b8 jS)
lemma Be:I je 4094 11:=h9 jT
lemma Hk:I 937393655 4094 11:=F 0x8620c39269e7937d48188978d5 Be
lemma Qv:I 1056698302 4094 11:=F 0x418a31c35a39b41d45e496610 Hk
lemma Qw:I 67612438462 4094 11:=F 0x418a31c35a39b41d45e6107a2 Be
lemma Hl:I ff 4031 11:=a5 (a7 fd 32 32 (a9 (B Zq V)))
lemma Qx:I ff 3583 11:=F 0x418a31c35a39b3d941d7a2 Hl
lemma Hm:I 1039654781 4094 11:=F 0x8620c39269e7938188568978d5 Az
lemma jU:I 39728599077 4030 4:=F 4399900836 Bd
lemma Hn:I 22554083349 4030 4:=F 13207426071 Bd
lemma jV:I 39728449893 4030 4:=F 73826111403378852 Hn
lemma Qy:I 203889 4030 4:=F 2250294162 G7
lemma jW:I 52613352561 4030 4:=F 13409334372 Qy
lemma Qz:I 5506389 4030 4:=F 13207426071 G7
lemma jX:I 9701733 4030 4:=F 73774146792293772 Qz
lemma Ra:I 52626194481 4030 4:=F 0x8649f5245a3818 Hn
lemma jY:I 13045809 4030 4:=F 32439343314 Ra
lemma jZ:I 9850917 4030 4:=F 73774146792293394 G7
lemma Ho:I 14114165 4031 7:=F 0x9310714d2172d13133954174557938188978d5 G4
lemma Hp:I 56922427445 4031 7:=F 0x9f11314d18d2242982d23133a34174578958d5 G4
set_option maxHeartbeats 0 in
lemma Rb:I 56922430837 4030 10:=a5 (a7 eg 0x820820820820820820820820 0x8a29659659659659659658a2 (a9 (B (G K4) (B (G G4) (B Bd (B G7 (B jU (B jV (B jW (B Qy (B Hn (B Qz (B jX (B jY (B Ra (B jZ (B (G Ho) (B (G Hp) V))))))))))))))))))
lemma kA:I 65446874940 3582 10:=F 0x418a31c39b41d45e4967a2 Rb
lemma Hq:I 50478382063 4063 11:=a5 (a7 0xffffffffffffffffffffffffffffffffff 32 32 (a9 (B Eb V)))
lemma Rc:I 51266718703 4031 11:=F 0x405608a0e215c18a1d52612db31c35839b3e445e4965605da7a28d9 Hq
lemma Rd:I 51266908207 3582 11:=F 0x404419c1d921b25a2de4964d661064d68f6ce7527a27e2 (show I 51266718703 4030 11 from G Rc)
lemma kB:I 50478382063 3582 11:=F 0x230e4946086476896ca74c7a0 Rd
lemma Hr:I 56922427445 4094 7:=F 0x8d11315f19f2122982e43133914174635175e1 Ho
lemma Hs:I 65446871100 4094 7:=F 0x431c39b41d45e4967a2 Hr
lemma Re:I 60144451640 4094 5:=F 0x1062562982d74128a4 Ed
set_option maxHeartbeats 0 in
lemma kC:O b6 (N 3582) 14 (N 3582):=T4 ea fs 0xa269a28a38a28a2922 (B (G Az) (B Qr (B (G Qv) (B (G Qw) (B (G Qx) (B (G Hm) (B kA (B Rd (B kB (B (G Hs) (B (G K4) (B (G Re) V))))))))))))
lemma Rf:I jz 4029 9:=F 0x18a31c35a3d941d Zm
lemma kD:I 520222656 4029 10:=a5 (a7 ke 32 32 (a9 (B Rf V)))
lemma Rg:I eo 4091 10:=h9 Uy
lemma kE:I 50478382016 4087 10:=F 0x530870df14d1d52612cf3583e4560 Zp
lemma kF:I gw 4093 9:=F 0x18a20c4a24e05245a361064e692711796818 V4
lemma Bf:I ko 4093 9:=F 0x2c944f4e05625a35e18d5 kF
lemma kG:I 7989150 3838 9:=F 0x418a316354395417610654695717 X4
lemma Rh:I 503441310 3838 9:=F lz X4
lemma kH:O b6 dh 14 dh:=T4 ea fi 9586980 (B kG (B Yp (B Yo (B Rh V))))
lemma kI:O b6 (N 3935) 14 (N 3935):=N1 q1o
lemma Ht:I ka 3965 7:=a5 (a7 iv gi 141474 (a9 (B (G o9) (B (G Cv) (B (G By) V)))))
lemma Ri:I lj 3965 8:=a5 (a7 fg 32 32 (a9 (B Ht V)))
lemma Rj:I jn 3965 7:=F 13408535587 Ht
set_option maxHeartbeats 0 in
lemma Rk:I gb 3965 10:=a5 (a7 ew fu 9717728136288613 (a9 (B (G Ca) (B (G Cv) (B (G Lz) (B (G Ji) (B (G Q5) (B (G Cn) (B (G V3) (B Ri (B Rj V)))))))))))
lemma Rl:I ir 3965 11:=a5 (a7 eu 32 32 (a9 (B Rk V)))
lemma kJ:I 1056698240 3965 11:=F gf Rl
lemma Rm:I 50331843 3967 4:=F 35234265 v3
lemma Hu:I 74898 3967 4:=F 6478684933 o9
lemma Rn:I 436315802 3967 7:=F 33730971805 Hf
set_option maxHeartbeats 0 in
lemma Hv:I 453097179 3967 9:=a5 (a7 iz gg 2303789779232 (a9 (B W2 (B Rm (B X5 (B Ba (B Hu (B Rn (B Hg V)))))))))
lemma Ro:I lk 3966 9:=F 0x219a1d921b25c30e Dy
lemma Rp:I 503441310 3966 9:=F lz Bb
set_option maxHeartbeats 0 in
lemma kK:I 520222687 3966 11:=a5 (a7 eu fw 0x8619a69a1865 (a9 (B (G Y0) (B (G Hv) (B Bb (B (G X5) (B (G Hu) (B (G Ba) (B Ro (B Rp V))))))))))
lemma kL:I 528349151 3966 12:=a5 (a7 jc 32 32 (a9 (B kK V)))
lemma kM:O b6 (N 3999) 14 (N 3999):=N1 q1C
lemma Rq:I ld 4030 9:=F lc Dy
lemma kN:I 51266908207 4031 11:=F 0x205408e0e015a18e1d520f2612db31a3583923e445e4a04d65245625dc7a281a8d9 Hq
lemma kO:I 65514495869 4030 11:=a5 (a7 jc 32 32 (a9 (B Rb V)))
set_option maxHeartbeats 0 in
lemma kP:O b6 dv 14 dv:=T4 ea fs 0xa269a28a29228a28a2 (B (G Hk) (B (G Hm) (B (G Hl) (B (G Be) (B (G Mo) (B Rq (B (G Rc) (B (G kN) (B kO (B (G K4) (B (G Hp) (B (G y3) V))))))))))))
lemma Hw:I 988524160 4093 9:=F 0x18a31c35a41d45e496610 J9
lemma kQ:O ff dx 11 []:=e6 [] (show I ff 3070 11 from a5 (a7 fd 32 32 (a9 (B (G Hj) V))))
lemma kR:O ff dj 11 [63]:=c4 fd 32 32 (B Lj V)
lemma kS:O ff dj 11 []:=b7 63 kQ (b8 kR)
lemma kT:O ff dq 11 [ei]:=e6 [ei] Qx
lemma kU:O ff dh 11 []:=e6 [] (show I ff 3838 11 from a5 (a7 fd 32 33 (a9 (B Rh V))))
lemma kV:O ff cy 11 [63]:=c4 fd 32 32 (B (G W4) V)
lemma kW:O ff cy 11 []:=b7 63 kU (b8 kV)
lemma Rr:I ff 3839 11:=h9 kW
lemma kX:O ff cy 11 [eb,ei]:=e6 [eb,ei] Rr
lemma Rs:I 520222687 3967 10:=a5 (a7 eu 32 32 (a9 (B Hv V)))
lemma Rt:I ff 3967 11:=a5 (a7 fd 2080 2081 (a9 (B Dg (B Rs V))))
lemma kY:O ff dn 11 [em,eb,ei]:=e6 [em,eb,ei] Rt
lemma kZ:O ff du 11 [eh,em,eb,ei]:=e6 [eh,em,eb,ei] Hl
lemma lA:O ff cz 11 [ej,eh,em,eb,ei]:=c4 fd 32 32 (B Hj V)
lemma lB:O ff d5 11 [63,ej,eh,em,eb,ei]:=c4 (a:=4095) fd 32 32 (B W4 V)
lemma lC:O ff d5 11 [ej,eh,em,eb,ei]:=b7 63 lA (b8 lB)
lemma lD:O ff d5 11 [eh,em,eb,ei]:=b7 ej kZ (b8 lC)
lemma lE:O ff d5 11 [em,eb,ei]:=b7 eh kY (b8 lD)
lemma lF:O ff d5 11 [eb,ei]:=b7 em kX (b8 lE)
lemma lG:O ff d5 11 [ei]:=b7 eb kT (b8 lF)
lemma lH:O ff d5 11 []:=b7 ei kS (b8 lG)
lemma lI:I ff 4095 11:=C0 (h9 lH)
lemma lJ:O gx dt 10 []:=e6 [] (show I gx 2046 10 from a5 (a7 ed 32 32 (a9 (B Ym V))))
lemma lK:O gx dh 10 [ee]:=c4 ed 32 33 (B Dx V)
lemma Bg:I 13315250 4094 7:=F 0x1851d72d1306358482 Md
lemma Ru:I 23628088726 4094 7:=F ku K2
lemma Bh:I 22548665685 4094 5:=a5 <| c8 gv
lemma Hx:I 40812306470 4094 5:=F 0x210619421529830e4127a08a4 Bh
lemma Hy:I 57996435510 4094 7:=F 0x21061942152982d730e4127a08a4 G4
set_option maxHeartbeats 0 in
lemma lL:O gx cz 10 [em,ee]:=c4 ed fu 9730852431481124 (B P5 (B K3 (B X1 (B K4 (B Bg (B K2 (B Ru (B Hx (B Hy V)))))))))
lemma lM:O gx cz 10 [ee]:=b7 em lK (b8 lL)
lemma lN:O gx cz 10 []:=b7 ee lJ (b8 lM)
lemma Bi:I gx 4094 10:=h9 lN
lemma Hz:I 58902187446 4094 10:=F 58976800724062 Bi
lemma lO:O fy dw 10 []:=e6 [] (show I fy 3966 10 from a5 (a7 fp 32 32 (a9 (B Mg V))))
lemma lP:O fy (N 3582) 10 [eh]:=c4 fp 32 32 (B Qr V)
lemma lQ:O fy dt 10 [eh,eb]:=c4 fp 32 32 (B aJ V)
lemma lR:O fy dv 10 [eh,eb,ee]:=c4 fp 32 32 (B Rq V)
lemma Ia:I 38168168675 4094 7:=F 0x20c49f4e052469e7817c2806 K7
lemma Ib:I 704817834 4094 7:=F 0x1842422863023c840c6086ce71278e85a89e s1
lemma Ic:I 587348195 4094 7:=F 0x20c48d4ce51269e7817c2806 K7
set_option maxHeartbeats 0 in
lemma lS:O fy cz 10 [ej,eh,eb,ee]:=c4 fp ee 37086701730 (B Ia (B Ea (B X6 (B Ib (B Ic (B X7 V))))))
lemma lT:O fy cz 10 [eh,eb,ee]:=b7 ej lR (b8 lS)
lemma lU:O fy cz 10 [eh,eb]:=b7 ee lQ (b8 lT)
lemma lV:O fy cz 10 [eh]:=b7 eb lP (b8 lU)
lemma lW:O fy cz 10 []:=b7 eh lO (b8 lV)
lemma Id:I fy 4094 10:=h9 lW
lemma lX:I 66537902141 4094 11:=F 0x1061932152562982d741271e8a4 Az
lemma Ie:I 688033833 4094 5:=F 0x34639e4c15195cd7c481c8d0 J2
lemma If:I 52626197617 4094 5:=F 0x8620c31f3a4423793818897 Bh
lemma Ig:I 39738298405 4094 5:=F 0x10319f2a12e459578d88f8d2 If
set_option maxHeartbeats 0 in
lemma lY:O b6 cz 14 cz:=T4 ea ev 0x9a6a28a28a228a28a28a28e38e69a2 (B (G lI) (B X6 (B K4 (B Bi (B Hz (B Id (B Qw (B Hk (B Qv (B Be (B Hm (B Az (B lX (B X1 (B Ie (B P5 (B K3 (B Ig (B X7 (B Bg V))))))))))))))))))))
lemma Rv:I 27263078425 4095 5:=F 0x8519f22326239169d U7
lemma Ih:I 851971250 4095 6:=F 0x8620c35a39e41d7d4818897 Kr
lemma Ii:I 32715573150 4095 7:=F 0x418a31c35a39b41d7a2 Bc
lemma lZ:I 62174531136 4095 6:=F 0x19321725629849f5235625a469d71e81888c Ds
lemma mA:I 50176122880 4095 6:=F 0x19621525429849c51b55a59e61068f6ce7127a28608a4 Ds
set_option maxHeartbeats 0 in
lemma mB:O b6 (N 2015) 14 (N 2015):=c4 ea fs 0x8e29249249668218a2 (B Th (B Tg (B Ti (B (G X2) (B Nh (B Yj (B Te (B (G Q7) (B (G Eh) (B (G Ni) (B (G O9) (B (G Eb) V))))))))))))
lemma mC:O b6 dz 14 dz:=c4 ea fi 9324896 (B (G G2) (B Vk (B Xd (B Vu V))))
set_option maxHeartbeats 0 in
lemma mD:O b6 (N 2039) 14 (N 2039):=c4 ea fs 0x8e28e3924924924821 (B aL (B (G X2) (B aK (B Nf (B aH (B (G aA) (B (G Ls) (B (G Kv) (B (G Cw) (B (G Kj) (B (G O9) (B (G kE) V))))))))))))
lemma mE:O b6 dg 14 dg:=c4 ea fi 9324896 (B (G G3) (B Lq (B Yg (B (G Rg) V))))
lemma mF:O b6 (N 2045) 14 (N 2045):=c4 ea fi 9590817 (B Yl (B (G X2) (B Yk (B (G J9) V))))
lemma mG:O b6 db 14 db:=c4 ea fi 9320608 (B X2 (B O9 (B Km (B (G W5) V))))
lemma mH:O b6 (N 3055) 14 (N 3055):=c4 ea fi 9578784 (B (G G2) (B (G V5) (B (G Dv) (B Wx V))))
lemma mI:O b6 dy 14 dy:=c4 ea fi 9058592 (B (G G3) (B (G V0) (B (G Cq) (B (G Dv) V))))
set_option maxHeartbeats 0 in
lemma mJ:O b6 (N 3069) 14 (N 3069):=c4 ea fs 0x9249249659a69a28a3 (B Zf (B q1N (B Zk (B Zc (B Mi (B Ze (B Zd (B (G Kd) (B (G J9) (B (G Hw) (B (G V4) (B (G Bf) V))))))))))))
set_option maxHeartbeats 0 in
lemma mK:O b6 dx 14 dx:=c4 ea ep 0xa28a28a28a28a28a69a69a69aa99249669a69a69a69e79e79e79e79e79a79e79e79e8a28a28a28a28a289e89e8a28a28a28a28a23a69a28a69a69a69a69a69a6a9659658e69a69a69a69a69a69e79a69a69a79e79e7a28a28a28929a699628e49269a58e3925965963 (B q1M (B Zj (B Ml (B Mm (B Zi (B Qs (B (G Bi) (B (G Hz) (B (G Kd) (B (G Bg) (B (G Hh) (B (G V0) (B (G V5) (B (G Cq) (B (G Dv) (B (G Qu) (B (G Zg) (B (G Mk) (B (G Y5) (B Zr (B (G P3) (B (G Mj) (B (G P5) (B (G X3) (B (G K3) (B (G X1) (B (G Kb) (B (G Ka) (B (G Cp) (B (G Lh) (B (G Co) (B (G G4) (B (G Hr) (B (G Hy) (B (G He) (B (G Hs) (B (G Ih) (B (G P1) (B (G Li) (B (G Ii) (B (G C7) (B (G Q6) (B (G Ng) (B (G Ic) (B (G X7) (B (G Ib) (B (G Ia) (B (G X6) (B (G Ea) (B (G Id) (B (G Ly) (B (G B7) (B (G Xy) (B (G Ch) (B Zh (B (G q1O) (B (G Us) (B (G Ut) (B (G Kc) (B (G q1E) (B (G J7) (B (G Ln) (B (G q1P) (B (G Eg) (B (G Uw) (B (G Uv) (B (G Bh) (B (G If) (B (G Ma) (B (G Mb) (B (G Lj) (B (G y4) (B (G Ms) (B (G Mr) (B (G Mt) (B (G Ec) (B (G y3) (B (G Mv) (B (G Zs) (B (G Ed) (B (G Re) (B (G Jx) (B (G Rv) (B (G Hi) (B (G K9) (B (G Y0) (B (G Q3) (B (G Ie) (B (G O6) (B (G B1) (B (G J5) (B (G J6) (B (G x9) (B (G G0) (B (G K8) (B (G V8) (B (G Ks) (B (G Cz) (B (G De) (B (G Df) (B (G W1) (B (G Lk) (B (G K0) (B (G B3) (B (G O3) (B (G Dl) (B (G F6) (B (G W0) (B (G O4) (B (G F8) (B (G B4) (B (G O7) (B (G Lm) (B (G q1Q) (B (G Kp) (B (G Kq) (B (G Cr) (B (G V1) (B (G Lu) (B (G q1F) (B (G Mh) (B (G W9) (B (G Dr) (B (G X0) (B (G Cx) (B (G J4) (B (G Vh) (B (G U9) (B (G G6) (B (G Cj) (B (G Ig) (B (G Hx) (B (G U8) (B (G Cy) (B (G Lf) (B (G Mu) (B (G Mq) (B (G Mn) (B (G Mp) (B (G Qq) V))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma mL:O b6 (N 3551) 14 (N 3551):=N1 q1B
lemma mM:O b6 (N 3567) 14 (N 3567):=c4 ea fi 10094820 (B Tw (B Tx (B (G G2) (B Cd V))))
lemma mN:O b6 dr 14 dr:=c4 ea fi 9586976 (B (G G3) (B Kz (B Ur (B (G Ll) V))))
lemma mO:O b6 (N 3581) 14 (N 3581):=c4 ea fi 9586982 (B Zl (B Zm (B (G Hw) (B (G Bf) V))))
set_option maxHeartbeats 0 in
lemma mP:O b6 (N 3807) 14 (N 3807):=c4 ea fs 0x8a38a38a38e4924920 (B (G Dz) (B (G Da) (B (G Q7) (B (G Eh) (B (G Ni) (B (G Ki) (B (G Vd) (B (G O8) (B (G Eb) (B (G Hq) (B (G W4) (B (G Rr) V))))))))))))
lemma mQ:O b6 df 14 df:=c4 ea fi 9587040 (B (G G2) (B V9 (B Lp (B Xb V))))
lemma mR:O b6 de 14 de:=c4 ea fi 9324832 (B (G Dz) (B (G Ls) (B (G Kv) (B (G Cw) V))))
lemma mS:O b6 dd 14 dd:=c4 ea fi 9587040 (B (G G3) (B K1 (B Dm (B U1 V))))
lemma mT:O b6 di 14 di:=c4 ea fi 9586976 (B (G Dz) (B (G J8) (B (G V4) (B (G Bf) V))))
lemma mU:O b6 cy 14 cy:=c4 ea fi 9320608 (B Dz (B O8 (B Kl (B (G W4) V))))
lemma mV:O b6 (N 3951) 14 (N 3951):=c4 ea fi 10094690 (B Ts (B Tt (B (G G2) (B Jm V))))
lemma mW:O b6 (N 3959) 14 (N 3959):=N1 Yx
lemma mX:O b6 dp 14 dp:=c4 ea fi 9852962 (B Tr (B (G G3) (B (G W2) (B To V))))
set_option maxHeartbeats 0 in
lemma mY:O b6 (N 3965) 14 (N 3965):=c4 ea fs 0x9249249259669a28a3 (B Rk (B kJ (B Rl (B Ht (B Rj (B Ri (B (G W2) (B (G J9) (B (G Hw) (B (G V4) (B (G Bf) (B (G Wu) V))))))))))))
set_option maxHeartbeats 0 in
lemma mZ:O b6 dw 14 dw:=c4 ea ep 0xa28a28a28a28a28a28a28a69a69a69a69aa49269a79e79e79e79e69e79e79e79e79a69a6a28a28a28a28a28a28a289e8a69a69a69a29a69a69a69a69a699a69a69a69a59a69e69e79e79e7a28a28a29a69a638669a69a69a28e39249a69a69669a69a38e49249228e4 (B (G Hv) (B (G Rs) (B (G Rt) (B Bb (B Rp (B Ro (B Mg (B (G Bi) (B (G Hz) (B (G Hg) (B (G Rn) (B (G Hf) (B Zo (B (G W2) (B (G Bg) (B (G K2) (B (G Ru) (B (G Hh) (B (G Dh) (B (G Dg) (B (G Wr) (B (G Ld) (B (G q1D) (B (G C7) (B (G Ng) (B (G Ic) (B (G Ib) (B (G Ia) (B (G Ea) (B kL (B (G Id) (B (G X5) (B (G Hu) (B (G Rm) (B (G Ba) (B (G K9) (B (G P3) (B (G Mj) (B (G Y0) (B (G X3) (B (G Bz) (B (G Lc) (B (G Jh) (B (G Wq) (B (G O2) (B (G Lb) (B (G Hy) (B (G Ih) (B (G K4) (B (G Tq) (B (G Jj) (B (G Bc) (B (G Ii) (B (G Q6) (B (G X7) (B (G X9) (B (G X6) (B (G Je) (B (G Wo) (B (G Wp) (B (G Lz) (B (G U6) (B (G Tl) (B (G Wk) (B (G Ji) (B (G Wl) (B (G Q5) (B (G Wj) (B (G Tp) (B (G Hx) (B (G Ma) (B (G Mb) (B (G Wn) (B (G Wm) (B (G Ca) (B (G Wi) (B (G Mn) (B (G Hi) (B (G P5) (B (G Q3) (B (G Ie) (B (G J2) (B (G Jd) (B (G K3) (B (G X1) (B (G P0) (B (G t5) (B (G K8) (B (G o8) (B (G C5) (B (G F9) (B (G Q4) (B (G G4) (B (G Hr) (B (G He) (B (G Hs) (B (G V8) (B (G Ks) (B (G Cz) (B (G B8) (B (G W7) (B (G De) (B (G Df) (B (G W1) (B (G W3) (B (G K0) (B (G B3) (B (G O3) (B (G Dl) (B (G F6) (B (G W0) (B (G O4) (B (G F8) (B (G Cr) (B (G V1) (B (G Mh) (B (G W9) (B (G X0) (B (G G1) (B (G u7) (B (G W6) (B (G P2) (B (G Dw) (B (G Lt) (B (G U5) (B (G V7) (B (G Bh) (B (G Ig) (B (G If) (B (G Ko) (B (G y4) (B (G Ms) (B (G Mr) (B (G Mt) (B (G Ec) (B (G y3) (B (G Mv) (B (G Mu) (B (G Mq) (B (G Mp) V))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma nA:O b6 (N 4015) 14 (N 4015):=c4 ea ep 0xa69aa9a6aaaaaaa8669a79e79e79e8a28a28a279e7a28a29a6aaaa9659649269a79e79e79a6a28a28a28a279e8a28a28a28a69a69a69a69a69a69a69a69a649269a69a69a69a69e79e79e79a69a79e79e8a28a28a28a69a69a69a69a698e49259659669a69a5964924 (B We (B Wf (B Cm (B Dn (B Xf (B Wc (B Dd (B Wd (B Jz (B (G V6) (B (G Ud) (B (G Ly) (B (G B7) (B (G Xc) (B (G Vs) (B (G Me) (B (G Cc) (B (G Xx) (B (G C6) (B (G Ee) (B (G Uq) (B (G Xw) (B (G v3) (B (G Up) (B (G Jl) (B (G m4) (B Jy (B Wa (B Vy (B (G B1) (B (G J5) (B (G x9) (B (G P0) (B (G B8) (B (G W7) (B (G P1) (B (G W1) (B (G Yf) (B (G Lk) (B (G W3) (B (G B3) (B (G O3) (B (G F6) (B (G O4) (B (G Kw) (B (G Vv) (B (G Kp) (B (G V1) (B (G Xv) (B (G Md) (B (G Mc) (B (G Dt) (B (G Du) (B (G My) (B (G Ye) (B (G Mh) (B (G W9) (B Dc (B Xe (B Wb (B Vz (B Un (B Uo (B (G u7) (B (G W6) (B (G q5) (B (G B9) (B (G J4) (B (G Dw) (B (G aC) (B (G G6) (B (G Lt) (B (G Xo) (B (G Jn) (B (G U8) (B (G Ci) (B (G Wv) (B (G U7) (B (G Rv) (B (G Ug) (B (G Ju) (B (G Lw) (B (G lZ) (B (G Yc) (B (G P4) (B (G Yb) (B (G Yd) (B (G J6) (B (G K8) (B (G F9) (B (G Ho) (B (G Hp) (B (G Ih) (B (G De) (B (G Df) (B (G Dl) (B (G W0) (B (G Bc) (B (G Ii) (B (G W8) (B (G Dp) (B (G Jv) (B (G B6) (B (G t1) (B (G Kx) (B (G Ua) (B (G Lo) (B (G Dr) (B (G P2) (B (G Zn) (B (G Ww) (B (G Cf) (B (G Qt) (B (G Xr) (B (G mA) (B (G O6) (B (G G0) (B (G t5) (B (G o8) (B (G C5) (B (G Q4) (B (G Vi) (B (G Kr) (B (G Vj) (B (G Cz) (B (G K0) (B (G F8) (B (G Kq) (B (G Cr) (B Wg (B (G Uf) (B (G Js) (B (G Xk) (B (G Uc) (B (G Vp) (B (G Xs) (B (G Lv) (B (G X0) (B (G G1) (B (G Cx) V))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma nB:O b6 dm 14 dm:=c4 ea fi 9582944 (B (G G3) (B Le (B (G Me) (B (G Q2) V))))
lemma nC:O b6 (N 4029) 14 (N 4029):=c4 ea fi 9586916 (B Rf (B kD (B (G J9) (B (G J8) V))))
lemma nE:O b6 da 14 da:=c4 ea fi 9316576 (B G2 (B Dk (B Ya (B (G W5) V))))
lemma nF:O b6 cx 14 cx:=c4 ea fi 9058528 (B G3 (B Lg (B Rg (B Xz V))))
abbrev fF:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:p8 b6 e9 gh ea 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:(k8 ea 0 0 14 [] b6 (i4 b6 e9 [] d5)).all (fun s=>fF.any (fun m=>s.ws.map H.tt==N m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:Ac b6 14:=eB fJ Pa dY (J mB (J mC (J mD (J mE (J mF (J q1b (J mG (J q1i (J mH (J gL (J mI (J mJ (J mK (J gM (J mL (J mM (J q1R (J mN (J mO (J kC (J gN (J mP (J mQ (J mR (J mS (J mT (J kH (J mU (J kI (J mV (J mW (J mX (J mY (J mZ (J gO (J kM (J nA (J gP (J nB (J nC (J kP (J gQ (J gR (J nE (J gS (J nF (J gT (J lY (J gU g6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Ag:List (Nat×Nat):=[]
abbrev D6:Nat:=16285185663
lemma Pg:D6≠0/\D6≠b6:=by decide +kernel
lemma dD:u9 (Qi.map (fun p=>(D6:ℕ).testBit (6*p.1.val+p.2.val)))=D6:=by decide +kernel
lemma eQ:j4 Ag b6=b6:=by decide +kernel
lemma dW:j4 Ag D6=e9&&&b6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:(P8 b6).image (j4 Ag)=P8 b6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Gp g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(16285185663:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g7 b6 (P8 b6) (f5 A3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp fK i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f5 A3 i=0
      . exact Or.inl hx0
      . by_cases hx1:f5 A3 i=b6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (eM Ql (Nat.le_of_not_lt h))
 have hfin:f5 (T6 C.gates A3) C.output=D6:=by
  rw [← dD,f5,eS,List.map_map]
  congr 1;unfold A3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=L9 (nu2:=1) (eT D6 C.gates hF Pg.1 Pg.2 12 A3 (P8 b6) Ql gW hinv C.output hfin) hs (by rw [aW];exact hN)
 have moved:=Oa Ag b6 D6 14 1 (P8 b6) hb
 rw [eQ,dW,dV] at moved
 exact eE moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem iQ (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (16285185663:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125017__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Gr:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,2]⟩,⟨.or,[3,9]⟩,⟨.or,[6,13]⟩,⟨.and,[12,14]⟩,⟨.or,[8,1]⟩,⟨.or,[10,15]⟩,⟨.or,[5,17]⟩,⟨.or,[6,16]⟩,⟨.and,[18,19]⟩,⟨.or,[0,20]⟩,⟨.or,[17,16]⟩,⟨.not,[22]⟩,⟨.or,[7,13]⟩,⟨.and,[23,24]⟩,⟨.or,[25,21]⟩],26⟩
theorem iN:PEqualNP.MetaComplexity.FanInTwo Gr:=by
 intro g hg
 simp only [Gr,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125017__k15_aux
open PEqualNP.Outside.V_meta_125017__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125017__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16285185663 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16285185663 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Gr, iN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => iQ C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
