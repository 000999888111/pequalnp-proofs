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
namespace PEqualNP.Outside.V_meta_125145__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, false_and → BC, or_eq_false_iff → BK, toNat_true → BL, or_false → BV, and_true → BW, and_self → BX
open Nat renaming rec → AD, zero_lt_succ → AG, testBit_mod_two_pow → AO, testBit_div_two_pow → AP, succ_lt_succ → AX, testBit_shiftRight → BB, le_succ_of_le → BS, xor_assoc → BU, mul → BY, beq_refl → BZ, pow → CA
open List renaming append_nil → AE, rec → AF, range → AH, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AQ, any_map → AS, getD_cons_zero → AY, getD_cons_succ → AZ, append_of_mem → BA, any_eq_false → BD, getElem?_eq_none → BE, mem_append_right → BF, mem_flatMap → BG, reverse_nil → BH, perm_middle → BJ, toFinset_cons → BQ, mem_singleton → BR, getElem?_map → BT
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AR, disjoint_empty_right → AT, filter_insert → AU, singleton_injective → AV, mem_union → AW, insert_erase → BM, notMem_empty → BN, empty_subset → BO, insert_comm → BP
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
lemma ac:(AB=AC)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=AC)=(a=AC\/b=AC):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=AC)↔(a=AC/\b=AC):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=AC)=(a=AC/\b=AC):=Bool.and_eq_true a b
lemma ag:(!AC)=AB:=rfl
lemma ah:(!AB)=AC:=rfl
lemma ai(b:Bool):(AC&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(AC||b)=AC:=Bool.true_or b
lemma ak(b:Bool):(AB||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ar(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma au{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aw{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma ax{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ay{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma az{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma aF{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aN{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma ba{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bb{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bc{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bd(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma be(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bf(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bg(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bh{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bi(b:Bool):(b&&AB)=AB:=Bool.and_false b
lemma bj{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bk{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AC)↔∀x∈l,p x=AC:=List.all_eq_true
lemma bl{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AC↔a∈l:=List.contains_iff_mem
lemma bm{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bn{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bo{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bp{α:Type*}{l:List α}{p:α->Bool}:l.any p=AC↔∃x∈l,p x=AC:=List.any_eq_true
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
def k7:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def n3:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n3 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n3 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n3 u (un - 1) (insert z d) av)
def My (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t5 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,My bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j4:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t5 bop uop AB s z s'/\j4 nu zs s') \/
   (0 < nu/\t5 bop uop AC s z s'/\j4 (nu - 1) zs s')
variable {bop uop goal}
lemma G3 {k e d:ℕ} {o:ab α} (h:k7 bop uop goal k e o) (g:e<=d):k7 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma Y1 {k n c nu2:ℕ} {f:ab α} (h:k7 bop uop goal k c f) (e:k<=n) (d:c<=nu2):k7 bop uop goal n nu2 f:=by
 have i:k7 bop uop goal k nu2 f:=G3 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma J8 {k nu:ℕ} {f e:ab α} (h:k7 bop uop goal k nu f) (c:f ⊆ e):k7 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bx z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bx z c)⟩)
lemma Cr {u un:ℕ} {d j i:ab α} (h:n3 bop uop u un d j) (f:i ⊆ j):n3 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Ls {u un m f:ℕ} {d r:ab α} (p:n3 bop uop u un d r) (s:k7 bop uop goal m f r):k7 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using G3 (J8 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Le {u un:ℕ} {c d:ab α} (h:n3 bop uop u un c d):n3 bop uop (u+1) un c d:=inl h
lemma Lh {u un:ℕ} {d g:ab α} (h:n3 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n3 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bx z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Li {u un:ℕ} {d m:ab α} (h:n3 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n3 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bx z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma La {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:n3 bop uop u un h s) (p:t5 bop uop e s z m):n3 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ ci;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using Cr (Lh o l q j i) (bx z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using Cr (Li o l i) (bx z d)
lemma Lb {d c:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal d g s) (i:d<=c):j4 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Lq {k nu:ℕ} {l:ab α} (h:k7 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j4 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BS d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BS d,t,sub,g⟩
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
      simpa[c,BM f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BS d,t,sub,Lb g (by omega)⟩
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
      simpa[c,BM f] using g
lemma Ku {nu:ℕ} {j:W α} {s:ab α} (h:j4 bop uop goal nu j s):k7 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact ct goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,J8 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,J8 m e⟩)
lemma p5 {nu:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bz ({a,b}:ab α) c;have o:=cl a {b};simp only[bw] at o;simp only[aN];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bz ({a}:ab α) c;simp only[bw,aN] at m ⊢;omega
lemma gK (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:j4 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . exact ⟨a,bo _ (by simp),f a w l i⟩
    . exact ⟨w,bn _ c,i⟩
lemma gL (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:j4 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases ba.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Cy (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=p5 f;rw[bm e] at l;have o:=bz ({a,b}:ab α) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aN] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases ba.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=p5 f;rw[bm e] at l;have o:=bz ({a}:ab α) c;simp only[bw,aN] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def P5 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,My bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def m9:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (P5 bop uop AB ls s z s'/\m9 nu z zs s') \/
   (0 < nu/\P5 bop uop AC ls s z s'/\m9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o4 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:m9 bop uop goal nu p j s):j4 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma gQ {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:m9 bop uop goal nu m i s) (l:s.card=i.length+1):m9 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=p5 (o4 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bz ({a,b}:ab ℕ) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aN] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=p5 (o4 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bz ({a}:ab ℕ) c;rw[j] at l;simp only[bw,aN] at t l;omega
lemma iH {o m:aa} {s0 s1 h7:ab ℕ} {c j:ℕ} (h1:t5 bop uop o s0 c s1) (h2:t5 bop uop m s1 j h7) (b2:¬ P5 bop uop m c s1 j h7):(∃ d2 ⊆ s0,t5 bop uop o d2 c h7)\/(j < c/\∃ sm,t5 bop uop m s0 j sm/\t5 bop uop o sm c h7):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bL _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=co (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bL _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BM z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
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
   . ext x;simp only[AW,ba];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BP]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AW];tauto
   . intro t;rcases ba.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ ci)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BP]
def K7:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\K7 xs ys)
 | _,_=>False
lemma gP (c:W ℕ) {e d:W ℕ} (h:K7 e d):K7 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma iV:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ K7 m h:=by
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
def u8 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t5 bop uop AB s0 z sm/\u8 bop uop un zs sm s) \/
   (0 < un/\t5 bop uop AC s0 z sm/\u8 bop uop (un - 1) zs sm s)
lemma hE {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:u8 bop uop d p f l) (s:u8 bop uop e q l j):u8 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma iI {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:u8 bop uop un p f e) (g:t5 bop uop c e z d):u8 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply hE h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma gC {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:u8 bop uop d p f j) (r:j4 bop uop goal e q j):j4 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma gM {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:u8 bop uop un p r s):n3 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   n3 bop uop u d f o->u8 bop uop c p o l ->
   n3 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=La q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=La q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma gG:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),u8 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\u8 bop uop c L e d/\t5 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ch] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BL];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma gZ {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j4 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j4 bop uop goal o ys l3)->¬ K7 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->u8 bop uop h m s0 s->j4 bop uop goal f l s->m9 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    t5 bop uop p s z2 c ->
    j4 bop uop goal i l c ->
    P5 bop uop p (m.getLastD 0) s z2 c /\
    m9 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:P5 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,h7,hz,hs,s1⟩;exact ⟨A,m0,h7,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      gG d.reverse h z1 s0 s (hp ▸ b0)
     rcases iH o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n3 bop uop d.reverse.length e1 d3 l3 :=
        Cr (gM p0 a0) e4
       have a2:j4 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BL];omega,q,by simpa using e⟩⟩
       have l1:k7 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Ku a2
       have h0:k7 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        G3 (Ls k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Lq h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aN,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:j4 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:j4 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BL];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BL];omega,d1,by simpa using h1⟩⟩
       have e3:j4 bop uop goal o ys s0 :=
        Lb (gC a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aN,length_nil] at a1 ⊢;omega
       have r0:K7 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact gP d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u8 bop uop (h+p.toNat) (m++[z2]) s0 c:=iI b0 r;have heq':(m++[z2])++l=g:=by simpa[ay] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma iK {k nu:ℕ} {g:ab ℕ} (h:k7 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,m9 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Lq h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j4 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j4 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j4 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  iV t (fun xs=>∃ s ⊆ g,j4 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=gZ y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma kN {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma kY {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma O5 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 kN L f c e d
lemma l4 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 kY L f s c e d
lemma a9 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma kP {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(ax.mp h).elim (fun e=>e ▸ d) (c _)
lemma W5 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bs g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma kW {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[ax] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BA e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BA i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma j3 (a b:ℕ):land a b=a&&&b:=rfl
lemma i9 (a b:ℕ):lor a b=a|||b:=rfl
lemma v7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma n5 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def f4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Y6 (x l:ℕ):f4 x l=(x/64^l) % 64:=by
 unfold f4;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma p8 (x:ℕ):f4 x 0=x % 64:=by rw[Y6];simp
lemma p7 (x l:ℕ):f4 x (l+1)=f4 (x/64) l:=by rw[Y6,Y6,Nat.div_div_eq_div_mul,ce,cf]
lemma A8 (x y l:ℕ):f4 (x&&&y) l=f4 x l&&&f4 y l:=by unfold f4;apply ao;intro r;simp only[al,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma z7 (x y l:ℕ):f4 (x|||y) l=f4 x l|||f4 y l:=by unfold f4;apply ao;intro r;simp only[al,an,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Cv:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f4 x l+f4 y l < 64)->x+y < 64^L/\∀ l < L,f4 (x+y) l=f4 x l+f4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using o);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using j);have h0:x % 64+y % 64 < 64:=by simpa[p8] using c 0 (AG L)
  have d:∀ l < L,f4 (x/64) l+f4 (y/64) l < 64:=fun l h=>by
   simpa[p7] using c (l+1) (AX h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ce,cf]
    omega
  . cases l with
    | zero=>rw[p8,p8,p8,f]
    | succ l=>rw[p7,p7,p7,g];exact e l (cs h)
lemma o3:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f4 y l<=f4 x l)->x - y < 64^L/\∀ l < L,f4 (x - y) l=f4 x l - f4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using m);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using q);have h0:y % 64<=x % 64:=by simpa[p8] using g 0 (AG L)
  have c:∀ l < L,f4 (y/64) l<=f4 (x/64) l:=fun l e=>by
   simpa[p7] using g (l+1) (AX e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,f4 b l<=f4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cc (by simpa[ce,cf] using v);have hb':b/64 < 64^k:=cc (by simpa[ce,cf] using t);have hhd:b % 64<=a % 64:=by simpa[p8] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[p7] using h (l+1) (AX e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[p8,p8,p8,f]
  | succ l=>rw[p7,p7,p7,j];exact d l (cs e)
def j6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j6 L
def l5 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l5 K rest
lemma B8:∀ (L x:ℕ),x < 64^L->(x&&&j6 L=j6 L<->∀ l < L,32<=f4 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[j6]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using j)
  have d:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AO,AO];by_cases g:r < 6
       . simp only[g,decide_true,ai];rw[<- al,h]
       . simp[g]
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AP,AP,<- al,h]
   . rintro ⟨o,q⟩;apply ao;intro r;by_cases g:r < 6
     . have c:(64:ℕ)=2^6:=by decide
       have f:=congrArg (fun n=>n.testBit r) o;rw[al,c,AO,AO] at f;simp only[g,decide_true,ai] at f;rw[al];exact f
     . have c:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have f:=congrArg (fun n=>n.testBit (r - 6)) q;rw[al,c,AP,AP] at f;rw[hr',al];exact f
  rw[d];unfold j6;have t:(32+64*j6 L) % 64=32:=by omega
  have y:(32+64*j6 L)/64=j6 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[p8];exact z
    | succ l=>rw[p7];exact m l (cs p)
  . intro h;exact ⟨by simpa[p8] using h 0 (AG L),
     fun l p=>by simpa[p7] using h (l+1) (AX p)⟩
lemma W8 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):l5 K c < 64^c.length/\∀ l < c.length,f4 (l5 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[l5],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (bR _ m));have i:32+K - p.2 < 64:=by omega
  unfold l5;refine ⟨?_,fun l h=>?_⟩
  . simp only[aN,ce,cf];omega
  . cases l with
    | zero=>rw[p8];simp only[AY];omega
    | succ l =>
     rw[p7];have f:((32+K - p.2)+64*l5 K d)/64=l5 K d:=by omega
     rw[f];simpa[AZ] using e l (cs h)
lemma x6 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Ef {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Y7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma jC {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma hV {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma iJ {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma jD {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma jG {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma w4 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def t4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*t4 n
lemma Kt (L l:ℕ) (e:l < L):f4 (t4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold t4;cases l with
  | zero=>rw[p8];omega
  | succ l =>
   rw[p7];have c:(1+64*t4 L)/64=t4 L:=by omega
   rw[c];exact d l (cs e)
lemma gF (L:ℕ):j6 L=32*t4 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold j6 t4;rw[c];omega
lemma iC (L:ℕ):shiftRight (j6 L) 5=t4 L:=by
 change (j6 L)>>>5=t4 L;rw[Nat.shiftRight_eq_div_pow,gF];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Ml (x y l:ℕ):f4 (x^^^y) l=f4 x l^^^f4 y l:=by unfold f4;apply ao;intro r;simp only[al,ar,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma hW:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f4 x l=f4 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using e);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using d);have h0:x % 64=y % 64:=by simpa[p8] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[p7] using c (l+1) (AX h))
  omega
lemma jH {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma jQ {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma X2 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cc (by simpa[ce,cf] using e);have hy':y/2 < 2^k:=cc (by simpa[ce,cf] using d);have hih:=g (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,an]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,al,ar,an]
   have f:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[f,f,f,an,al,ar,an];cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have c:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=i (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) c)
  (lt_of_le_of_lt (le_max_right a b) c)
 omega
lemma J4 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact X2 (a&&&b) a
lemma Cz (a b:ℕ):a&&&b<=b:=by rw[bg];exact J4 b a
lemma Dx {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact X2 a b
end BitPacked
section MaskOps
def g3 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g9 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def j7 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma kR (M a b:ℕ):g3 M a b=g3 M b a:=by simp[g3,bg,be,Finset.pair_comm]
lemma E3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma P9 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,ar] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma P6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Lj {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:j7 c o (a&&&c)) (p:j7 c o (b&&&c)) (q:z ∈ g3 M a b):j7 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ g3 c t s):=by
 simp only[g3,bb,ba,bc] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[E3] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bg,E3];simpa[cd] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bf,cd];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cd];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
     . rw[G7] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,be,P6 (by rw[bf,cd])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,ck];exact inr (inr e)
         . rw[g,P6 (by rw[bf,cd])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
lemma Lk {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:j7 c h (a&&&c)) (i:z ∈ g9 M a):j7 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g9 c o):=by
 simp only[g9,bb,bc] at i;rcases i with ⟨rfl,_⟩;rw[P9 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,bb.mpr ⟨ct _,l,j⟩⟩
def h9 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma C2 (c w:ℕ):h9 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h9;simp
lemma Dq {d x y:ℕ} {c:ab ℕ} (h:j7 d c y):j7 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma W6 {c a b z:ℕ} {h:ab ℕ} (d:h9 c a=AC) (e:j7 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j7 c h (z&&&c):=by
 rcases (C2 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[E3,g];exact inl (by simp)
 . rw[G7,g,Nat.zero_or];exact e
 . rw[E3,f,bg,bf,cd];exact e
 . rw[G7,f,be,P6 (by rw[bf,cd])];exact inr (inl rfl)
lemma Kn {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),j4 (g3 M) (g9 M) f nu zs s->(∀ w ∈ s,j7 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h9 d w=AC)).card<=zs.length/\k7 (g3 d) (g9 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h9 d f=AB:=by cases h:h9 d f;rfl;exact ((C2 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>h9 d w=AC)=∅:=by ext x;simp only[bb,bc,BN,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (ct _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,j7 d t (w&&&d))->∀ w ∈ insert z c,j7 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (ba.mp hw).elim (fun he=>he ▸ inr (inr (bL _ _))) (fun k1=>Dq (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,j7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>h9 d w=AC)).card <= (c.filter (fun w=>h9 d w=AC)).card+(if h9 d a=AC then 1 else 0)+(if h9 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bz (({a,b}:ab ℕ).filter (fun w=>h9 d w=AC)) (c.filter (fun w=>h9 d w=AC))
     have k2:(({a,b}:ab ℕ).filter (fun w=>h9 d w=AC)).card <= (if h9 d a=AC then 1 else 0)+(if h9 d b=AC then 1 else 0):=by
      rw[AU,Finset.filter_singleton];split_ifs;exact le_trans (cl _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h9 d w=AC)).card=(c.filter (fun w=>h9 d w=AC)).card+(if h9 d z=AC then 1 else 0):=by
     rw[AU];split_ifs with hf;exact bm (fun hm=>d2 (bb.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[g3] using (bb.mp hz).1
    have v:h9 d a=AC->h9 d b=AC->h9 d z=AC:=fun j l=>by
     rw[C2] at j l ⊢;rcases d3 with rfl | rfl
     . rw[E3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[G7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h9 d a=AC\/h9 d b=AC\/h9 d z=AC
    . have i:j7 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact W6 j a1 d3
       . exact W6 l o (d3.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be])))
       . exact ((C2 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aN];cases j:h9 d a<;>cases l:h9 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cv.mpr j,cv.mpr l,cv.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Lj t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aN];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,j7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bc.mp (bb.mp hz).1
    have q:h9 d z=h9 d a:=by
     rw[e3,Bool.eq_iff_iff,C2,C2,P9 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BU] using congrArg (d^^^·) h0;left;simpa[<- BU] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h9 d w=AC)).card <= (c.filter (fun w=>h9 d w=AC)).card+(if h9 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bz (if h9 d a=AC then {a} else ∅) (c.filter (fun w=>h9 d w=AC));split_ifs at hu ⊢<;>simp only[bw,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h9 d w=AC)).card=(c.filter (fun w=>h9 d w=AC)).card+(if h9 d a=AC then 1 else 0):=by
     rw[AU,q];split_ifs with hf;exact bm (fun hm=>d2 (bb.mp hm).1);simp
    by_cases j:h9 d a=AC
    . have i:j7 d t (z&&&d):=((C2 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,G3 r (by omega)⟩
    . rcases Lk c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,G3 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aN];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def A4:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*A4 l
lemma Dv (l:W aa) (i:ℕ):(A4 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[A4]
 | cons b l c =>
  cases i with
  | zero=>simp only[A4,Nat.testBit_zero,AY];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AZ,<- c i];congr 1;simp only[A4];cases b
   . simp
   . simp;omega
lemma Ai (w p:ℕ):beq (land w (CA 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CA 2 pq.1)) 0)) d
def t8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CA 2 pq.2)) 0)) d
lemma rC (c:W (ℕ×ℕ)) (w:ℕ):t9 c w=A4 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (t9 e w))) (BY 2 (t9 e w)) (beq (land w (CA 2 d.1)) 0)=_;rw[Ai,f,br,A4];cases w.testBit d.1<;>simp
lemma rB (c:W (ℕ×ℕ)) (w:ℕ):t8 c w=A4 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (t8 e w))) (BY 2 (t8 e w)) (beq (land w (CA 2 d.2)) 0)=_;rw[Ai,f,br,A4];cases w.testBit d.2<;>simp
lemma Ma {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cm,BT];by_cases h:r < l.length<;>simp[h]
lemma w6 (c:W (ℕ×ℕ)) (w r:ℕ):(t9 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[rC,Dv,Ma]
lemma w5 (c:W (ℕ×ℕ)) (w r:ℕ):(t8 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[rB,Dv,Ma]
lemma lJ (c:W (ℕ×ℕ)) (a b:ℕ):t9 c (a&&&b)=t9 c a&&&t9 c b:=by apply ao;intro r;rw[al,w6,w6,w6];split_ifs<;>simp
lemma mO (c:W (ℕ×ℕ)) (a b:ℕ):t9 c (a|||b)=t9 c a|||t9 c b:=by apply ao;intro r;rw[an,w6,w6,w6];split_ifs<;>simp
lemma lD (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a&&&b)=t8 c a&&&t8 c b:=by apply ao;intro r;rw[al,w5,w5,w5];split_ifs<;>simp
lemma lS (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a|||b)=t8 c a|||t8 c b:=by apply ao;intro r;rw[an,w5,w5,w5];split_ifs<;>simp
lemma lK {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):t9 c (M^^^a)=(2^c.length - 1)^^^t9 c a:=by
 apply ao;intro r;rw[ar,ap,w6,w6];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
lemma lE {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):t8 c (M^^^a)=(2^c.length - 1)^^^t8 c a:=by
 apply ao;intro r;rw[ar,ap,w5,w5];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
def Q3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dz (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def w9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dz (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dz (p,q)).map fun q=>(p,q))
lemma Dd (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ w9 M c d<->g ∈ Q3 M c d:=by
 simp only[w9,Q3,bh,BG,au,bt];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Dz (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Do (M c:ℕ) (e:W ℕ):∀ f ∈ w9 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Dd] at d;simp only[Q3,BG,au,bt,af,cb] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure i2 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive b9 where
 | nil:b9
 | cons:J->ℕ->ℕ->ℕ->ℕ->b9->b9
section FastEval
def V9 {α:Type} (b:ℕ) (a:ℕ->α):α:=a b
lemma Fa {α:Type} (n:ℕ) (f:ℕ->α):V9 n f=f n:=rfl
lemma h8 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma lR (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma Dp {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma jI {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def m6 (a b c d:ℕ):aa:=AA (AA (AA (AA AC AB (ble d a)) AC (beq c a)) AC (beq b a)) AC (beq a 0)
def D5 (a b c:ℕ):aa:=AA (AA (AA AC AB (ble c a)) AC (beq b a)) AC (beq a 0)
lemma lL (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):m6 c a b s=AC:=by
 unfold m6;simp only[n5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma kV (c a s:ℕ) (h:c=0\/c=a\/c < s):D5 c a s=AC:=by
 unfold D5;simp only[n5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma Z0 (c a b s:ℕ):m6 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold m6;simp only[n5];by_cases i:beq c 0=AC
 . simp[beq_eq.mp i]
 . simp only[i,ac,↓reduceIte];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=AC
   . simp[beq_eq.mp h]
   . simp only[h,ac,↓reduceIte];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=AC
     . simp[beq_eq.mp g]
     . simp only[g,ac,↓reduceIte];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c
       . have f:c < s:=by
          by_contra hge;have:ble s c=AC:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',f]
       . have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]
def f9 (b:aa) (a:J):ℕ:=AA (motive:=fun _=>ℕ) a.s0 a.s1 b
def e6 (c:aa) (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun d _ a=>lor (f9 c d) a) b
lemma E6 (d:aa):e6 d []=0:=rfl
lemma v3 (d:aa) (w:J) (c:W J):e6 d (w::c)=(f9 d w)|||e6 d c:=rfl
lemma A9 (d:aa) (c e:W J):e6 d (c++e)=e6 d c|||e6 d e:=by
 induction c with
 | nil=>simp[E6]
 | cons x xs f=>simp[v3,f,bd]
lemma P3 (d:aa) (l:W J):e6 d l.reverse=e6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[az,A9,c,v3,v3,E6,ck,be]
lemma m8 (d:aa) (c:W J) (r:ℕ):(e6 d c).testBit r=c.any (fun w=>(f9 d w).testBit r):=by
 induction c with
 | nil=>simp[E6]
 | cons w c e=>simp[v3,e]
def c6 (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun c _ a=>lor c.s0 a) b
def f3 (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun c _ a=>lor c.s1 a) b
def L1 (a:aa):W J->W ℕ | []=>[] | _::tl=>let d:=L1 a tl;match tl,d with | [],_=>[0] | w2::_,h7::_=>lor (f9 a w2) h7::d | _,[]=>[0]
lemma jX (d:aa):∀ c:W J,L1 d c=match c with | []=>[] | _::e=>e6 d e::L1 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold L1
   simp only[f];rfl
lemma l9 (c:W J):c6 c=e6 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c6 c)=lor w.s0 (e6 AB c);rw[d]
lemma K4 (c:W J):f3 c=e6 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (f3 c)=lor w.s1 (e6 AC c);rw[d]
def j1:W J->ℕ | []=>0 | w::tl=>lor w.tt (j1 tl)
lemma O7 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(j1 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[j1,i9,an,ad];rcases ax.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Lv {w:J} {ws:W J} (d:w ∈ ws):w.tt<=j1 ws :=
 Dx (fun _ c=>O7 d c)
lemma iL {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (j1 ws) :=
 Dx fun r h=>by
  simp only[i9,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (O7 e d)
lemma iM {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=j1 ws :=
 Dx fun r h=>by
  simp only[i9,an,ad] at h
  rcases h with f | e
  . exact O7 d f
  . exact O7 c e
def g2:W J->ℕ | []=>0 | w::tl=>w.s1|||g2 tl
def f2:W J->ℕ | []=>0 | w::tl=>(w.s1&&&g2 tl)|||f2 tl
lemma K1 (c d:W J):g2 (c++d)=g2 c|||g2 d:=by
 induction c with
 | nil=>simp[g2]
 | cons w tl e=>simp[g2,e,bd]
lemma Du (d c:W J):f2 (d++c)=(g2 d&&&g2 c)|||f2 d|||f2 c:=by
 induction d with
 | nil=>simp[g2,f2]
 | cons w e f=>simp only[ca,f2,g2,K1,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (g2 e).testBit r<;>cases (g2 c).testBit r<;>cases (f2 e).testBit r<;>cases (f2 c).testBit r<;>rfl
lemma P4 (l:W J):g2 l.reverse=g2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[az,K1,c];simp[g2,be]
lemma A6 (c:W J):g2 c=f3 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||g2 d=lor w.s1 (f3 d);rw[e];rfl
lemma Mg (l:W J):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[az,Du,P4,c];simp only[g2,f2,ck,Nat.and_zero];rw[bg,be]
lemma Dt (c:W J) (r:ℕ):(g2 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[g2]
 | cons w tl d=>simp[g2,d]
lemma J3 (i:W J) (r:ℕ):(f2 i).testBit r=AB->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AC->t.s1.testBit r=AC->e=t:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l t j p o;simp only[f2,an,al,BK,Bool.and_eq_false_iff] at h;rcases ax.mp l with rfl | d<;>rcases ax.mp j with rfl | c
  . rfl
  . exfalso
    have m:(g2 q).testBit r=AC:=by
     rw[Dt,bp];exact ⟨t,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(g2 q).testBit r=AC:=by
     rw[Dt,bp];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d t c p o
def y3 (d:W J) (a b:ℕ) (f:ℕ->ℕ->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->aa) (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma C5 (c:W J):∀ s d k,y3 c s d k=k (s|||g2 c) (d|||(s&&&g2 c)|||f2 c):=by
 induction c with
 | nil=>intro s d k;simp[y3,g2,f2]
 | cons w e f =>
  intro s d k;change y3 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[g2,i9,bd]
  . simp only[g2,f2,i9,j3];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g2 e).testBit r<;>cases (f2 e).testBit r<;>rfl
def k8 (a:ℕ) (b:J):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def B0 (a:ℕ) (b:J):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def n4 (d:ℕ):W J->ℕ | []=>0 | w::tl=>B0 d w|||n4 d tl
lemma Dg (c:ℕ) (d e:W J):n4 c (d++e)=n4 c d|||n4 c e:=by
 induction d with
 | nil=>simp[n4]
 | cons w tl f=>simp[n4,f,bd]
lemma Lp (c:ℕ) (l:W J):n4 c l.reverse=n4 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[az,Dg,d];simp[n4,be]
lemma iP (c:ℕ) (d:W J) (r:ℕ):(n4 c d).testBit r=d.any (fun w=>(B0 c w).testBit r):=by
 induction d with
 | nil=>simp[n4]
 | cons w tl e=>simp[n4,e]
def m5 (b:ℕ) (e:W J) (a:ℕ) (f:ℕ->aa):aa:=AF (motive:=fun _=>ℕ->aa) f (fun d _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Y2 (c:ℕ) (e:W J):∀ d k,m5 c e d k=(e.all (k8 c)&&k (d|||n4 c e)):=by
 induction e with
 | nil=>intro d k;simp[m5,n4]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (m5 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (m5 c f (lor d w.a0) k) (m5 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[n5,g,all_cons,k8,B0,n4,i9,bd];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def j9 (a:ℕ) (c:W J):aa:=y3 c 0 0 fun _ e=>let b:=xor a e;m5 b c 0 fun d=>beq d a
lemma G4 (c:ℕ) (d:W J):j9 c d=(d.all (k8 (c^^^f2 d))&&beq (n4 (c^^^f2 d) d) c):=by unfold j9;rw[C5,Y2];simp
def y6 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) AC (beq (lor f d) b)) AC (beq (lor e c) b)) AC (beq (lor e d) b)
def e7 (c b a:W J):W J:=c.reverse++(b.reverse++a)
def H7 (d:ℕ) (b:W J):aa:=AF (motive:=fun _=>aa) AB (fun c _ a=>AA a AC (beq d c.tt)) b
lemma Z4 (z:ℕ) (c:W J):H7 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (H7 z d) AC (beq z x.tt)=_;rw[n5,e,br,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w7 (a b:ℕ) (c:W J):aa:=AA (AA (AA AC AB (H7 b c)) AB (beq b a)) AB (beq b 0)
def G8 (b:ℕ) (a:W J):aa:=AA (AA AC AB (H7 b a)) AB (beq b 0)
def H2 (a c:ℕ) (b:W J):aa:=AA (AA AC AB (H7 c b)) AB (beq c a)
lemma Mb {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w7 c z d=AC:=by
 unfold w7;simp only[n5,Z4]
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
  . exact absurd (bl.mp h) e
 simp only[l,j,i,ac,↓reduceIte]
lemma gN {c z:ℕ} {d:W J} (h:w7 c z d=AC):G8 z d=AC:=by unfold w7 at h;unfold G8;simp only[n5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H7 z d<;>simp_all
lemma gV {c z:ℕ} {d:W J} (h:w7 c z d=AC):H2 c z d=AC:=by unfold w7 at h;unfold H2;simp only[n5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H7 z d<;>simp_all
def Fl (c a:W J) (d:W J->aa):aa:=AF (motive:=fun _=>W J->aa) (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma mP (d:W J):∀ c k,Fl d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Fl d (x::c) k=_;rw[e];simp
def n1 (a:ℕ) (b:W J):aa:=AF (motive:=fun _=>aa) AB (fun c d _=>AF (motive:=fun _=>aa) (beq c.tt a) (fun _ _ _=>AB) d) b
lemma H0 (c:ℕ) (d:W J):n1 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[n1];rfl
  | cons _ _=>simp[n1]
def z9 (d:aa) (a b:ℕ) (f:W J):aa:=AF (motive:=fun _=>aa) AB (fun c h _=>AF (motive:=fun _=>aa) (AA (AA AB (beq c.tt b) d) AC (beq c.tt a)) (fun g e _=>AF (motive:=fun _=>aa) (AA (beq (lor c.tt g.tt) a) AC (beq (land c.tt g.tt) a)) (fun _ _ _=>AB) e) h) f
def x5 (k:aa) (g a b:ℕ) (n:W J):aa:=AF (motive:=fun _=>aa) AB (fun d o _=>AF (motive:=fun _=>aa) (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e l _=>AF (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h m _=>AF (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _=>AB) m) l) o) n
def Aj (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun _ _ a=>succ a) b
lemma B2 (c:W J):Aj c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change Aj _+1=_+1;rw[d]
def o9 (a g d c e f b:ℕ) (j k:J) (n:J->aa):aa:=AD (motive:=fun _=>aa) AB (fun g _=>AD (motive:=fun _=>aa) AB (fun d _=>AD (motive:=fun _=>aa) AB (fun c _=>AD (motive:=fun _=>aa) AB (fun e _=>AD (motive:=fun _=>aa) AB (fun f _=>AD (motive:=fun _=>aa) AB (fun b _=>AD (motive:=fun _=>aa) AB (fun l _=>AD (motive:=fun _=>aa) AB (fun m _=>AD (motive:=fun _=>aa) AB (fun h _=>AD (motive:=fun _=>aa) AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def p4 (a g d c e f b:ℕ) (j k:J) (n:J->aa):aa:=AD (motive:=fun _=>aa) AB (fun g _=>AD (motive:=fun _=>aa) AB (fun d _=>AD (motive:=fun _=>aa) AB (fun c _=>AD (motive:=fun _=>aa) AB (fun e _=>AD (motive:=fun _=>aa) AB (fun f _=>AD (motive:=fun _=>aa) AB (fun b _=>AD (motive:=fun _=>aa) AB (fun l _=>AD (motive:=fun _=>aa) AB (fun m _=>AD (motive:=fun _=>aa) AB (fun h _=>AD (motive:=fun _=>aa) AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def a8:W J->b9 | []=>.nil | w::tl=>.cons w (f3 tl) (c6 tl) (f2 tl) (lor w.tt (j1 tl)) (a8 tl)
def Ee (b:b9):W J:=b9.rec (motive:=fun _=>W J) [] (fun c _ _ _ _ _ a=>c::a) b
lemma De (c:W J):Ee (a8 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::Ee (a8 d)=w::d;rw[e]
def Z2 (h:W J) (b c a f:ℕ) (d:b9) (i:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->b9->aa) i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Eu (b:W J) (c:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=Fl b [] fun a=>Z2 a 0 0 0 0 .nil c
def C6 (j:ℕ) (h:W J) (b c a f:ℕ) (e:b9) (i:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->b9->aa) i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) AB (beq j d.tt)) h b c a f e
def R2 (a:ℕ) (c:b9):aa:=b9.rec (motive:=fun _=>aa) AB (fun e _ _ _ d _ b=>AA AB (AA b AC (beq a e.tt)) (beq (land a d) a)) c
def P0 (k:ℕ) (f e:W J) (c:b9) (m:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=b9.rec (motive:=fun _=>aa) (C6 k e 0 0 0 0 .nil fun h g a j b=>C6 k f h g a j b m) (fun l d i a j _ _=>C6 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>C6 k f h g a' j' b m) c
def u4 (b:ℕ) (e f:J) (d c:W J) (a:b9) (g:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=AA (AA (AA (AA (P0 b d c a g) AB (R2 b a)) AB (beq b f.tt)) AB (beq b e.tt)) AB (beq b 0)
def u5 (b c:ℕ) (f g:J) (e d:W J) (a:b9) (h:ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=AA (AA (AA (AA (P0 c e d a h) AB (R2 c a)) AB (beq c g.tt)) AB (beq c f.tt)) AB (beq c b)
lemma kB (d:W J):∀ c k,Z2 d (f3 c) (c6 c) (f2 c) (j1 c) (a8 c) k=k (f3 (d.reverse++c)) (c6 (d.reverse++c)) (f2 (d.reverse++c)) (j1 (d.reverse++c)) (a8 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (f2 c) (land w.s1 (f3 c))=f2 (w::c):=by
   rw[<- A6];change f2 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||f2 c;exact be _ _
  change Z2 e (f3 (w::c)) (c6 (w::c)) (lor (f2 c) (land w.s1 (f3 c))) (j1 (w::c)) (a8 (w::c)) k=_;rw[g,f];simp only[az,ay,List.singleton_append]
lemma H1 (c:W J) (k:ℕ->ℕ->ℕ->ℕ->b9->aa):Eu c k=k (f3 c) (c6 c) (f2 c) (j1 c) (a8 c):=by unfold Eu;rw[mP];simp only[AE];change Z2 c.reverse (f3 []) (c6 []) (f2 []) (j1 []) (a8 []) k=_;rw[kB];simp only[List.reverse_reverse,AE]
lemma Lx (z:ℕ) (d:W J):∀ c k,C6 z d (f3 c) (c6 c) (f2 c) (j1 c) (a8 c) k=(!(d.map J.tt).contains z&&k (f3 (d.reverse++c)) (c6 (d.reverse++c)) (f2 (d.reverse++c)) (j1 (d.reverse++c)) (a8 (d.reverse++c))):=by
 induction d with
 | nil=>intro _ _;simp[C6]
 | cons w e f =>
  intro c k
  have g:lor (f2 c) (land w.s1 (f3 c))=f2 (w::c):=by
   rw[<- A6];change f2 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||f2 c;exact be _ _
  change AA (motive:=fun _=>aa)
   (C6 z e (f3 (w::c)) (c6 (w::c)) (lor (f2 c) (land w.s1 (f3 c))) (j1 (w::c)) (a8 (w::c)) k)
   AB (beq z w.tt)=_
  rw[g,f];simp only[az,ay,List.singleton_append,br,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp
lemma Eb (z:ℕ) (c:W J):R2 z (a8 c)=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d j =>
  change AA (motive:=fun _=>aa) AB (AA (R2 z (a8 d)) AC (beq z x.tt)) (beq (land z (lor x.tt (j1 d))) z)=_;rw[j,br,AK];cases h:beq (land z (lor x.tt (j1 d))) z
  . dsimp only;cases f:(List.map J.tt (x::d)).contains z
    . simp only[br,AK] at f;exact f.symm
    . exfalso;obtain ⟨w,l,rfl⟩:=au.mp (bl.mp f)
      have m:land w.tt (lor x.tt (j1 d))=w.tt:=ao fun r=>by
       rw[j3,al];cases e:w.tt.testBit r
       . simp
       . have i:=O7 (c:=x::d) l e;simp only[j1,i9] at i ⊢;rw[ai];exact i
      rw[beq_eq.mpr m] at h;cases h
  . have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp
lemma Cs (z:ℕ) (e f c:W J) (k:ℕ->ℕ->ℕ->ℕ->b9->aa):P0 z e f (a8 c) k=(!((e.map J.tt).contains z||(f.map J.tt).contains z)&&k (f3 (e7 e f c)) (c6 (e7 e f c)) (f2 (e7 e f c)) (j1 (e7 e f c)) (a8 (e7 e f c))):=by
 have p:∀ m o d q l,
   m=f3 c->o=c6 c->d=f2 c->q=j1 c->l=a8 c ->
   (C6 z f m o d q l fun i j t r h=>C6 z e i j t r h k) =
   (!((e.map J.tt).contains z||(f.map J.tt).contains z) &&
    k (f3 (e7 e f c)) (c6 (e7 e f c)) (f2 (e7 e f c)) (j1 (e7 e f c)) (a8 (e7 e f c))):=by
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Lx];simp only[Lx,e7];cases (e.map J.tt).contains z<;>cases (f.map J.tt).contains z<;>simp
 unfold P0;cases c with
 | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl
 | cons w g =>
  dsimp only[a8]
  have s:lor (f2 g) (land w.s1 (f3 g))=f2 (w::g):=by
   rw[<- A6];change f2 g|||(w.s1&&&g2 g)=(w.s1&&&g2 g)|||f2 g;exact be _ _
  exact p (lor w.s1 (f3 g)) (lor w.s0 (c6 g)) (lor (f2 g) (land w.s1 (f3 g))) (lor w.tt (j1 g)) (a8 (w::g)) rfl rfl s rfl rfl
lemma Kz (z:ℕ) {g d e c:W J} {a b:J} (h:g=d.reverse++a::(e.reverse++b::c)):(g.map J.tt).contains z=(beq z a.tt||beq z b.tt||(d.map J.tt).contains z||(e.map J.tt).contains z||(c.map J.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>rfl
lemma O8 (z:ℕ) {f d e c:W J} {a b:J} (h:f=d.reverse++a::(e.reverse++b::c)) (k:ℕ->ℕ->ℕ->ℕ->b9->aa):u4 z a b d e (a8 c) k=(G8 z f&&k (f3 (e7 d e c)) (c6 (e7 d e c)) (f2 (e7 d e c)) (j1 (e7 d e c)) (a8 (e7 d e c))):=by unfold u4 G8;rw[Eb,Cs,Z4,Kz z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>simp
lemma O9 (f z:ℕ) {g d e c:W J} {a b:J} (h:g=d.reverse++a::(e.reverse++b::c)) (k:ℕ->ℕ->ℕ->ℕ->b9->aa):u5 f z a b d e (a8 c) k=(H2 f z g&&k (f3 (e7 d e c)) (c6 (e7 d e c)) (f2 (e7 d e c)) (j1 (e7 d e c)) (a8 (e7 d e c))):=by unfold u5 H2;rw[Eb,Cs,Z4,Kz z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>simp
def u9 (b:ℕ) (e:b9) (a:ℕ) (f:ℕ->aa):aa:=b9.rec (motive:=fun _=>ℕ->aa) f (fun d _ _ _ _ _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Dl (c:ℕ) (e:b9):∀ d k,u9 c e d k=m5 c (Ee e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (u9 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (u9 c f (lor d w.a0) k) (u9 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def Q0 (a:ℕ) (c:b9):aa:=b9.rec (motive:=fun _=>aa) (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (u9 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Cu (c:ℕ) (d:W J) (h:f2 d=c):j9 c d=beq (f3 d) c:=by
 rw[G4,h,Nat.xor_self];have g:d.all (k8 0)=AC:=bk.mpr fun w _=>by simp[k8]
 have f:∀ l:W J,n4 0 l=f3 l:=fun l=>by
  induction l with
  | nil=>rfl
  | cons w tl e=>simp only[n4,B0,j3,Nat.zero_and,BZ,↓reduceIte,e];rfl
 rw[g,f d];simp
lemma iU (c:ℕ) (e:W J):Q0 c (a8 e)=j9 c e:=by
 cases e with
 | nil=>unfold Q0 a8;rw[G4];simp[n4]
 | cons w d =>
  unfold Q0;dsimp only[a8]
  have h:lor (f2 d) (land w.s1 (f3 d))=f2 (w::d):=by
   rw[<- A6];change f2 d|||(w.s1&&&g2 d)=(w.s1&&&g2 d)|||f2 d;exact be _ _
  rw[h];cases g:beq (f2 (w::d)) c
  . change u9 (xor c (f2 (w::d))) (a8 (w::d)) 0 (fun f=>beq f c)=_;rw[Dl,De,Y2,G4];simp
  . exact (Cu c (w::d) (beq_eq.mp g)).symm
def J2 (d j e h:ℕ) (g f:W J) (i:b9):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=m5 a g p fun t=>m5 a f t fun u=>u9 a i u fun v=>beq v d;AA (AA AB (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);b9.rec (motive:=fun _=>aa) (y3 g e 0 fun n k=>y3 f n k fun o l=>b o l) (fun s c _ q _ _ _=>y3 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>y3 f n k fun o l=>b o l) i
lemma Mq (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by
 by_cases c:h&&&x=0
 . simp[c]
 . simp only[c,decide_false,j3];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c
lemma Dm (w:J) (c:W J):lor (f2 c) (land w.s1 (f3 c))=f2 (w::c):=by rw[<- A6];change f2 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||f2 c;exact be _ _
lemma Kp (g:ℕ) (f:J) (d e c:W J):J2 g f.s0 f.s1 f.a0 d e (a8 c)=j9 g (f::e7 d e c):=by
 have j:∀ (o:ℕ),o=g2 c->(((f.s1|||o)|||g2 d)|||g2 e)=f3 (f::e7 d e c):=by
  rintro _ rfl;rw[<- A6];simp only[e7,g2,K1,P4];apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (g2 d).testBit r<;>cases (g2 e).testBit r<;>cases (g2 c).testBit r<;>rfl
 have l:∀ (o pd:ℕ),o=g2 c->pd=f2 c ->
   (((pd|||(f.s1&&&o))|||((f.s1|||o)&&&g2 d)|||f2 d) |||
    (((f.s1|||o)|||g2 d)&&&g2 e)|||f2 e)=f2 (f::e7 d e c):=by
  rintro _ _ rfl rfl;simp only[e7,f2,Du,K1,Mg,P4];apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (g2 d).testBit r<;>cases (f2 d).testBit r <;>
  cases (g2 e).testBit r<;>cases (f2 e).testBit r<;>cases (g2 c).testBit r<;>cases (f2 c).testBit r<;>rfl
 have m:∀ z y,z=f3 (f::e7 d e c)->y=f2 (f::e7 d e c) ->
   AA (motive:=fun _=>aa)
    (let i:=xor g y
     let v k:=m5 i d k fun c1=>m5 i e c1 fun c2=>u9 i (a8 c) c2 fun c3=>beq c3 g
     AA (AA AB (v f.s0) (beq (land i f.a0) 0)) (AA (v f.a0) (v f.s1) (beq (land i f.a0) 0)) (beq (land i f.s0) 0))
    (beq z g) (beq y g)=j9 g (f::e7 d e c):=by
  rintro _ _ rfl rfl;cases hq:beq (f2 (f::e7 d e c)) g
  . rw[G4];simp only[e7,v7]
    generalize g^^^f2 (f::(d.reverse++(e.reverse++c)))=h
    simp only[Mq,k8,B0,all_cons,all_append,all_reverse,n4,Dg,Lp,Dl,De,Y2];by_cases s:h&&&f.s0=0<;>by_cases t:h&&&f.a0=0<;>simp[s,t,bd,Bool.and_assoc]
  . exact (Cu g _ (beq_eq.mp hq)).symm
 unfold J2;cases c with
 | nil=>dsimp only[a8];rw[C5,C5];exact m _ _ (by simpa using j 0 rfl) (by simpa using l 0 0 rfl rfl)
 | cons w q =>
  dsimp only[a8];rw[C5,C5];have p:lor w.s1 (f3 q)=g2 (w::q):=by rw[<- A6];rfl
  exact m _ _ (j _ p) (l _ _ p (Dm w q))
def W3 (c o d n:ℕ) (b:J) (g f:W J) (e:b9):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA AB (m5 a g (lor i b.s0) fun k=>m5 a f k fun l=>u9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (m5 a g (lor i b.a0) fun k=>m5 a f k fun l=>u9 a e l fun m=>beq m c) (m5 a g (lor i b.s1) fun k=>m5 a f k fun l=>u9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA AB (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);b9.rec (motive:=fun _=>aa) (y3 g (lor d b.s1) (land d b.s1) fun s p=>y3 f s p fun t q=>h t q) (fun w j _ u _ _ _=>y3 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>y3 f s p fun t q=>h t q) e
lemma Kq (j:ℕ) (f c:J) (g i d:W J):W3 j f.s0 f.s1 f.a0 c g i (a8 d)=j9 j (f::c::e7 g i d):=by
 have l:∀ (p:ℕ),p=g2 d->((((f.s1|||c.s1)|||p)|||g2 g)|||g2 i)=f3 (f::c::e7 g i d):=by
  rintro _ rfl;rw[<- A6];simp only[e7,g2,K1,P4];apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g2 g).testBit r<;>cases (g2 i).testBit r<;>cases (g2 d).testBit r<;>rfl
 have m:∀ (p pd:ℕ),p=g2 d->pd=f2 d ->
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&p))|||(((f.s1|||c.s1)|||p)&&&g2 g)|||f2 g) |||
    ((((f.s1|||c.s1)|||p)|||g2 g)&&&g2 i)|||f2 i)=f2 (f::c::e7 g i d):=by
  rintro _ _ rfl rfl;simp only[e7,f2,g2,Du,K1,Mg,P4];apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g2 g).testBit r<;>cases (f2 g).testBit r <;>
  cases (g2 i).testBit r<;>cases (f2 i).testBit r<;>cases (g2 d).testBit r<;>cases (f2 d).testBit r<;>rfl
 have o:∀ n6 d3,n6=f3 (f::c::e7 g i d)->d3=f2 (f::c::e7 g i d) ->
   AA (motive:=fun _=>aa)
    (let e:=xor j d3
     let go k:=AA
      (AA AB (m5 e g (lor k c.s0) fun v=>m5 e i v fun t=>u9 e (a8 d) t fun s=>beq s j) (beq (land e c.a0) 0))
      (AA (m5 e g (lor k c.a0) fun v=>m5 e i v fun t=>u9 e (a8 d) t fun s=>beq s j)
       (m5 e g (lor k c.s1) fun v=>m5 e i v fun t=>u9 e (a8 d) t fun s=>beq s j) (beq (land e c.a0) 0))
      (beq (land e c.s0) 0)
     AA (AA AB (go f.s0) (beq (land e f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (land e f.a0) 0)) (beq (land e f.s0) 0))
    (beq n6 j) (beq d3 j)=j9 j (f::c::e7 g i d):=by
  rintro _ _ rfl rfl;cases hq:beq (f2 (f::c::e7 g i d)) j
  . rw[G4];simp only[e7,v7]
    generalize j^^^f2 (f::c::(g.reverse++(i.reverse++d)))=h
    simp only[Mq,k8,B0,all_cons,all_append,all_reverse,n4,Dg,Lp,Dl,De,Y2];by_cases z:h&&&f.s0=0<;>by_cases a0:h&&&f.a0=0<;>by_cases a1:h&&&c.s0=0<;>by_cases a2:h&&&c.a0=0 <;>
    simp[z,a0,a1,a2,bd,Bool.and_assoc]
  . exact (Cu j _ (beq_eq.mp hq)).symm
 unfold W3;cases d with
 | nil=>dsimp only[a8];rw[C5,C5];exact o _ _ (by simpa[i9] using l 0 rfl) (by simpa[i9,j3] using m 0 0 rfl rfl)
 | cons w y =>
  dsimp only[a8];rw[C5,C5];have q:lor w.s1 (f3 y)=g2 (w::y):=by rw[<- A6];rfl
  exact o _ _ (l _ q) (m _ _ q (Dm w y))
def W1 (a:ℕ) (c:ℕ->ℕ->aa) (d:aa) (f g:ℕ) (e:b9):aa:=b9.rec (motive:=fun _=>aa) (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def W0 (a:ℕ) (e:ℕ->aa) (f:ℕ->ℕ->aa) (g:aa) (c:ℕ) (h:b9):aa:=b9.rec (motive:=fun _=>aa) (e c) (fun d _ _ _ _ i b=>AA (AA (W1 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Cn (a:ℕ) (d:aa) (e:ℕ->aa) (f:ℕ->ℕ->aa) (g:aa) (h:b9):aa:=b9.rec (motive:=fun _=>aa) d (fun c _ _ _ _ i b=>AA (AA (W0 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma lN (c:ℕ) (g:ℕ->ℕ->aa) (d:aa) (f e:ℕ) (h:W J):W1 c g d f e (a8 h)=match h.filter (fun w=>!k8 c w) with | []=>g f e | _::_=>d:=by
 induction h with
 | nil=>rfl
 | cons w i j=>change AA (motive:=fun _=>aa) (AA d (W1 c g d f e (a8 i)) (beq (land c w.a0) 0)) (W1 c g d f e (a8 i)) (beq (land c w.s0) 0)=_;have l:(!k8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma lM (c:ℕ) (i:ℕ->aa) (g:ℕ->ℕ->aa) (f:aa) (e:ℕ) (j:W J):W0 c i g f e (a8 j)=match j.filter (fun w=>!k8 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by
 induction j with
 | nil=>rfl
 | cons w h l =>
  change AA (motive:=fun _=>aa) (AA (W1 c g f e w.tt (a8 h)) (W0 c i g f e (a8 h)) (beq (land c w.a0) 0)) (W0 c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have m:(!k8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,l,lN,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
  cases h.filter (fun w=>!k8 c w)<;>rfl
lemma Mv (c:ℕ) (i:aa) (g:ℕ->aa) (f:ℕ->ℕ->aa) (e:aa) (l:W J):Cn c i g f e (a8 l)=match l.filter (fun w=>!k8 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by
 induction l with
 | nil=>rfl
 | cons w h o =>
  change AA (motive:=fun _=>aa) (AA (W0 c g f e w.tt (a8 h)) (Cn c i g f e (a8 h)) (beq (land c w.a0) 0)) (Cn c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have p:(!k8 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,o,lM,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
  cases h.filter (fun w=>!k8 c w) with
  | nil=>rfl
  | cons a m=>cases m<;>rfl
def G9 (a:ℕ) (b:b9):aa:=b9.rec (motive:=fun _=>aa) AB (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma J9 (c:ℕ) {d:W J} (h:d.length=1):G9 c (a8 d)=n1 c d:=by
 cases d with
 | nil=>simp at h
 | cons a e=>cases e with | nil=>rfl | cons _ _=>simp at h
def E7 (k:aa) (g a b:ℕ) (l:b9):aa:=b9.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ o _=>b9.rec (motive:=fun _=>aa) (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e _ _ _ _ m _=>b9.rec (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h _ _ _ _ n _=>b9.rec (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _ _ _ _ _=>AB) n) m) o) l
lemma P8 (h:aa) (f d e:ℕ) (g:W J):E7 h f d e (a8 g)=x5 h f d e g:=by
 cases g with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>rfl
  | cons b j =>
   cases j with
   | nil=>rfl
   | cons c i=>cases i<;>rfl
lemma jO (f d e:ℕ) {g:W J} (h:g.length=3):x5 AB f d e g=x5 AC f d e g:=by
 cases g with
 | nil=>simp at h
 | cons a t =>
  cases t with
  | nil=>simp at h
  | cons b j =>
   cases j with
   | nil=>simp at h
   | cons c i=>cases i with | nil=>rfl | cons _ _=>simp at h
def Y3 (m i c x y:ℕ) (f:aa) (g:ℕ->ℕ->ℕ->b9->aa) (h:ℕ->ℕ->ℕ->b9->aa) (b:J) (t:W J) (q r:ℕ) (n:b9):aa:=let a:=xor m b.tt;AA AB (let d:=sub y b.c;AA AB (AA AB (AA AB (AA AB (AA AB (P0 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD (motive:=fun _=>aa) AB (fun a _=>AD (motive:=fun _=>aa) AB (fun v _=>AD (motive:=fun _=>aa) AB (fun u _=>let s:J:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA AB (let j:=sub d b.c;AA AB (AA AB (AD (motive:=fun _=>aa) AB (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) AC (AA AB (AD (motive:=fun _=>aa) AB (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA AC AB (R2 a n))) (AA AC AB (beq a b.tt))) (AA AC AB (beq a m))) (AA AC AB (beq a 0))) (beq (land d c) c)) (D5 x b.tt a)
def K2 (i h g f n p:ℕ) (b:aa) (c d:ℕ->ℕ->ℕ->b9->aa) (q:b9) (a:W J) (o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) AC (Y3 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def w8 (f g e d h i:ℕ) (a:aa) (b c:ℕ->ℕ->ℕ->b9->aa) (j:b9):aa:=K2 f g e d h i a b c j [] 0
abbrev h6:=J->J->ℕ->ℕ->W J->W J->b9->ℕ->aa
abbrev p9:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->b9->ℕ->aa
abbrev F2:=J->J->W J->W J->b9->ℕ->aa
def B7 (i:ℕ) (m n:h6) (q:J) (h g f:ℕ) (j:W J) (l:b9) (o:W J) (p:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) AC (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) AC (AA AB (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def L4 (k h:ℕ) (n:h6) (q:J) (d j i:ℕ) (l:W J) (m:b9) (o:W J) (p:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) AC (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) AB (ble (lor d r) h)) m o p
def Z3 (j:ℕ) (m:h6) (p:J) (i h g:ℕ) (k:W J) (l:b9) (n:W J) (o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) AC (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def L3 (i l:ℕ) (p k:h6) (m:J) (f h g:ℕ) (j:W J) (o:b9) (q:W J) (r:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) AC (AA (AA (AA AB (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) AB (ble (land f e.tt) l)) AB (ble e.tt l))) (AA (Z3 i k m f h g j d (e::c) (lor a e.s1)) (AA (Z3 i k m f h g j d (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q6i (i l:ℕ) (o k:h6) (n:J) (e h g:ℕ) (j:W J) (m:b9) (q:W J) (r:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) AC (AA (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AB (ble (lor e c.tt) l)) (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AC (AA AB (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q6h (i k:ℕ) (l o:h6) (n:J) (e h g:ℕ) (j:W J) (m:b9) (q:W J) (r:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) AC (AA AB (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) AC (AA (AA (AA (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) AB (ble (land e c.tt) k)) AB (ble c.tt k)) (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Fh (f:ℕ) (g h:h6) (k:b9) (c:W J) (j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) AC (B7 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Ag (e f:ℕ) (g h:h6) (l:b9) (i:W J) (k:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) AC (AA (AA (q6h e f g h b b.tt b.lo b.hi d c [] a) (q6i e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (B7 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Ah (f e:ℕ) (i h:h6) (l:b9) (g:W J) (k:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) AC (AA (L3 f e i h a a.tt a.lo a.hi d c [] b) (L4 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble m e)) l g k
def Z8 (a e:ℕ) (c d:h6) (g:b9):aa:=AA (b9.rec (motive:=fun _=>aa) AB (fun f _ _ _ _ b _=>AA (Ag a e c d g [] 0) (AA (Ah a e c d b [f] f.s1) AC (B7 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Fh a c d g [] 0) (beq e 0)
def m7 (e g:h6) (i:J) (f:W J) (m:b9) (k:W J) (l:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) AC (g i h b d f a c (lor i.tt h.tt))) AC (e i h b d f a c (land i.tt h.tt))) m k l
def Jp (j:ℕ) (h f:h6) (i:J) (e:W J) (n:b9) (l:W J) (m:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) AC (AA (AA (f i g d b e c a (lor i.tt g.tt)) AB (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) AC (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Jo (i:ℕ) (e j:h6) (h:J) (g:W J) (n:b9) (l:W J) (m:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) AC (j h f d b g c a (lor h.tt f.tt))) AC (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) AB (ble (land h.tt f.tt) i)) AB (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def q6 (g:ℕ) (c:h6) (i:J) (h:W J) (m:b9) (k:W J) (l:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) AC (AA (c i f b e h a d (lor i.tt f.tt)) AB (ble (lor i.tt f.tt) g))) AB (ble (lor i.tt n) g)) m k l
def E9 (c:h6) (k:J) (f:W J) (l:b9) (i:W J) (j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) AC (c k g b e f a d (lor k.tt g.tt))) l i j
def o6 (j:ℕ) (h d:h6) (i:J) (f:W J) (n:b9) (l:W J) (m:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) AC (AA (AA (h i g c e f b a (land i.tt g.tt)) AB (ble (land i.tt g.tt) j)) AB (ble g.tt j))) (AA (E9 d i f a (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def D7 (b d:h6) (j:b9) (e:W J) (i:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) AC (m7 b d g c f [] a)) j e i
def H8 (f:ℕ) (b c:h6) (k:b9) (h:W J) (j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) AC (AA (AA (Jo f b c g e d [] a) (Jp f b c g e d [] a) (ble g.tt f)) (m7 b c g e d [] a) (beq g.tt f))) k h j
def A0 (f:ℕ) (g e:h6) (k:b9) (h:W J) (j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) AC (AA (o6 f g e c d b [] a) (q6 f e c d b [] a) (ble c.tt f))) AB (ble l f)) k h j
def n9 (d:ℕ) (a b:h6) (f:b9):aa:=AA (b9.rec (motive:=fun _=>aa) AB (fun e _ _ _ _ c _=>AA (H8 d a b f [] 0) (AA (A0 d a b c [e] e.s1) AC (m7 a b e [] c [] 0)) (beq e.tt d)) f) (D7 a b f [] 0) (beq d 0)
def A5 (g j:p9) (k:J) (h:W J) (p:b9) (m:W J) (o n:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) AC (j k i c f b e h a d (lor k.tt i.tt))) AC (g k i c f b e h a d (land k.tt i.tt))) p m o n
def N6 (l:ℕ) (j i:p9) (k:J) (h:W J) (q:b9) (n:W J) (p o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) AC (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) AB (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) AC (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def N5 (k:ℕ) (g l:p9) (j:J) (i:W J) (q:b9) (n:W J) (p o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) AC (l j h f c e b i d a (lor j.tt h.tt))) AC (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) AB (ble (land j.tt h.tt) k)) AB (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def F4 (i:ℕ) (d:p9) (k:J) (j:W J) (p:b9) (m:W J) (o n:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) AC (AA (d k h c g b f j a e (lor k.tt h.tt)) AB (ble (lor k.tt h.tt) i))) AB (ble (lor k.tt q) i)) p m o n
def F0 (d:p9) (n:J) (i:W J) (o:b9) (k:W J) (m l:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) AC (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def F3 (l:ℕ) (j e:p9) (k:J) (i:W J) (q:b9) (n:W J) (p o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) AC (AA (AA (j k h d g c f i b a (land k.tt h.tt)) AB (ble (land k.tt h.tt) l)) AB (ble h.tt l))) (AA (F0 e k i a (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def F5 (c e:p9) (i:b9) (a:W J) (k j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) AC (A5 c e g d f [] b a)) i a k j
def H9 (g:ℕ) (c d:p9) (j:b9) (a:W J) (l k:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) AC (AA (AA (N5 g c d h f e [] b a) (N6 g c d h f e [] b a) (ble h.tt g)) (A5 c d h f e [] b a) (beq h.tt g))) j a l k
def D8 (g:ℕ) (h f:p9) (j:b9) (a:W J) (l k:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) AC (AA (F3 g h f d e c [] b a) (F4 g f d e c [] b a) (ble d.tt g))) AB (ble m g)) j a l k
def v4 (d:ℕ) (a b:p9) (e:b9):aa:=AA (b9.rec (motive:=fun _=>aa) AB (fun f _ _ _ _ c _=>AA (H9 d a b e [] 0 0) (AA (D8 d a b c [f] f.s1 f.s0) AC (A5 a b f [] c [] 0 0)) (beq f.tt d)) e) (F5 a b e [] 0 0) (beq d 0)
def y7 (j t:ℕ) (m n p q:h6) (l:J) (f i h:ℕ) (g:W J) (k:b9) (r:W J) (s:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) AC (AA (AA (AA AB (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA AB (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) AC (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def H6 (k h r:ℕ) (m o:h6) (s:J) (b j i:ℕ) (g:W J) (l:b9) (p:W J) (q:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) AC (AA (AA (AA AB (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) AB (ble (lor b f.tt) h))) AB (ble (lor b t) h)) l p q
def kS (j q:ℕ) (l n:h6) (r:J) (f i h:ℕ) (g:W J) (k:b9) (o:W J) (p:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) AC (AA (AA AB (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def D3 (j k o:ℕ) (q m s n:h6) (l:J) (d i h:ℕ) (g:W J) (p:b9) (t:W J) (u:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) AC (AA (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA (AA (AA AB (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) AC (AA (AA (s l e b a g f c (land d e.tt)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (beq e.tt o))) (AA (kS j o m n l d i h g c (e::f) (lor b e.s1)) AC (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Aa (f e j k:ℕ) (i g m h:h6) (p:b9) (l:W J) (o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) AC (AA (AA (AA (L3 f e i g a a.tt a.lo a.hi d b [] c) (L4 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (D3 f e j i g m h a a.tt a.lo a.hi d b [] c) (H6 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (D3 f e k i g m h a a.tt a.lo a.hi d b [] c) (H6 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) AB (ble q e)) p l o
def Ey (e k l:ℕ) (f g i j:h6) (o:b9) (h:W J) (n:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) AC (AA (AA (B7 e f g b b.tt b.lo b.hi d c [] a) (y7 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (y7 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Ei (e q m n:ℕ) (k l o p:h6) (r:b9):aa:=AA (b9.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ j _=>AA (n9 q (fun d h b a g f c i=>AA (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Aa e q m n k l o p j [d] d.s1) AC (AA (AA (B7 e k l d d.tt d.lo d.hi [] j [] 0) (y7 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (y7 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Ey e m n k l o p r [] 0) (beq q 0)
def Z9 (g e h:ℕ) (l j k f:h6) (o:b9) (i:W J) (n:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) AC (AA (AA (D3 g e h l j k f a a.tt a.lo a.hi d b [] c) (H6 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (o6 e k f a d b [] c) (q6 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) AB (ble p e)) o i n
def Ew (i h:ℕ) (j k f g:h6) (n:b9) (e:W J) (m:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) AC (AA (y7 i h j k f g d d.tt d.lo d.hi b c [] a) (m7 f g d b c [] a) (beq d.tt h))) n e m
def Eh (h p g:ℕ) (n o l m:h6) (q:b9):aa:=AA (b9.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ j _=>AA (n9 p (fun d k c a f e b i=>AA (AA (AA AB (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA AB (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Z9 h p g n o l m j [d] d.s1) AC (AA (y7 h g n o l m d d.tt d.lo d.hi [] j [] 0) (m7 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Ew h g n o l m q [] 0) (beq p 0)
def R4 (g:ℕ) (l m:F2) (q:J) (j f i:ℕ) (h:W J) (k:b9) (o:W J) (p:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) AC (AA AB (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) AC (AA AB (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Fc (j h:ℕ) (m:F2) (q:J) (e i p:ℕ) (k:W J) (l:b9) (n:W J) (o:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) AC (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) AB (ble (lor e r) h)) l n o
def Eg (h:ℕ) (k:F2) (p:J) (o g n:ℕ) (i:W J) (j:b9) (l:W J) (m:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) AC (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Fb (g l:ℕ) (o k:F2) (n:J) (i e j:ℕ) (h:W J) (m:b9) (q:W J) (r:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) AC (AA (AA (AA AB (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) AB (ble (land i a.tt) l)) AB (ble a.tt l))) (AA (Eg g k n i e j h b (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Ab (f e:ℕ) (h g:F2) (j:b9) (b:W J) (k:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) AC (AA (Fb f e h g a a.tt a.lo a.hi d c [] b) (Fc f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble l e)) j b k
def Fd (e:ℕ) (f g:F2) (i:b9) (a:W J) (j:ℕ):aa:=b9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) AC (R4 e f g d d.tt d.lo d.hi b c [] a)) i a j
def Q1 (o d b s:ℕ) (a:ℕ->ℕ->ℕ->b9->aa):F2:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA AB (u4 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;o9 b m e g h f (xor f h) k l fun i=>AD (motive:=fun _=>aa) AB (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def Q2 (j p d b t:ℕ) (a:ℕ->ℕ->ℕ->b9->aa):F2:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA AB (u5 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;p4 b n e g h f (xor f h) l m fun i=>AD (motive:=fun _=>aa) AB (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Df (r b g c o s:ℕ) (a:ℕ->ℕ->ℕ->b9->aa) (p:b9):aa:=let m:=Q1 b g c s a;let n:=Q2 r b g c s a;AA (b9.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ k _=>AA (v4 o (fun d l _ _ i f j h e q=>AA AB (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA AB (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Ab b o m n k [d] d.s0) AC (R4 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Fd b m n p [] 0) (beq o 0)
def El (c a t:ℕ) (g:ℕ->ℕ->ℕ->ℕ->b9->aa):h6:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA AB (u4 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;o9 a p e i j f (xor f j) l m fun d=>AD (motive:=fun _=>aa) AB (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def Es (k c a u:ℕ) (g:ℕ->ℕ->ℕ->ℕ->b9->aa):h6:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA AB (u5 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;p4 a q e i j f (xor f j) m n fun d=>AD (motive:=fun _=>aa) AB (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Dw (n f b:ℕ) (i:ℕ->ℕ->ℕ->b9->aa) (a0 b0 a:J) (j:ℕ) (p o:W J) (h:b9) (v x q z e:ℕ):aa:=let c:=sub x a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (u4 v a0 b0 p o h fun r u l c0 y=>o9 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD (motive:=fun _=>aa) AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (W3 n d e g a p o h)) (y6 n j d g a.s0 a.a0)) (beq (land c f) f)
def Dy (s n f b:ℕ) (i:ℕ->ℕ->ℕ->b9->aa) (b0 c0 a:J) (j:ℕ) (p o:W J) (h:b9) (w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (u5 s w b0 c0 p o h fun r v l d0 z=>p4 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD (motive:=fun _=>aa) AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (W3 n d e g a p o h)) (y6 n j d g a.s0 a.a0)) (beq (land c f) f)
def Me (f d c:ℕ) (b:ℕ->ℕ->ℕ->b9->aa) (k l:J) (z y:W J) (u:b9) (x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA AB (let g:=land p h;AA AB (u4 x k l z y u fun r w o d0 b0=>o9 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD (motive:=fun _=>aa) AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Mh (u f d c:ℕ) (b:ℕ->ℕ->ℕ->b9->aa) (k l:J) (a0 z:W J) (v:b9) (y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA AB (let g:=land p h;AA AB (u5 u y k l a0 z v fun r x o e0 c0=>p4 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD (motive:=fun _=>aa) AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def X4 (f b a b0:ℕ) (o:aa) (l:ℕ->ℕ->ℕ->b9->aa) (k:ℕ->ℕ->ℕ->b9->aa) (t:ℕ->ℕ->ℕ->ℕ->b9->aa):h6:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA AB (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA AB (Me f b a l p q n m h s c g j d) o) AC (AA AB (Dw f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) AC (AA AB (Dw f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) AC (AA AB (u4 s p q n m h fun y x u c0 a0=>let v:=land g d;o9 a s g j v d (xor d v) p q fun r=>AD (motive:=fun _=>aa) AB (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def X6 (h f b a c0:ℕ) (p:aa) (m:ℕ->ℕ->ℕ->b9->aa) (l:ℕ->ℕ->ℕ->b9->aa) (u:ℕ->ℕ->ℕ->ℕ->b9->aa):h6:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA AB (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA AB (Mh h f b a m q r o n i t c g k d) p) AC (AA AB (Dy h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) AC (AA AB (Dy h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) AC (AA AB (u5 h t q r o n i fun z y v d0 b0=>let w:=land g d;p4 a t g k w d (xor d w) q r fun s=>AD (motive:=fun _=>aa) AB (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Eo (h e c b u g t k i:ℕ) (a:ℕ->ℕ->ℕ->b9->aa) (m:ℕ->ℕ->ℕ->ℕ->b9->aa) (f:ℕ->ℕ->ℕ->b9->aa) (d:ℕ->ℕ->ℕ->ℕ->b9->aa) (j:b9):aa:=let n:=El c b i d;let o:=Es h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=X4 e c b i AB a f d;let q:=X6 h e c b i AB a f d;AD (motive:=fun _=>aa) AB (fun s _=>Cn s (AA (w8 h e c g k i AC l a j) AC (n9 k p q j)) (fun r=>AA (w8 h e c g k i AC l a j) AC (Eh e k r n o p q j)) (fun r v=>Ei e k r v n o p q j) (Z8 e k n o j) j) (add (xor e t) 1)) (AA (w8 h e c g k i AC l a j) AC (n9 k (X4 e c b i AC a f d) (X6 h e c b i AC a f d) j)) (beq g e)
def Ek (g f b x:ℕ) (k:ℕ->ℕ->ℕ->b9->aa):h6:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA AB (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA AB (AA AB (u4 t q r n m j fun y s u z w=>o9 b t i o d e h q r fun l=>AD (motive:=fun _=>aa) AB (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (J2 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Er (p g f b y:ℕ) (k:ℕ->ℕ->ℕ->b9->aa):h6:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA AB (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA AB (AA AB (u5 p u r s n m j fun z t v a0 x=>p4 b u i o d e h r s fun l=>AD (motive:=fun _=>aa) AB (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (J2 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Ds (j0 h a t s0 n0:ℕ) (k:ℕ->ℕ->ℕ->b9->aa) (f0:ℕ->ℕ->ℕ->b9->aa) (t0:b9):aa:=let b0 (k0:aa) (m n:J) (x r w q:ℕ) (p o:W J) (e:b9) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:J->ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=AA (u4 v m n p o e fun g l b g0 f=>o9 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (u5 j0 v m n p o e fun g l b g0 f=>p4 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA AB (let z:=sub c n.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD (motive:=fun _=>aa) AB (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) AC (AA AB (let y:=sub c m.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD (motive:=fun _=>aa) AB (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) AC (let s:=lor x r;AA AB (let u:=xor j i;AA AB (AA AB (d0 u fun d g l b g0 f=>AD (motive:=fun _=>aa) AB (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (J2 h i j u p o e)) (AA (beq (lor s u) h) AC (beq (lor s i) h))) (beq (lor s j) h));v4 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA AB (b0 AB m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA AB (b0 AC m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def En (g e c b f i h:ℕ) (a:ℕ->ℕ->ℕ->b9->aa) (d:ℕ->ℕ->ℕ->b9->aa) (j:b9):aa:=AA (w8 g e c f i h AB a a j) AC (AA (Z8 e i (Ek e c b h d) (Er g e c b h d) j) (Ds g e c b i h a d j) (beq f e))
def Z7 (s0 y e m l0:ℕ) (s t0:aa) (k0:ℕ->ℕ->ℕ->b9->aa) (l:ℕ->ℕ->ℕ->ℕ->b9->aa) (h:ℕ->ℕ->ℕ->ℕ->b9->aa) (u0:aa) (t u:J) (x0 v0:ℕ) (q0 p0:W J) (j0:b9) (m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:J->ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (u4 m0 t u q0 p0 j0 fun c g b c0 d=>o9 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (u5 s0 m0 t u q0 p0 j0 fun c g b c0 d=>p4 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=b9.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD (motive:=fun _=>aa) AB (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA AB (k0 a.tt i (lor a.s0 q) f) (Q0 y f)) s) (add i 1)) (beq (land i e) e)) AC (AA AB (let w:=sub p u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=b9.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD (motive:=fun _=>aa) AB (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) AC (AA AB (let v:=sub p t.c;AA AB (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=b9.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD (motive:=fun _=>aa) AB (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) AC (AA AB (z fun a c g b c0 d=>AD (motive:=fun _=>aa) AB (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def Q8 (j s a b d p x n i:ℕ) (c:ℕ->ℕ->ℕ->ℕ->b9->aa) (f:ℕ->ℕ->ℕ->b9->aa) (g:ℕ->ℕ->ℕ->ℕ->b9->aa) (h:ℕ->ℕ->ℕ->ℕ->b9->aa) (o:b9):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (w8 j s a x n i AC (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) AC (n9 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA AB (Z7 j s a b p m w f g h AB q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA AB (Z7 j s a b p m w f g h AC q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def X3 (u0 n a r m c0 a1 x0:ℕ) (h:ℕ->ℕ->ℕ->b9->aa) (d:ℕ->ℕ->ℕ->ℕ->b9->aa) (b1:b9):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:J) (z q:ℕ) (t s:W J) (l:b9) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:J->ℕ->ℕ->ℕ->ℕ->b9->aa):aa:=let r0:=xor h0 g0;AA (u4 x i j t s l fun f k c k0 g=>o9 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (u5 u0 x i j t s l fun f k c k0 g=>p4 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA AB (let p:=sub (sub e i.c) j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=b9.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD (motive:=fun _=>aa) AB (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) AC (AA AB (let b0:=sub e j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=b9.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD (motive:=fun _=>aa) AB (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) AC (AA AB (let a0:=sub e i.c;AA AB (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=b9.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD (motive:=fun _=>aa) AB (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) AC (AA AB (e0 fun b f k c k0 g=>AD (motive:=fun _=>aa) AB (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));v4 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA AB (i0 AB i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA AB (i0 AC i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure Xx where
 fTight:ℕ->ℕ->ℕ->b9->aa
 fMono :ℕ->ℕ->ℕ->ℕ->b9->aa
 fD0   :ℕ->ℕ->ℕ->b9->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->b9->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->b9->aa
def h5 (e b g i f:ℕ):ℕ->Xx:=let c:=shiftRight f 5;AD (motive:=fun _=>Xx) ⟨fun _ _ _ d=>E7 AB e b g d,fun _ _ _ _ d=>E7 AB e b g d,fun _ _ _ d=>E7 AC e b g d,fun _ _ _ _ d=>E7 AC e b g d,fun _ _ _ _ d=>E7 AC e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA AB (Df e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA AB (X3 e i f c j m k l h.fTight h.fMono d) (beq a i)) AC (AA AB (G9 b d) (beq m 1)),fun k l a d=>En e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Eo e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (Q8 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) AC (AA AB (G9 b d) (beq m 1))⟩)
def f8 (m j l o n:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) (n1 j ws) (fun g _=>AD (motive:=fun _=>aa) (z9 nb j l ws) (fun h _=>AD (motive:=fun _=>aa) (x5 nb m j l ws) (fun i _=>let d:=h5 m j l o n (succ i);let c:=Aj ws;let b:=succ (succ (succ i));AA (AA AB (Eu ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) AC (n1 j ws)) h) g) k
def B1 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W i2:=if chkT then (if beq (e6 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j9 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def o5 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W i2 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !m6 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then H2 v tt ws else G8 tt ws) then [] else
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
 let other:=lor pmCut (e6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then B1 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||y6 g other j n a.s0 a.a0)
  then B1 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||y6 g other j n b.s0 b.a0)
  then B1 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B1 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def E5 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i2
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f9 d b
  let r:=e7 j k g
  o5 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  o5 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  E5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def o2 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i2
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f9 d a
  E5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  o2 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def H3 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i2 :=
 let tt:=xor h a.tt
 if !D5 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (e6 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def t7 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i2
 | [],_,_=>[]
 | a::post,h,d =>
  H3 g i f e sz ls pz ws a d (h.reverse++post) post ++
  t7 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def v5 (f g e nk:ℕ) (p:aa×i2):W (aa×i2) :=
 let sz:=Aj p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (e6 AB p.2.ws) g then
   (o2 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (o2 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (t7 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma Mk {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma jU (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:i2->aa):(B1 d e g i h c).any f=if e then (beq (e6 AB c) d&&f ⟨i,h,c⟩) else if g then (j9 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold B1;cases e<;>cases g<;>cases beq (e6 AB c) d<;>cases j9 d c<;>simp
lemma Cw (f a b:J) (d e c:W J):e6 AB (f::a::b::e7 d e c)=lor (c6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[e7,l9,v3,A9,P3,f9,i9];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (e6 AB d).testBit r<;>cases (e6 AB e).testBit r<;>cases (e6 AB c).testBit r<;>rfl
lemma W7 (f a:J) (d e c:W J):e6 AB (f::a::e7 d e c)=lor (lor (lor (lor (c6 d) (c6 e)) (c6 c)) f.s0) a.s0:=by
 simp only[e7,l9,v3,A9,P3,f9,i9];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (e6 AB d).testBit r<;>cases (e6 AB e).testBit r<;>cases (e6 AB c).testBit r<;>rfl
lemma E0 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[ca,cj] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[az,h.1] using this,by simpa using h.2⟩
lemma w3 {c a b z:ℕ} (h:m6 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (Z0 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma K6 {c a b z:ℕ} (h:c < z):m6 c a b z=AC:=(Z0 ..).mpr (inr (inr (inr h)))
lemma Ms {c a b z:ℕ} (h:b=c):m6 c a b z=AC:=(Z0 ..).mpr (inr (inr (inl h)))
lemma gD (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:i2->aa):∀ j g,(E5 q v i d e sz ls pz ws a (f9 d a) l j g (lor (e6 d l) (e6 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(o5 q v i d e sz ls pz ws a b (f9 d a) (f9 d b) (lor (e6 d l) (e6 d (o++g))) (e7 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (e6 d p) (e6 d m)) (f9 d b)=lor (e6 d p) (e6 d (b::m)):=fun p m b=>by
  change (e6 d p|||e6 d m)|||f9 d b=e6 d p|||(f9 d b|||e6 d m);rw[bd,be (e6 d m) (f9 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[E5,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[E5,any_append,ad,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[List.reverse_append,ay] using s,t,by simpa[ay] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases E0 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[ay] using y⟩
lemma J0 (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:i2->aa):∀ l f,(o2 p r j d i sz ls pz ws l f (e6 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(o5 p r j d i sz ls pz ws a b (f9 d a) (f9 d b) (lor (e6 d (m++f)) (e6 d g)) (e7 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (e6 d v) (f9 d x)=e6 d (x::v):=fun x v=>be _ _;have h0:∀ f:W J,e6 d f=lor (e6 d f) (e6 d []):=fun f=>by change e6 d f=e6 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[o2,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[o2,any_append,ad,q,ih (a::f)];rw[h0 f,gD];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ay] using congrArg (a::·) e,o,by simpa[ay] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases E0 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cj] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[ay] using t⟩
lemma Ae (x:J) (c:W J):lor (f3 c) x.s1=f3 (x::c):=be _ _
lemma L2 (x:J) (c:W J):lor (c6 c) x.s0=c6 (x::c):=be _ _
lemma B4 (p m:W J) (x:J):lor (lor (f3 p) (f3 m)) x.s1=lor (f3 p) (f3 (x::m)):=by change (f3 p|||f3 m)|||x.s1=f3 p|||(x.s1|||f3 m);rw[bd,be (f3 m) x.s1]
lemma B3 (p m:W J) (x:J):lor (lor (c6 p) (c6 m)) x.s0=lor (c6 p) (c6 (x::m)):=by change (c6 p|||c6 m)|||x.s0=c6 p|||(x.s0|||c6 m);rw[bd,be (c6 m) x.s0]
lemma Ad (p:W J):f3 p=lor (f3 p) (f3 []):=by change f3 p=f3 p|||0;simp
lemma Ac (p:W J):c6 p=lor (c6 p) (c6 []):=by change c6 p=c6 p|||0;simp
lemma nP (a:J):a.s1=f3 [a]:=by change a.s1=a.s1|||0;simp
lemma nO (a:J):a.s0=c6 [a]:=by change a.s0=a.s0|||0;simp
lemma H4 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (co d)] at h;cases h
lemma D0 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma n2 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma Q6 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev g1 (guard:ℕ) (isOr:aa) (a b:J):J :=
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
lemma B9 (e c d i f m l j:ℕ) (g:W J) (h:g.length=m+3):(h5 e c d i f m).fTight l j (c6 g) (a8 g)=f8 e c d i f (m+2) AB l j g/\(h5 e c d i f m).fTight l j (c6 g) (a8 g)=f8 e c d i f (m+2) AC l j g:=by
 cases m with
 | zero =>
  change E7 AB e c d (a8 g)=x5 AB e c d g /\
      E7 AB e c d (a8 g)=x5 AC e c d g
  rw[P8];exact ⟨rfl,jO e c d h⟩
 | succ m =>
  have r:n1 c g=AB:=by
   rw[H0];cases g with
   | nil=>simp at h
   | cons _ q=>cases q with | nil=>simp at h | cons _ _=>simp
  have o:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=AC:=beq_eq.mpr (by omega);constructor<;>(unfold f8;dsimp only;rw[H1,B2,r,o,p])
lemma C0 (g c e i f m r q:ℕ) (d:W J) (h:d.length<=m+2):(h5 g c e i f m).fMono r q d.length (c6 d) (a8 d)=f8 g c e i f (m+2) AB r q d:=by
 cases m with
 | zero=>exact P8 AB g c e d
 | succ m =>
  have p:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n2 (by omega);unfold f8;dsimp only;rw[H1,B2,p,o];dsimp only;by_cases l:d.length=1
  . have j:beq d.length 1=AC:=beq_eq.mpr l
    change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G9 c (a8 d)) (beq d.length 1)) =
        AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G9 c (a8 d)) (beq d.length 1))) AC (n1 c d)
    rw[j];dsimp only;rw[J9 c l];cases n1 c d<;>rfl
  . have j:beq d.length 1=AB:=n2 l
    have t:n1 c d=AB:=by
     rw[H0];cases d with
     | nil=>rfl
     | cons _ s=>cases s with | nil=>exact absurd rfl l | cons _ _=>simp
    rw[t]
lemma P7 (f c d i e m q p:ℕ) (g:W J) (h:g.length=m+2):(h5 f c d i e m).fD0 q p (c6 g) (a8 g)=f8 f c d i e (m+2) AC q p g:=by
 cases m with
 | zero=>exact P8 AC f c d g
 | succ m =>
  have s:n1 c g=AB:=by
   rw[H0];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp
  have l:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=AB:=n2 (by omega);have o:beq g.length (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f8;dsimp only;rw[H1,B2,s,l,j,o]
lemma X9 (g c d i f m r q:ℕ) (e:W J) (h:e.length=m+1):(h5 g c d i f m).fD1 r q (c6 e) (f2 e) (a8 e)=f8 g c d i f (m+2) AC r q e:=by
 cases m with
 | zero=>exact P8 AC g c d e
 | succ m =>
  have t:n1 c e=AB:=by
   rw[H0];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp
  have o:ble e.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=AB:=n2 (by omega);have j:beq e.length (succ (succ (succ m)))=AB:=n2 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f8;dsimp only;rw[H1,B2,t,o,l,j,p]
lemma Dr (g c e i f m t s:ℕ) (d:W J) (h:d.length<=m):(h5 g c e i f m).fD2 t s d.length (c6 d) (a8 d)=f8 g c e i f (m+2) AC t s d:=by
 cases m with
 | zero=>exact P8 AC g c e d
 | succ m =>
  have r:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n2 (by omega);have l:beq d.length (succ (succ (succ m)))=AB:=n2 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=AB:=n2 (by omega);unfold f8;dsimp only;rw[H1,B2,r,o,l,j];dsimp only;by_cases q:d.length=1
  . have p:beq d.length 1=AC:=beq_eq.mpr q
    change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G9 c (a8 d)) (beq d.length 1)) =
        AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G9 c (a8 d)) (beq d.length 1))) AC (n1 c d)
    rw[p];dsimp only;rw[J9 c q];cases n1 c d<;>rfl
  . have p:beq d.length 1=AB:=n2 q
    have y:n1 c d=AB:=by
     rw[H0];cases d with
     | nil=>rfl
     | cons _ v=>cases v with | nil=>exact absurd rfl q | cons _ _=>simp
    rw[y]
lemma z4 (o:ℕ) (k2:W J) (y v:p9):let S1 p m:=lor (f3 p) (f3 m)
  let S0 p m:=lor (c6 p) (c6 m)
  let Hit a b e c d :=
   (m6 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (f3 d) (S0 e c) (c6 d) e c (a8 d) (land a.tt b.tt)=AC) \/
   (m6 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (f3 d) (S0 e c) (c6 d) e c (a8 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (v4 o y v (a8 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->v4 o y v (a8 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases E0 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[ay] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[az,ay] using c1,by simpa[ay] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases E0 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[ay] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[az,ay] using c1,by simpa[ay] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o)->(A5 y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[A5,a8,d2]
  | cons b d ih =>
   intro c o0;unfold A5 at ih ⊢;dsimp only[a8];rw[h8,h8,ad,ad,s];dsimp only[S1,S0];rw[B4,B3,ih (b::c) o0];have hp:∀ t,m6 o a.tt b.tt t=AC:=fun t=>(Z0 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(N6 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N6,a8,d2]
  | cons b d ih =>
   intro c g l e1;unfold N6 at ih ⊢;dsimp only[a8];rw[h8,ad,s];dsimp only[S1,S0];rw[B4,B3,ih (b::c) g l e1];apply or_congr_left;simp only[n5,lR,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ad,Ms (beq_eq.mp e4),true_and]
   . simp only[e4,ac,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ac,↓reduceIte,K6 (H4 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (w3 i g l e2) (Nat.not_lt.mpr (le_trans (J4 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (w3 i g l e2) (Nat.not_lt.mpr (le_trans (J4 a.tt b.tt) e1))
       . exact absurd (w3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(N5 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N5,a8,d2]
  | cons b d ih =>
   intro c g l e3;unfold N5 at ih ⊢;dsimp only[a8];rw[h8,h8,ad,ad,s];dsimp only[S1,S0];rw[B4,B3,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:m6 o a.tt b.tt (lor a.tt b.tt)=AC:=K6 (lt_of_lt_of_le e3 (X2 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[n5];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Ms (beq_eq.mp e4),true_and]
   . simp only[e4,ac,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ac,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ac,↓reduceIte,K6 (H4 l1),true_and]
       . simp only[↓reduceIte,ac,false_iff];rintro ⟨i,_⟩;exact absurd (w3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ac,false_iff];rintro ⟨i,_⟩;exact absurd (w3 i g l e2) (Nat.not_lt.mpr (le_trans (Cz a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (F4 o v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->F4 o v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold F4;simp only[a8];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (j1 d))) o
     . simp only[c3,h8,ad,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[n5] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ac,↓reduceIte] at h1;exact inr ⟨K6 (H4 q),h1⟩
         . simp only[q,↓reduceIte,ac] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[B4,B3] at h2;exact inr (ih1 h2)
     . simp only[c3,n5,ac] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (w3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (J4 a.tt c2.tt) e1))
      . exact w3 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (j1 d))) o=AB:=D0 (lt_of_lt_of_le m0 (iL (ws:=b::d) b2));simp only[c3,h8,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[n5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (w3 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (J4 a.tt b.tt) e1))
       . simp only[D0 (w3 i g l (b1 b (by simp))),ac,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[B4,B3];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (F0 v a e (a8 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (f3 d) (S0 e (m1++c)) (c6 d) e (m1++c) (a8 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[F0,a8,ac,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold F0 at ih ⊢;dsimp only[a8];rw[h8,ad];dsimp only[S1,S0];rw[B4,B3,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[az,ay] using c1,by simpa[S1,S0,ay] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases E0 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ay] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (F3 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->F3 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,m6 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>K6 (lt_of_lt_of_le e3 (X2 a.tt x.tt));unfold F3;simp only[a8];constructor
   . intro h;cases c3:ble (lor b.tt (j1 d)) o
     . simp only[c3,h8,ad,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[n5] at h1;cases p2:ble b.tt o
         . simp only[p2,ac,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ac,↓reduceIte] at h1;exact inl ⟨K6 (H4 l1),h1⟩
           . simp only[l1,↓reduceIte,ac] at h1
         . simp only[p2,↓reduceIte,ac] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[B4,B3] at h3;exact inr (ih1 h3)
     . simp only[c3,h8,ad,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[B4,B3] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (j1 d)) o
     . simp only[h8,ad];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[n5];have s1:=w3 i g l (b1 b (by simp));simp only[D0 (lt_of_lt_of_le s1 (Cz a.tt b.tt)),D0 s1,ac,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[B4,B3];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Lv (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (f3 j) (S0 e (m1++c)) (c6 j) e (m1++c) (a8 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (w3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cz a.tt c2.tt) hble_b'))
        . exact h2
       simp only[h8,ad];rcases E0 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[B4,B3];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ay] using o1⟩
 have w0:∀ f r,o=0->(F5 y v (a8 f) r (f3 r) (c6 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[F5,a8,d1]
  | cons a a1 ih=>intro r o0;unfold F5 at ih ⊢;dsimp only[a8];rw[h8,ad,b0,Ae,L2,ih (a::r) o0,Ad r,Ac r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(H9 o y v (a8 f) r (f3 r) (c6 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[H9,a8,d1]
  | cons a a1 ih =>
   intro r g;unfold H9 at ih ⊢;dsimp only[a8];rw[h8,ad,b0,Ae,L2,ih (a::r) g,Ad r,Ac r,n5];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ac,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (H4 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (D8 o y v (a8 f) r (f3 r) (c6 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->D8 o y v (a8 f) r (f3 r) (c6 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D8;simp only[a8];constructor
   . intro h;cases c3:ble (lor a2.tt (j1 a0)) o
     . simp only[c3,h8,ad,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Ad r,Ac r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (H4 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[Ae,L2] at h2;exact inr (ih1 h2)
     . simp only[c3,n5,ac] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (j1 a0)) o=AB:=by
      apply D0;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (w3 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (J4 r1.tt c2.tt) (Lv (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (w3 i g (b1 r1 k0) (b1 c2 k3)) (iM (ws:=a2::a0) k0 k3)
     simp only[c3,h8,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with h7 | s0
     . left;rw[Ad r,Ac r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (H4 q)).2 (fun z hz=>b1 z (by simp[hz])) h7
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) h7
     . right;rw[Ae,L2];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AE]
 unfold v4;rw[n5];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ac,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[a8];rw[n5];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[h8,ad,<- r0,b0,nP,nO];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(aF.mp u2).1 (au.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ac,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma u6 (j:ℕ) (p o:h6) (z:W J):n9 j p o (a8 z)=v4 j (fun a b e v _ _ c l i t=>p a b e v c l i t) (fun a b e v _ _ c l i t=>o a b e v c l i t) (a8 z):=by
 let s:p9:=fun a b e v _ _ c l i t=>p a b e v c l i t;let r:p9:=fun a b e v _ _ c l i t=>o a b e v c l i t
 have hF:∀ a c d m e f,m7 p o a c (a8 d) m e=A5 s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[m7,A5,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have hL:∀ a c d m e f,Jp j p o a c (a8 d) m e=N6 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[Jp,N6,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have hG:∀ a c d m e f,Jo j p o a c (a8 d) m e=N5 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[Jo,N5,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have a3:∀ a c d m e f,q6 j o a c (a8 d) m e=F4 j r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[q6,F4,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have y:∀ a c d m e f,E9 o a c (a8 d) m e=F0 r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[E9,F0,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have a4:∀ a c d m e f,o6 j p o a c (a8 d) m e=F3 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[o6,F3,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0),y]
 have a2:∀ d c e f,D7 p o (a8 d) c e=F5 s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[D7,F5,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),hF]
 have a1:∀ d c e f,H8 j p o (a8 d) c e=H9 j s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[H8,H9,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),hG,hL,hF]
 have a0:∀ d c e f,A0 j p o (a8 d) c e=D8 j s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[A0,D8,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),a4,a3]
 unfold n9 v4;cases beq j 0
 . cases z with
   | nil=>rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (H8 j p o (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (A0 j p o (a8 q) [a] a.s1) AC (m7 p o a [] (a8 q) [] 0)) (beq a.tt j) =
        AA (motive:=fun _=>aa) (H9 j s r (a8 (a::q)) [] 0 0) (AA (motive:=fun _=>aa) (D8 j s r (a8 q) [a] a.s1 a.s0) AC (A5 s r a [] (a8 q) [] 0 0)) (beq a.tt j)
    rw[a1 (a::q) [] 0 0,a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact a2 z [] 0 0
lemma D9 (e c d:aa):AA (motive:=fun _=>aa) e (AA (motive:=fun _=>aa) e AC d) c=AA (motive:=fun _=>aa) e AC (AA (motive:=fun _=>aa) AB d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Ll (d b c:aa):AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) d AC c) d b=AA (motive:=fun _=>aa) d AC (AA (motive:=fun _=>aa) c AB b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev i4 (m60:ℕ) (isOr:aa) (h:h6):h6 :=
 fun a b p1 s1 pre mid post tt=>AA AB (h a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) isOr) (AA (land a.hi b.hi) (lor a.hi b.hi) isOr))) m60)
abbrev y5 (m60 v1:ℕ) (isOr:aa) (h k:h6):h6 :=
 fun a b p1 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v1)) (k a b p1 s1 pre mid post tt) (beq a.tt v1)
abbrev v6 (m60 v1 v2:ℕ) (isOr:aa) (h k:h6):h6 :=
 fun a b p1 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v1)) (beq a.tt v2)) (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v2)) (beq a.tt v1)
lemma R0 (v:ℕ) (a:J) (r j o i:h6) (f d m:W J) (h:ℕ) (h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t) (z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(m7 r j a f (a8 d) m h=m7 o i a f (a8 d) m h)/\(q6 v j a f (a8 d) m h=q6 v i a f (a8 d) m h)/\(o6 v r j a f (a8 d) m h=o6 v o i a f (a8 d) m h):=by
 have cF:∀ d m h,m7 r j a f (a8 d) m h=m7 o i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[m7,a8] at l ⊢;rw[l,h1,z]
 have a0:∀ d m h,q6 v j a f (a8 d) m h=q6 v i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[q6,a8] at l ⊢;rw[l,z]
 have y:∀ d m h,E9 j a f (a8 d) m h=E9 i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[E9,a8] at l ⊢;rw[l,z]
 have a1:∀ d m h,o6 v r j a f (a8 d) m h=o6 v o i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[o6,a8] at l ⊢;rw[l,y,h1,z]
 exact ⟨cF d m h,a0 d m h,a1 d m h⟩
lemma K0 (c j:ℕ) (l h:h6) (a:J) (e d m:W J) (f:ℕ):(B7 c l h a a.tt a.lo a.hi e (a8 d) m f=m7 (i4 c AB l) (i4 c AC h) a e (a8 d) m f)/\(L4 c j h a a.tt a.lo a.hi e (a8 d) m f=q6 j (i4 c AC h) a e (a8 d) m f)/\(L3 c j l h a a.tt a.lo a.hi e (a8 d) m f=o6 j (i4 c AB l) (i4 c AC h) a e (a8 d) m f):=by
 have r:∀ d m f,B7 c l h a a.tt a.lo a.hi e (a8 d) m f=m7 (i4 c AB l) (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[B7,m7,a8,i4] at i ⊢;rw[i,D9]
 have p:∀ d m f,L4 c j h a a.tt a.lo a.hi e (a8 d) m f=q6 j (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[L4,q6,a8,i4] at i ⊢;rw[i,D9,Ll]
 have o:∀ d m f,Z3 c h a a.tt a.lo a.hi e (a8 d) m f=E9 (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[Z3,E9,a8,i4] at i ⊢;rw[i,D9]
 have q:∀ d m f,L3 c j l h a a.tt a.lo a.hi e (a8 d) m f=o6 j (i4 c AB l) (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[L3,o6,a8,i4] at i ⊢;rw[i,o,D9,D9]
 exact ⟨r d m f,p d m f,q d m f⟩
lemma Y8 (c i:ℕ) (h f:h6) (m:W J):Z8 c i h f (a8 m)=n9 i (i4 c AB h) (i4 c AC f) (a8 m):=by
 have r:∀ d e j,Fh c h f (a8 d) e j=D7 (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[Fh,D7,a8] at l ⊢;rw[l,(K0 c i h f a e g [] j).1]
 have p:∀ d e j,Ag c i h f (a8 d) e j=H8 i (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[Ag,H8,a8] at l ⊢;rw[l,(K0 c i h f a e g [] j).1];rfl
 have o:∀ d e j,Ah c i h f (a8 d) e j=A0 i (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[Ah,A0,a8] at l ⊢;rw[l,(K0 c i h f a e g [] j).2.1,(K0 c i h f a e g [] j).2.2]
 unfold Z8 n9;cases beq i 0
 . cases m with
   | nil=>rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (Ag c i h f (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (Ah c i h f (a8 q) [a] a.s1) AC (B7 c h f a a.tt a.lo a.hi [] (a8 q) [] 0)) (beq a.tt i) =
        AA (motive:=fun _=>aa) (H8 i (i4 c AB h) (i4 c AC f) (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (A0 i (i4 c AB h) (i4 c AC f) (a8 q) [a] a.s1) AC (m7 (i4 c AB h) (i4 c AC f) a [] (a8 q) [] 0)) (beq a.tt i)
    rw[p (a::q) [] 0,o q [a] a.s1,(K0 c i h f a [] q [] 0).1]
 . exact r m [] 0
lemma Dk (i j v:ℕ) (hA r z p:h6) (a:J) (f d m:W J) (h:ℕ):let o:h6:=fun x b y s e c q t=>AA (i4 i AB hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v)
  let l:h6:=fun x b y s e c q t=>AA (i4 i AC r x b y s e c q t) (p x b y s e c q t) (beq b.tt v)
  (y7 i v hA r z p a a.tt a.lo a.hi f (a8 d) m h=m7 o l a f (a8 d) m h) /\
  (H6 i j v r p a a.tt a.lo a.hi f (a8 d) m h=q6 j l a f (a8 d) m h) /\
  (D3 i j v hA r z p a a.tt a.lo a.hi f (a8 d) m h=o6 j o l a f (a8 d) m h):=by
 intro o l
 have hF:∀ d m h,y7 i v hA r z p a a.tt a.lo a.hi f (a8 d) m h=m7 o l a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g ih=>intro m h;dsimp only[y7,m7,a8] at ih ⊢;rw[ih];dsimp only[o,l,i4];cases beq b.tt v<;>simp only[h8,Bool.or_assoc]
 have a0:∀ d m h,D3 i j v hA r z p a a.tt a.lo a.hi f (a8 d) m h=o6 j o l a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g ih =>
   intro m h;dsimp only[D3,o6,a8] at ih ⊢;rw[ih];dsimp only[o,l,i4];cases ble (lor b.tt (j1 g)) j
   . cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[h8,Bool.or_assoc]
   . rfl
 exact ⟨hF d m h,rfl,a0 d m h⟩
lemma Mj (e h l j:ℕ) (o i r p:h6) (ws:W J):Ei e h l j o i r p (a8 ws)=n9 h (v6 e l j AB o r) (v6 e l j AC i p) (a8 ws):=by
 set y:=v6 e l j AB o r;set s:=v6 e l j AC i p
 have m:∀ a c d f,
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (B7 e o i a a.tt a.lo a.hi c (a8 d) [] f) (y7 e l o i r p a a.tt a.lo a.hi c (a8 d) [] f) (beq a.tt j))
    (y7 e j o i r p a a.tt a.lo a.hi c (a8 d) [] f) (beq a.tt l)=m7 y s a c (a8 d) [] f) /\
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (L3 e h o i a a.tt a.lo a.hi c (a8 d) [] f) (L4 e h i a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h))
    (AA (motive:=fun _=>aa) (D3 e h l o i r p a a.tt a.lo a.hi c (a8 d) [] f) (H6 e h l i p a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h)) (beq a.tt j))
    (AA (motive:=fun _=>aa) (D3 e h j o i r p a a.tt a.lo a.hi c (a8 d) [] f) (H6 e h j i p a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h)) (beq a.tt l) =
    AA (motive:=fun _=>aa) (o6 h y s a c (a8 d) [] f) (q6 h s a c (a8 d) [] f) (ble a.tt h)):=by
  intro a c d f;cases z:beq a.tt l
  . cases h2:beq a.tt j
    . have t:=K0 e h o i a c d [] f;have v:=R0 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v6];rw[z,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v6];rw[z,h2])
      exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
    . have t:=Dk e h l o i r p a c d [] f;have v:=R0 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v6];rw[z,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v6];rw[z,h2])
      exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
  . have t:=Dk e h j o i r p a c d [] f;have v:=R0 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v6];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v6];rw[z])
    exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
 have a1:∀ d c f,Ey e l j o i r p (a8 d) c f=D7 y s (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g ih=>intro c f;dsimp only[Ey,D7,a8] at ih ⊢;rw[ih,(m a c g f).1]
 have a0:∀ d c f,Aa e h l j o i r p (a8 d) c f=A0 h y s (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g ih=>intro c f;dsimp only[Aa,A0,a8] at ih ⊢;rw[ih,(m a c g f).2]
 unfold Ei;cases h0:beq h 0
 . cases ws with
   | nil=>unfold n9;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (n9 h y s (a8 (a::q))) (AA (motive:=fun _=>aa) (Aa e h l j o i r p (a8 q) [a] a.s1) AC _) (beq a.tt h)=_;cases ha:beq a.tt h
    . rfl
    . unfold n9;simp only[h0,a8,ha];rw[a0 q [a] a.s1,(m a [] q 0).1]
 . unfold n9;simp only[h0];exact a1 ws [] 0
lemma Mi (e h i:ℕ) (r o m l:h6) (y:W J):Eh e h i r o m l (a8 y)=n9 h (y5 e i AB r m) (y5 e i AC o l) (a8 y):=by
 set s:=y5 e i AB r m;set p:=y5 e i AC o l
 have j:∀ a c d f,
   (AA (motive:=fun _=>aa) (y7 e i r o m l a a.tt a.lo a.hi c (a8 d) [] f) (m7 m l a c (a8 d) [] f) (beq a.tt i)=m7 s p a c (a8 d) [] f) /\
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (D3 e h i r o m l a a.tt a.lo a.hi c (a8 d) [] f) (H6 e h i o l a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h))
    (AA (motive:=fun _=>aa) (o6 h m l a c (a8 d) [] f) (q6 h l a c (a8 d) [] f) (ble a.tt h)) (beq a.tt i) =
    AA (motive:=fun _=>aa) (o6 h s p a c (a8 d) [] f) (q6 h p a c (a8 d) [] f) (ble a.tt h)):=by
  intro a c d f;cases z:beq a.tt i
  . have hd:=Dk e h i r o m l a c d [] f;have t:=R0 h a _ _ s p c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y5];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[p,y5];rw[z])
    exact ⟨hd.1.trans t.1,by rw[hd.2.1,hd.2.2,t.2.1,t.2.2]⟩
  . have t:=R0 h a m l s p c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y5];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[p,y5];rw[z])
    exact ⟨t.1,by rw[t.2.1,t.2.2]⟩
 have a1:∀ d c f,Ew e i r o m l (a8 d) c f=D7 s p (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g v=>intro c f;dsimp only[Ew,D7,a8] at v ⊢;rw[v,(j a c g f).1]
 have a0:∀ d c f,Z9 e h i r o m l (a8 d) c f=A0 h s p (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g v=>intro c f;dsimp only[Z9,A0,a8] at v ⊢;rw[v,(j a c g f).2]
 unfold Eh;cases h0:beq h 0
 . cases y with
   | nil=>unfold n9;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (n9 h s p (a8 (a::q))) (AA (motive:=fun _=>aa) (Z9 e h i r o m l (a8 q) [a] a.s1) AC _) (beq a.tt h)=_;cases ha:beq a.tt h
    . rfl
    . unfold n9;simp only[h0,a8,ha];rw[a0 q [a] a.s1,(j a [] q 0).1]
 . unfold n9;simp only[h0];exact a1 y [] 0
lemma Lf (y h p f v pz:ℕ) (e:ℕ->ℕ->ℕ->b9->aa) (ws:W J):Df y h p f v pz e (a8 ws)=v4 v (fun a b _ _ s j c t l tt=>AA AB (Q1 h p f pz e a b c t l tt) (beq (lor (lor s j) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ s j c t l tt=>AA AB (Q2 y h p f pz e a b c t l tt) (beq (lor (lor s j) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (a8 ws):=by
 let dA:=Q1 h p f pz e;let z:=Q2 y h p f pz e;let fA:p9:=fun a b _ _ s j c t l tt=>AA AB (dA a b c t l tt) (beq (lor (lor s j) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:p9:=fun a b _ _ s j c t l tt=>AA AB (z a b c t l tt) (beq (lor (lor s j) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)
 have hF:∀ a c d m o i,R4 h dA z a a.tt a.lo a.hi c (a8 d) m i=A5 fA fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[R4,A5,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0)]
 have a3:∀ a c d m o i,Fc h v z a a.tt a.lo a.hi c (a8 d) m i=F4 v fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[Fc,F4,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),D9,Ll]
 have a0:∀ a c d m o i,Eg h z a a.tt a.lo a.hi c (a8 d) m i=F0 fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[Eg,F0,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),D9]
 have a4:∀ a c d m o i,Fb h v dA z a a.tt a.lo a.hi c (a8 d) m i=F3 v fA fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[Fb,F3,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),a0]
 have a2:∀ d c o i,Fd h dA z (a8 d) c i=F5 fA fO (a8 d) c o i:=by
  intro d;induction d with | nil=>intros;rfl | cons a g r=>intro c o i;dsimp only[Fd,F5,a8] at r ⊢;rw[r (a::c) (lor o a.s1) (lor i a.s0),hF]
 have a1:∀ d c o i,Ab h v dA z (a8 d) c i=D8 v fA fO (a8 d) c o i:=by
  intro d;induction d with | nil=>intros;rfl | cons a g r=>intro c o i;dsimp only[Ab,D8,a8] at r ⊢;rw[r (a::c) (lor o a.s1) (lor i a.s0),a4,a3]
 unfold Df;cases h0:beq v 0
 . cases ws with
   | nil=>unfold v4;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (v4 v fA fO (a8 (a::q))) (AA (motive:=fun _=>aa) (Ab h v dA z (a8 q) [a] a.s0) AC (R4 h dA z a a.tt a.lo a.hi [] (a8 q) [] 0)) (beq a.tt v)=_;cases ha:beq a.tt v
    . rfl
    . unfold v4;simp only[h0,a8,ha];rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . unfold v4;simp only[h0];exact a2 ws [] 0 0
lemma Lt (o p m j y v:ℕ) (e:aa) (g f:ℕ->ℕ->ℕ->b9->aa):∀ l i,K2 o p m j y v e g f (a8 l) i (c6 i)=AC<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=AC/\Y3 o p m y v e g f a (d++i) (c6 (d++i)) (c6 c) (a8 c)=AC:=by
 intro l;induction l with
 | nil=>intro i;simp only[K2,a8,ac,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl z =>
  intro i;unfold K2 at z ⊢;dsimp only[a8];rw[D9,h8,ad,L2,z (a::i)];constructor
  . rintro (h1 | ⟨d,t,c,s,r,q⟩)
    . obtain ⟨r,q⟩:=Dp h1;exact ⟨[],a,tl,rfl,r,q⟩
    . exact ⟨d++[a],t,c,by simpa[az,ay] using s,r,by simpa[ay] using q⟩
  . rintro ⟨d,t,c,s,r,q⟩;rcases E0 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (jI r q)
    . exact inr ⟨l3,t,c,c1,r,by simpa[ay] using q⟩
lemma Ly (d m f ls t:ℕ) (g:aa) (j i:ℕ->ℕ->ℕ->b9->aa) {ws e c:W J} {a:J} (h:ws=e.reverse++a::c):Y3 d m f ls t g j i a e (c6 e) (c6 c) (a8 c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (c6 e) (c6 c)) a.a0
   let r:=e.reverse++c
   let v:J:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   D5 ls a.tt q&&beq (land p f) f&&w7 d q ws &&
   ((beq o m&&j q p (c6 (v::r)) (a8 (v::r))) ||
   (g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m &&
    i q (sub p a.c) (c6 (v::a::r)) (a8 (v::a::r))))):=by
 have hc:(ws.map J.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map J.tt).contains (xor d a.tt)||(c.map J.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map J.tt).contains (xor d a.tt)<;>cases (c.map J.tt).contains (xor d a.tt)<;>rfl
 unfold Y3 w7;dsimp only;rw[Eb,Cs,Z4,hc];simp only[e7,BH,ch,List.map_nil,List.contains_nil,BV];cases D5 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map J.tt).contains (xor d a.tt)<;>cases (c.map J.tt).contains (xor d a.tt) <;>
 simp only[BC,ai,ak,aj,ag,ah]
 . -- only the all-pass case remains!
   have a0:lor a.s1 (f3 (e.reverse++c))=f3 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (c6 (e.reverse++c))=c6 (a::(e.reverse++c)):=rfl
   have s:lor (f2 (e.reverse++c)) (land a.s1 (f3 (e.reverse++c)))=f2 (a::(e.reverse++c)):=by
    rw[<- A6];change f2 _|||(a.s1&&&g2 _)=(a.s1&&&g2 _)|||f2 _;exact be _ _
   have hq:lor a.tt (j1 (e.reverse++c))=j1 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA AB c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[h8,a3];have a4:∀ (w:J) (l:W J),lor w.s0 (c6 l)=c6 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (c6 e) (c6 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (c6 e) (c6 c)) a.a0) a.s0) m<;>simp only[ai,BC,ak,BV,BW,bi,Bool.or_comm]<;>rfl
lemma C4 {d e c:W J}:lor (lor (f3 d) (f3 e)) (f3 c)=f3 (e7 d e c):=by simp only[e7,K4,A9,P3,i9,bd]
lemma C3 {d e c:W J}:lor (lor (c6 d) (c6 e)) (c6 c)=c6 (e7 d e c):=by simp only[e7,l9,A9,P3,i9,bd]
def l6 (pz:ℕ) (d:aa) (a b:J):ℕ :=
 if d then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))
def l8 (f e:ℕ) (d:aa) (a b:J) (ws:W J):aa :=
 if d then H2 f (g1 e d a b).tt ws else G8 (g1 e d a b).tt ws
lemma Q7 (c t:aa):AA AB t c=(c&&t):=by cases c<;>rfl
lemma Xy (j i h g f e d c:aa) (p:j=f) (o:i=e) (m:h=d) (l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma C1 (w:J) (r:W J):b9.cons w (f3 r) (c6 r) (f2 r) (lor w.tt (j1 r)) (a8 r)=a8 (w::r):=rfl
lemma A7 (w:J) (r:W J):lor (f2 r) (land w.s1 (f3 r))=f2 (w::r):=Dm w r
lemma Lz (w x:J) (r:W J):lor (lor (f2 r) (land x.s1 (f3 r))) (land w.s1 (lor x.s1 (f3 r)))=f2 (w::x::r):=by change lor (lor (f2 r) (land x.s1 (f3 r))) (land w.s1 (f3 (x::r)))=_;rw[A7,A7]
lemma jE (w a b:J) (r:W J):lor (lor (lor (f2 r) (land b.s1 (f3 r))) (land a.s1 (lor b.s1 (f3 r)))) (land w.s1 (lor a.s1 (lor b.s1 (f3 r))))=f2 (w::a::b::r):=by change lor (lor (lor (f2 r) (land b.s1 (f3 r))) (land a.s1 (f3 (b::r)))) (land w.s1 (f3 (a::b::r)))=_;rw[A7,A7,A7]
lemma H5 {f d e c:W J} {a b:J} (h:f=d.reverse++a::(e.reverse++b::c)):(e7 d e c).length+2=f.length:=by rw[h];unfold e7;simp only[length_append,List.length_reverse,aN];omega
lemma E1 (c x:J) (r:W J):b9.cons c (lor x.s1 (f3 r)) (lor x.s0 (c6 r)) (lor (f2 r) (land x.s1 (f3 r))) (lor c.tt (lor x.tt (j1 r))) (b9.cons x (f3 r) (c6 r) (f2 r) (lor x.tt (j1 r)) (a8 r))=a8 (c::x::r):=by simp only[a8,A7];rfl
lemma Di (c a b:J) (r:W J):b9.cons c (lor a.s1 (lor b.s1 (f3 r))) (lor a.s0 (lor b.s0 (c6 r))) (lor (lor (f2 r) (land b.s1 (f3 r))) (land a.s1 (lor b.s1 (f3 r)))) (lor c.tt (lor a.tt (lor b.tt (j1 r)))) (b9.cons a (lor b.s1 (f3 r)) (lor b.s0 (c6 r)) (lor (f2 r) (land b.s1 (f3 r))) (lor a.tt (lor b.tt (j1 r))) (b9.cons b (f3 r) (c6 r) (f2 r) (lor b.tt (j1 r)) (a8 r)))=a8 (c::a::b::r):=by have e:lor (f2 r) (land b.s1 (f3 r))=f2 (b::r):=A7 b r;have d:lor (f2 (b::r)) (land a.s1 (lor b.s1 (f3 r)))=f2 (a::b::r):=A7 a (b::r);simp only[e,d];rfl
lemma Ez (j e:ℕ) (d:aa) {ws f g c:W J} {a b:J} (s:ws=f.reverse++a::(g.reverse++b::c)) (k:J->ℕ->ℕ->ℕ->ℕ->b9->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo
   let m:=if d then lor a.hi b.hi else land a.hi b.hi
   let h:=xor i m;let l:=land i h;let r:=xor h l
   let t:=if d then lor a.tt b.tt else land a.tt b.tt
   AA (u4 t a b f g (a8 c) fun v y p q o=>o9 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o)
    (u5 j t a b f g (a8 c) fun v y p q o=>p4 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d) =
  (l8 j e d a b ws &&
   k (g1 e d a b) (f3 (e7 f g c)) (c6 (e7 f g c)) (f2 (e7 f g c)) (j1 (e7 f g c)) (a8 (e7 f g c))):=by
 cases d
 . simp only[l8,g1,o9,ac,↓reduceIte];rw[O8 _ s]
 . simp only[l8,g1,p4,↓reduceIte];rw[O9 _ _ s]
def Q4 (g f h j d m pz:ℕ) (e:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d e a b;let i:=l6 pz e a b
 beq (lor (c6 r) nw.s0) j&&beq (land i d) d&&l8 g d e a b ws &&
 f8 g f h j d (m+2) AB nw.tt i (nw::r)
def Y9 (h e f i d m sz pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let g:=l6 pz j a b;let b0:=lor (c6 r) nw.s0;let fr:=l8 h d j a b ws
 beq (land g d) d &&
 ((beq b0 i&&fr&&f8 h e f i d (m+2) AB nw.tt g (nw::r)) ||
  (beq (lor b0 a.s0) i&&beq (land (sub g a.c) d) d&&fr&&f8 h e f i d (m+2) AB nw.tt (sub g a.c) (nw::a::r)) ||
  (beq (lor b0 b.s0) i&&beq (land (sub g b.c) d) d&&fr&&f8 h e f i d (m+2) AB nw.tt (sub g b.c) (nw::b::r)) ||
  (ble (succ sz) (succ (succ (succ m)))&&beq (land (sub (sub g a.c) b.c) d) d&&fr&&f8 h e f i d (m+2) AB nw.tt (sub (sub g a.c) b.c) (nw::a::b::r)))
def G5 (h g i e d m pz:ℕ) (f:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d f a b;let j:=l6 pz f a b;let o1:=f3 r
 beq (lor o1 nw.s1) e&&beq (land j d) d&&(beq (lor o1 nw.s0) e||beq (lor o1 nw.a0) e) &&
 j9 e (nw::r)&&l8 h d f a b ws&&f8 h g i e d (m+2) AC nw.tt j (nw::r)
def G6 (h e g f d m pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let i:=l6 pz j a b;let o1:=f3 r;let b0:=lor (c6 r) nw.s0;let fr:=l8 h d j a b ws
 beq (land i d) d &&
 ((beq (lor o1 nw.s1) f&&(beq (lor o1 nw.s0) f||beq (lor o1 nw.a0) f)&&j9 f (nw::r)&&fr&&f8 h e g f d (m+2) AC nw.tt i (nw::r)) ||
  (beq (lor b0 a.s0) f&&beq (land (sub i a.c) d) d&&fr&&f8 h e g f d (m+2) AC nw.tt (sub i a.c) (nw::a::r)) ||
  (beq (lor b0 b.s0) f&&beq (land (sub i b.c) d) d&&fr&&f8 h e g f d (m+2) AC nw.tt (sub i b.c) (nw::b::r)))
def u7 (g f h j d m pz:ℕ) (e:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d e a b;let i:=l6 pz e a b
 beq (lor (f3 r) nw.s1) j&&beq (land i d) d&&l8 g d e a b ws &&
 f8 g f h j d (m+2) AC nw.tt i (nw::r)
def o7 (i f g e d m pz:ℕ) (j k:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d k a b;let h:=l6 pz k a b;let o1:=f3 r;let b1:=lor o1 nw.s1;let fr:=l8 i d k a b ws
 beq (land h d) d &&
 ((beq b1 e&&fr&&f8 i f g e d (m+2) AC nw.tt h (nw::r)) ||
  (beq (lor b1 a.s1) e&&beq (land (sub h a.c) d) d&&y6 e o1 nw.s0 nw.a0 a.s0 a.a0&&j9 e (nw::a::r)&&fr&&f8 i f g e d (m+2) AC nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (lor b1 b.s1) e&&beq (land (sub h b.c) d) d&&y6 e o1 nw.s0 nw.a0 b.s0 b.a0&&j9 e (nw::b::r)&&fr&&f8 i f g e d (m+2) AC nw.tt (sub h b.c) (nw::b::r)) ||
  (j&&beq (land (sub (sub h a.c) b.c) d) d&&beq (lor e nw.s0) e&&fr&&f8 i f g e d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)))
def Z5 (g e f i d m sz pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let h:=l6 pz j a b;let b1:=lor (f3 r) nw.s1;let fr:=l8 g d j a b ws
 beq (land h d) d &&
 ((beq b1 i&&fr&&f8 g e f i d (m+2) AC nw.tt h (nw::r)) ||
  (beq (lor b1 a.s1) i&&beq (land (sub h a.c) d) d&&fr&&f8 g e f i d (m+2) AC nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (lor b1 b.s1) i&&beq (land (sub h b.c) d) d&&fr&&f8 g e f i d (m+2) AC nw.tt (sub h b.c) (nw::b::r)) ||
  (beq (land (sub (sub h a.c) b.c) d) d&&fr &&
   (if beq (succ (succ sz)) (succ (succ (succ m))) then j9 i (nw::a::b::r)&&f8 g e f i d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)
   else f8 g e f i d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r))))
lemma X5 (l f j g c m s:ℕ) (d:aa) {t h i e:W J} {a b:J} (hsz:t.length=m+4) (o:t=h.reverse++a::(i.reverse++b::e)):AA AB ((if d then Q2 l g c (shiftRight c 5) s (h5 l f j g c m).fTight else Q1 g c (shiftRight c 5) s (h5 l f j g c m).fTight) a b h i (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c6 h) (c6 i)) (c6 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=Q4 l f j g c m s d a b t (e7 h i e):=by
 have p:(g1 c d a b::e7 h i e).length=m+3:=by have:=H5 o;simp;omega
 have q:=(B9 l f j g c m (g1 c d a b).tt (l6 s d a b) (g1 c d a b::e7 h i e) p).1;cases d
 . simp only[Q4,l8,l6,g1,Q1,ac,↓reduceIte] at q ⊢;rw[C3];cases v:beq (lor (c6 (e7 h i e)) _) g;simp;cases beq (land _ c) c;simp;rw[O8 _ o];dsimp only[o9,Nat.add];have r:c6 (g1 c AB a b::e7 h i e)=g:=(be _ _).trans (beq_eq.mp v);simp only[g1,ac,↓reduceIte] at r;rw[r] at q;rw[C1,q];simp
 . simp only[Q4,l8,l6,g1,Q2,↓reduceIte] at q ⊢;rw[C3];cases v:beq (lor (c6 (e7 h i e)) _) g;simp;cases beq (land _ c) c;simp;rw[O9 _ _ o];dsimp only[p4,Nat.add];have r:c6 (g1 c AC a b::e7 h i e)=g:=(be _ _).trans (beq_eq.mp v);simp only[g1,↓reduceIte] at r;rw[r] at q;rw[C1,q];simp
lemma x7 (j h i l c m q:ℕ) (d:aa) {v f g e:W J} {a b:J} (hsz:v.length=m+2) (o:v=f.reverse++a::(g.reverse++b::e)):AA AB ((if d then Es j c (shiftRight c 5) q (h5 j h i l c m).fD1 else El c (shiftRight c 5) q (h5 j h i l c m).fD1) a b (lor (f3 f) (f3 g)) (f3 e) f g (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (f3 f) (f3 g)) (f3 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=u7 j h i l c m q d a b v (e7 f g e):=by
 have p:(g1 c d a b::e7 f g e).length=m+1:=by have:=H5 o;simp;omega
 have s:=A7 (g1 c d a b) (e7 f g e);have t:lor (g1 c d a b).s0 (c6 (e7 f g e))=c6 (g1 c d a b::e7 f g e):=rfl;have r:=X9 j h i l c m (g1 c d a b).tt (l6 q d a b) (g1 c d a b::e7 f g e) p;cases d
 . simp only[u7,l8,l6,g1,El,ac,↓reduceIte] at s t r ⊢;rw[C4];cases beq (lor (f3 (e7 f g e)) _) l;simp;cases beq (land _ c) c;simp;rw[O8 _ o];dsimp only[o9,Nat.add];rw[s,t,C1,r];simp
 . simp only[u7,l8,l6,g1,Es,↓reduceIte] at s t r ⊢;rw[C4];cases beq (lor (f3 (e7 f g e)) _) l;simp;cases beq (land _ c) c;simp;rw[O9 _ _ o];dsimp only[p4,Nat.add];rw[s,t,C1,r];simp
lemma p6 (h d f e c m pz:ℕ) (g i:aa) {ws o p j:W J} {a b:J} (hsz:ws.length=m+2) (a3:ws=o.reverse++a::(p.reverse++b::j)) (c2:g=AC->c6 ws=e):(if i then X6 h e c (shiftRight c 5) pz g (h5 h d f e c m).fTight (h5 h d f e c m).fD0 (h5 h d f e c m).fD1 else X4 e c (shiftRight c 5) pz g (h5 h d f e c m).fTight (h5 h d f e c m).fD0 (h5 h d f e c m).fD1) a b (lor (f3 o) (f3 p)) (f3 j) o p (a8 j) (if i then lor a.tt b.tt else land a.tt b.tt)=o7 h d f e c m pz g i a b ws (e7 o p j):=by
 have hrl:=H5 a3;set w:=g1 c i a b;set r:=e7 o p j;set l:=l6 pz i a b;have d1:(w::r).length=m+1:=by simp;omega
 have c0:∀ k:J,(w::k::r).length=m+2:=fun _=>by simp;omega
 have d0:(w::a::b::r).length=m+3:=by simp;omega
 have a4:g=AC->beq (lor e w.s0) e=AC->c6 (w::a::b::r)=e:=fun c1 hb=>by
  rw[l9,Cw,<- a3,c2 c1];exact beq_eq.mp hb
 have a1:=Kq e w a o p j;have a0:=Kq e w b o p j;have b0:=A7 w r;have b2:lor w.s0 (c6 r)=c6 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (c6 r))=c6 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (c6 r))=c6 (w::b::r):=rfl;have z:=X9 h d f e c m w.tt l (w::r) d1;have y:=P7 h d f e c m w.tt (sub l a.c) (w::a::r) (c0 a);have v:=P7 h d f e c m w.tt (sub l b.c) (w::b::r) (c0 b);have a2:=C1 w r;have s:=E1 w a r;have q:=E1 w b r;have t:=Di w a b r
 have b1:(g&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor e w.s0) e&&(l8 h c i a b ws&&(h5 h d f e c m).fTight w.tt (sub (sub l a.c) b.c) e (a8 (w::a::b::r)))))) =
   (g&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor e w.s0) e&&l8 h c i a b ws&&f8 h d f e c (m+2) AC w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by
  cases c1:g;simp;cases c3:beq (lor e w.s0) e;simp
  have hf:=(B9 h d f e c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) d0).2;rw[a4 c1 c3] at hf;rw[hf];ac_rfl
 cases i
 . simp only[w,r,l,o7,l8,l6,g1,X4,Dw,Me,ac,↓reduceIte] at a1 a0 b0 b2 b4 b3 z y v a2 s q t b1 ⊢;rw[C4];cases beq (land (sub pz _) c) c;simp;simp only[ai,h8,Q7,O8 _ a3,o9,a2,s,q,t,a1,a0,b0,b2,b4,b3,z,y,v];exact Xy _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b1
 . simp only[w,r,l,o7,l8,l6,g1,X6,Dy,Mh,↓reduceIte] at a1 a0 b0 b2 b4 b3 z y v a2 s q t b1 ⊢;rw[C4];cases beq (land (sub pz _) c) c;simp;simp only[ai,h8,Q7,O9 _ _ a3,p4,a2,s,q,t,a1,a0,b0,b2,b4,b3,z,y,v];exact Xy _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b1
lemma W9 (l f i j c m t:ℕ) (d:aa) {y g h e:W J} {a b:J} (hsz:y.length=m+3) (r:y=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then Er l j c (shiftRight c 5) t (h5 l f i j c m).fD0 else Ek j c (shiftRight c 5) t (h5 l f i j c m).fD0) a b (lor (f3 g) (f3 h)) (f3 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (f3 g) (f3 h)) (f3 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=G5 l f i j c m t d a b y (e7 g h e):=by
 have s:(g1 c d a b::e7 g h e).length=m+2:=by have:=H5 r;simp;omega
 have q:=Kp j (g1 c d a b) g h e;have v:lor (g1 c d a b).s0 (c6 (e7 g h e))=c6 (g1 c d a b::e7 g h e):=rfl;have p:=C1 (g1 c d a b) (e7 g h e);have o:=P7 l f i j c m (g1 c d a b).tt (l6 t d a b) (g1 c d a b::e7 g h e) s;cases d
 . simp only[G5,l8,l6,g1,Ek,ac,↓reduceIte] at q v p o ⊢;rw[C4,q,O8 _ r];simp only[o9,v,p,o,h8,Q7];ac_rfl
 . simp only[G5,l8,l6,g1,Er,↓reduceIte] at q v p o ⊢;rw[C4,q,O9 _ _ r];simp only[p4,v,p,o,h8,Q7];ac_rfl
lemma X0 (g e f d c m pz:ℕ) (h:aa) {ws j l i:W J} {a b:J} (hsz:ws.length=m+3) (b1:ws=j.reverse++a::(l.reverse++b::i)):(let p0:=l6 pz h a b;let lo:=if h then lor a.lo b.lo else land a.lo b.lo;let hi:=if h then lor a.hi b.hi else land a.hi b.hi
   let z:=xor lo hi;let s0:=land lo z;let b0:=lor (lor (lor (c6 j) (c6 l)) (c6 i)) s0;let tt:=if h then lor a.tt b.tt else land a.tt b.tt
   let mk (a0:ℕ) (k:J->ℕ->ℕ->ℕ->ℕ->b9->aa):=AA (u4 tt a b j l (a8 i) fun p s v q y=>o9 (shiftRight c 5) tt lo hi s0 z a0 a b fun o=>k o p s v q y) (u5 g tt a b j l (a8 i) fun p s v q y=>p4 (shiftRight c 5) tt lo hi s0 z a0 a b fun o=>k o p s v q y) h
   AA AB (AA (AA (AA AB
    (let pb:=sub p0 b.c;AA AB (mk (xor z s0) fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun pb _=>(h5 g e f d c m).fTight o.tt pb d (.cons o (lor b.s1 p) (lor b.s0 s) (lor v (land b.s1 p)) (lor o.tt (lor b.tt q)) (.cons b p s v (lor b.tt q) y))) (add pb 1)) (beq (land pb c) c)) (beq (lor b0 b.s0) d))
    AC (AA AB (let pa:=sub p0 a.c;AA AB (mk (xor z s0) fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun pa _=>(h5 g e f d c m).fTight o.tt pa d (.cons o (lor a.s1 p) (lor a.s0 s) (lor v (land a.s1 p)) (lor o.tt (lor a.tt q)) (.cons a p s v (lor a.tt q) y))) (add pa 1)) (beq (land pa c) c)) (beq (lor b0 a.s0) d)))
    AC (let o1:=lor (lor (f3 j) (f3 l)) (f3 i);AA AB (let a0:=xor z s0;AA AB (AA AB (mk a0 fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun p0 _=>(h5 g e f d c m).fD0 o.tt p0 (lor o.s0 s) (.cons o p s v (lor o.tt q) y)) (add p0 1)) (J2 d s0 z a0 j l (a8 i))) (AA (beq (lor o1 a0) d) AC (beq (lor o1 s0) d))) (beq (lor o1 z) d))) (beq (land p0 c) c)) =
  G6 g e f d c m pz h a b ws (e7 j l i):=by
 have hrl:=H5 b1;set w:=g1 c h a b;set r:=e7 j l i;set t:=l6 pz h a b;set fr:=l8 g c h a b ws
 have b4:∀ (x:J) (px:ℕ),AA AB (AA AB (fr&&(h5 g e f d c m).fTight w.tt px d (a8 (w::x::r))) (beq (land px c) c)) (beq (lor (lor (c6 r) w.s0) x.s0) d) =
   (beq (lor (lor (c6 r) w.s0) x.s0) d&&beq (land px c) c&&fr&&f8 g e f d c (m+2) AC w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (lor (lor (c6 r) w.s0) x.s0) d;simp;cases beq (land px c) c;simp
  have hm:c6 (w::x::r)=d:=by rw[<- beq_eq.mp hb];change _|||(x.s0|||c6 _)=(c6 _|||_)|||x.s0;rw[be x.s0 (c6 _),<- bd,be _ (c6 _)]
  have hf:=(B9 g e f d c m w.tt px (w::x::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];simp
 dsimp only[G6];rw[C4,C3];cases beq (land t c) c;simp;have c0:=Kp d w j l i;have h0:lor w.s0 (c6 r)=c6 (w::r):=rfl;have a4:=C1 w r;have a2:=E1 w a r;have a1:=E1 w b r;have b3:=b4 a (sub t a.c);have b2:=b4 b (sub t b.c);have a3:=P7 g e f d c m w.tt t (w::r) (by simp;omega);simp only[ai,h8,Ez g c h b1];dsimp only[w,r,t,fr,g1] at c0 h0 a4 a2 a1 b3 b2 a3 ⊢;simp only[a4,a2,a1];rw[h0,b3,b2,c0,a3];simp only[Q7];ac_rfl
lemma X7 (g d f e c m l pz:ℕ) (h:aa) {ws a1 a2 p:W J} {a b:J} (hsz:ws.length=l) (hle:l<=m+3) (d0:ws=a1.reverse++a::(a2.reverse++b::p)):(let k1:=beq l (succ (succ (succ m)));let k2:=beq (succ l) (succ (succ (succ m)))
   let p0:=l6 pz h a b;let lo:=if h then lor a.lo b.lo else land a.lo b.lo;let hi:=if h then lor a.hi b.hi else land a.hi b.hi
   let s1:=xor lo hi;let s0:=land lo s1;let b0:=lor (lor (lor (c6 a1) (c6 a2)) (c6 p)) s0;let tt:=if h then lor a.tt b.tt else land a.tt b.tt
   let mk (k:J->ℕ->ℕ->ℕ->ℕ->b9->aa):=let a0:=xor s1 s0;AA (u4 tt a b a1 a2 (a8 p) fun o s t q z=>o9 (shiftRight c 5) tt lo hi s0 s1 a0 a b fun i=>k i o s t q z) (u5 g tt a b a1 a2 (a8 p) fun o s t q z=>p4 (shiftRight c 5) tt lo hi s0 s1 a0 a b fun i=>k i o s t q z) h
   let r5:=h5 g d f e c m
   AA AB (AA (AA (AA (AA AB
    (let j:=sub (sub p0 a.c) b.c;AA AB (mk fun i o s t q z=>let a3:=lor b.s1 o;let c1:=lor b.s0 s;let c2:=lor t (land b.s1 o);let bq:=lor b.tt q;let e2:=lor a.s1 a3;let a4:=lor a.s0 c1;let e3:=lor c2 (land a.s1 a3);let aq:=lor a.tt bq;AD (motive:=fun _=>aa) AB (fun j _=>AA (r5.fMono i.tt j (succ l) (lor i.s0 a4) (.cons i e2 a4 e3 (lor i.tt aq) (.cons a a3 c1 c2 aq (.cons b o s t bq z)))) (r5.fTight i.tt j (lor i.s0 a4) (.cons i e2 a4 e3 (lor i.tt aq) (.cons a a3 c1 c2 aq (.cons b o s t bq z)))) k2) (add j 1)) (beq (land j c) c)) (ble (succ l) (succ (succ (succ m)))))
    AC (AA AB (let pb:=sub p0 b.c;AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun pb _=>AA (r5.fMono i.tt pb l e (.cons i (lor b.s1 o) (lor b.s0 s) (lor t (land b.s1 o)) (lor i.tt (lor b.tt q)) (.cons b o s t (lor b.tt q) z))) (r5.fTight i.tt pb e (.cons i (lor b.s1 o) (lor b.s0 s) (lor t (land b.s1 o)) (lor i.tt (lor b.tt q)) (.cons b o s t (lor b.tt q) z))) k1) (add pb 1)) (beq (land pb c) c)) (beq (lor b0 b.s0) e)))
    AC (AA AB (let pa:=sub p0 a.c;AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun pa _=>AA (r5.fMono i.tt pa l e (.cons i (lor a.s1 o) (lor a.s0 s) (lor t (land a.s1 o)) (lor i.tt (lor a.tt q)) (.cons a o s t (lor a.tt q) z))) (r5.fTight i.tt pa e (.cons i (lor a.s1 o) (lor a.s0 s) (lor t (land a.s1 o)) (lor i.tt (lor a.tt q)) (.cons a o s t (lor a.tt q) z))) k1) (add pa 1)) (beq (land pa c) c)) (beq (lor b0 a.s0) e)))
    AC (AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun p0 _=>r5.fMono i.tt p0 (sub l 1) e (.cons i o s t (lor i.tt q) z)) (add p0 1)) (beq b0 e))) (beq (land p0 c) c)) =
  Y9 g d f e c m l pz h a b ws (e7 a1 a2 p):=by
 have hrl:=H5 d0;set w:=g1 c h a b;set r:=e7 a1 a2 p;set v:=l6 pz h a b;set fr:=l8 g c h a b ws;have h1:(w::r).length=sub l 1:=by change _=l - 1;simp;omega
 have e0:∀ x:J,(w::x::r).length=l:=fun _=>by simp;omega
 have d3:(w::a::b::r).length=succ l:=by simp;omega
 have hD:AA AB (fr&&(h5 g d f e c m).fMono w.tt v (sub l 1) e (a8 (w::r))) (beq (lor (c6 r) w.s0) e) =
   (beq (lor (c6 r) w.s0) e&&fr&&f8 g d f e c (m+2) AB w.tt v (w::r)):=by
  cases hb:beq (lor (c6 r) w.s0) e;simp
  have hm:c6 (w::r)=e:=(be _ _).trans (beq_eq.mp hb);have hf:=C0 g d f e c m w.tt v (w::r) (by simp;omega);rw[hm,h1] at hf;rw[hf];simp
 have e1:∀ (x:J) (px:ℕ),AA AB (AA AB (fr&&AA ((h5 g d f e c m).fMono w.tt px l e (a8 (w::x::r))) ((h5 g d f e c m).fTight w.tt px e (a8 (w::x::r))) (beq l (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (c6 r) w.s0) x.s0) e) =
   (beq (lor (lor (c6 r) w.s0) x.s0) e&&beq (land px c) c&&fr&&f8 g d f e c (m+2) AB w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (lor (lor (c6 r) w.s0) x.s0) e;simp;cases beq (land px c) c;simp
  have hm:c6 (w::x::r)=e:=by rw[<- beq_eq.mp hb];change _|||(x.s0|||c6 _)=(c6 _|||_)|||x.s0;rw[be x.s0 (c6 _),<- bd,be _ (c6 _)]
  cases y:beq l (succ (succ (succ m)))
  . have e4:l≠m+3:=fun he=>by rw[beq_eq.mpr he] at y;cases y
    have hf:=C0 g d f e c m w.tt px (w::x::r) (by simp;omega);rw[hm,e0 x] at hf;rw[hf];simp
  . have f0:=beq_eq.mp y;have hf:=(B9 g d f e c m w.tt px (w::x::r) (by simp;omega)).1;rw[hm] at hf;rw[hf];simp
 have h0:∀ j,AA AB (AA AB (fr&&AA ((h5 g d f e c m).fMono w.tt j (succ l) (c6 (w::a::b::r)) (a8 (w::a::b::r))) ((h5 g d f e c m).fTight w.tt j (c6 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ l) (succ (succ (succ m))))) (beq (land j c) c)) (ble (succ l) (succ (succ (succ m)))) =
   (ble (succ l) (succ (succ (succ m)))&&beq (land j c) c&&fr&&f8 g d f e c (m+2) AB w.tt j (w::a::b::r)):=fun j=>by
  cases g0:ble (succ l) (succ (succ (succ m)));simp;cases beq (land j c) c;simp;have h2:succ l<=m+3:=ble_eq.mp g0
  cases y:beq (succ l) (succ (succ (succ m)))
  . have e4:succ l≠m+3:=fun he=>by rw[beq_eq.mpr he] at y;cases y
    have hf:=C0 g d f e c m w.tt j (w::a::b::r) (by simp;omega);rw[d3] at hf;rw[hf];simp
  . have f0:=beq_eq.mp y;rw[(B9 g d f e c m _ _ _ (by simp;omega)).1];simp
 dsimp only[Y9];rw[C3];cases beq (land v c) c;simp;simp only[ai,h8,Ez g c h d0];have d2:=e1 a (sub v a.c);have d1:=e1 b (sub v b.c);have b4:=h0 (sub (sub v a.c) b.c);have c3:=C1 w r;have b2:=E1 w a r;have b1:=E1 w b r;have b3:=Di w a b r;have c0:lor w.s0 (lor a.s0 (lor b.s0 (c6 r)))=c6 (w::a::b::r):=rfl;dsimp only[w,r,v,fr,g1] at hD d2 d1 b4 c3 b2 b1 b3 c0 ⊢;simp only[c3,b2,b1,b3,c0];rw[hD,d2,d1,b4];ac_rfl
lemma Y5 (f d e g c m j pz:ℕ) (h:aa) {ws p q o:W J} {a b:J} (hsz:ws.length=j) (hlt:succ j < m+3) (b0:ws=p.reverse++a::(q.reverse++b::o)):(let p0:=l6 pz h a b;let r5:=h5 f d e g c m
   AA AB (Z7 f g c (shiftRight c 5) j (beq (succ (succ j)) (succ (succ (succ m)))) (beq (succ (succ (succ j))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 h a b (lor (f3 p) (f3 q)) (f3 o) p q (a8 o) (if h then lor a.tt b.tt else land a.tt b.tt) p0 (if h then lor a.lo b.lo else land a.lo b.lo) (if h then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c)) =
  Z5 f d e g c m j pz h a b ws (e7 p q o):=by
 have hrl:=H5 b0;set w:=g1 c h a b;set r:=e7 p q o;set l:=l6 pz h a b;set fr:=l8 f c h a b ws;have e0:(w::r).length=sub j 1:=by change _=j - 1;simp;omega
 have c2:∀ x:J,(w::x::r).length=j:=fun _=>by simp;omega
 have c1:(w::a::b::r).length=succ j:=by simp;omega
 have hD:AA AB (fr&&(h5 f d e g c m).fD2 w.tt l (sub j 1) (c6 (w::r)) (a8 (w::r))) (beq (lor (f3 r) w.s1) g) =
   (beq (lor (f3 r) w.s1) g&&fr&&f8 f d e g c (m+2) AC w.tt l (w::r)):=by
  have z:=Dr f d e g c m w.tt l (w::r) (by simp;omega);rw[e0] at z;rw[z];cases beq (lor (f3 r) w.s1) g<;>simp
 have c3:∀ (x:J) (s:ℕ),AA AB (AA AB (fr&&AA ((h5 f d e g c m).fD2 w.tt s j (c6 (w::x::r)) (a8 (w::x::r))) ((h5 f d e g c m).fD1 w.tt s (c6 (w::x::r)) (f2 (w::x::r)) (a8 (w::x::r))) (beq (succ (succ j)) (succ (succ (succ m))))) (beq (land s c) c)) (beq (lor (lor (f3 r) w.s1) x.s1) g) =
   (beq (lor (lor (f3 r) w.s1) x.s1) g&&beq (land s c) c&&fr&&f8 f d e g c (m+2) AC w.tt s (w::x::r)):=fun x s=>by
  cases hc:beq (succ (succ j)) (succ (succ (succ m)))
  . have hne:succ (succ j)≠m+3:=fun he=>by rw[beq_eq.mpr he] at hc;cases hc
    have z:=Dr f d e g c m w.tt s (w::x::r) (by simp;omega);rw[c2 x] at z;rw[z];cases beq (lor (lor (f3 r) w.s1) x.s1) g<;>cases beq (land s c) c<;>simp
  . have b1:=beq_eq.mp hc;rw[X9 f d e g c m _ _ _ (by simp;omega)];cases beq (lor (lor (f3 r) w.s1) x.s1) g<;>cases beq (land s c) c<;>simp
 have d3:∀ i,AA AB (fr&&AA (AA ((h5 f d e g c m).fD2 w.tt i (succ j) (c6 (w::a::b::r)) (a8 (w::a::b::r))) ((h5 f d e g c m).fD1 w.tt i (c6 (w::a::b::r)) (f2 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ (succ (succ j))) (succ (succ (succ m))))) (AA AB ((h5 f d e g c m).fD0 w.tt i (c6 (w::a::b::r)) (a8 (w::a::b::r))) (Q0 g (a8 (w::a::b::r)))) (beq (succ (succ j)) (succ (succ (succ m))))) (beq (land i c) c) =
   (beq (land i c) c&&fr&&(if beq (succ (succ j)) (succ (succ (succ m))) then j9 g (w::a::b::r)&&f8 f d e g c (m+2) AC w.tt i (w::a::b::r) else f8 f d e g c (m+2) AC w.tt i (w::a::b::r))):=fun i=>by
  cases hc:beq (succ (succ j)) (succ (succ (succ m)))
  . have e2:succ (succ j)≠m+3:=fun he=>by rw[beq_eq.mpr he] at hc;cases hc
    simp only[ac,↓reduceIte];cases a3:beq (succ (succ (succ j))) (succ (succ (succ m)))
    . have e1:succ (succ (succ j))≠m+3:=fun he=>by rw[beq_eq.mpr he] at a3;cases a3
      have z:=Dr f d e g c m w.tt i (w::a::b::r) (by simp;omega);rw[c1] at z;rw[z];cases beq (land i c) c<;>simp
    . have b1:=beq_eq.mp a3;rw[X9 f d e g c m _ _ _ (by simp;omega)];cases beq (land i c) c<;>simp
  . have b1:=beq_eq.mp hc;simp only[↓reduceIte];rw[iU,P7 f d e g c m _ _ _ (by simp;omega)];cases beq (land i c) c<;>cases j9 g _<;>simp
 dsimp only[Z5,Z7];rw[C4];cases beq (land l c) c;simp;simp only[ai,h8,Ez f c h b0];have c0:=c3 a (sub l a.c);have b4:=c3 b (sub l b.c);have a1:=d3 (sub (sub l a.c) b.c);have a4:=C1 w r;have v:=E1 w a r;have t:=E1 w b r;have y:=Di w a b r;have d0:lor w.s0 (c6 r)=c6 (w::r):=rfl;have d2:lor w.s0 (lor a.s0 (c6 r))=c6 (w::a::r):=rfl;have d1:lor w.s0 (lor b.s0 (c6 r))=c6 (w::b::r):=rfl;have a2:lor w.s0 (lor a.s0 (lor b.s0 (c6 r)))=c6 (w::a::b::r):=rfl;have b3:=Lz w a r;have b2:=Lz w b r;have a0:=jE w a b r;dsimp only[w,r,l,fr,g1] at hD c0 b4 a1 a4 v t y d0 d2 d1 a2 b3 b2 a0 ⊢;simp only[a4,v,t,y,d0,d2,d1,a2,b3,b2,a0];rw[hD,c0,b4,a1];ac_rfl
lemma jY (d:aa) {e f c:W J}:lor (lor (e6 d e) (e6 d f)) (e6 d c)=e6 d (e7 e f c):=by
 cases d;rw[<- l9,<- l9,<- l9,<- l9];exact C3
 rw[<- K4,<- K4,<- K4,<- K4];exact C4
lemma G2 (t m j:ℕ) (d:aa) (f p ls pz:ℕ) (ws v y s:W J) (a b:J) (q:aa) (P:i2->aa):(o5 t m j d f p ls pz ws a b (f9 d a) (f9 d b) (lor (e6 d v) (e6 d y)) (e7 v y s) s q).any P=AC<->let w:=g1 j q a b;let o:=l6 pz q a b;let r:=e7 v y s
  let z:=e6 d r;let bD:=lor z (f9 d w)
  m6 ls a.tt b.tt w.tt=AC/\beq (land o j) j=AC/\l8 t j q a b ws=AC /\
  ((ble (sub p 1) f=AC/\beq bD m=AC/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=AC /\
    (if d&&beq p f then j9 m (w::r)=AC/\P ⟨w.tt,o,w::r⟩=AC else P ⟨w.tt,o,w::r⟩=AC)) \/
   (ble p f=AC/\beq (land (sub o a.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d a)) m)=AC /\
    (!(d&&beq (succ p) f)||y6 m z w.s0 w.a0 a.s0 a.a0)=AC /\
    (if d&&beq p f then beq (e6 AB (w::a::r)) m=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC
     else if d&&beq (succ p) f then j9 m (w::a::r)=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC
     else P ⟨w.tt,sub o a.c,w::a::r⟩=AC)) \/
   (ble p f=AC/\beq (land (sub o b.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d b)) m)=AC /\
    (!(d&&beq (succ p) f)||y6 m z w.s0 w.a0 b.s0 b.a0)=AC /\
    (if d&&beq p f then beq (e6 AB (w::b::r)) m=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC
     else if d&&beq (succ p) f then j9 m (w::b::r)=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC
     else P ⟨w.tt,sub o b.c,w::b::r⟩=AC)) \/
   (ble (succ p) f=AC/\beq (land (sub (sub o a.c) b.c) j) j=AC /\
    (if d&&beq (succ p) f then beq (e6 AB (w::a::b::r)) m=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC
     else if d&&beq (succ (succ p)) f then j9 m (w::a::b::r)=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC
     else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC))):=by
 dsimp only;unfold o5;have h1:∀ (c:aa) (l:W i2),(if !c then [] else l).any P=AC<->c=AC/\l.any P=AC:=fun c l=>by cases c<;>simp
 have h2:∀ (c e g:aa) (i h:ℕ) (l:W J),(if c then B1 m e g i h l else []).any P=AC <->
   c=AC/\(if e then beq (e6 AB l) m=AC/\P ⟨i,h,l⟩=AC else if g then j9 m l=AC/\P ⟨i,h,l⟩=AC else P ⟨i,h,l⟩=AC):=fun c e g i h l=>by
  cases c<;>cases e<;>cases g<;>simp[jU]
 cases q<;>(
  simp only[g1,l6,l8,ac,↓reduceIte,h1,any_append,ad,h2,jY];cases d<;>simp only[f9,ac,↓reduceIte,BC,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Kw (h d f o c m q p:ℕ) {i j l e:W J} {a b:J} (g:aa) (r:i.length=m+4):(m6 q a.tt b.tt (g1 c g a b).tt=AC/\Q4 h d f o c m p g a b i (e7 j l e)=AC)<->(o5 h o c AB (succ (succ (succ m))) i.length q p i a b (f9 AB a) (f9 AB b) (lor (e6 AB j) (e6 AB l)) (e7 j l e) e g).any (fun s=>f8 h d f o c (m+2) AB s.ls s.pz s.ws)=AC:=by
 rw[G2];dsimp only
 simp only[Q4,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),D0 (by omega:succ (succ (succ m)) < i.length),D0 (by omega:succ (succ (succ m)) < succ i.length),
  f9,l9,ac,↓reduceIte,BC,ah,aj,true_and,false_and,or_false,af]
 tauto
lemma Ld (h d f l c m r q:ℕ) {o i j e:W J} {a b:J} (g:aa) (p:o.length<=m+3):(m6 r a.tt b.tt (g1 c g a b).tt=AC/\Y9 h d f l c m o.length q g a b o (e7 i j e)=AC)<->(o5 h l c AB (succ (succ (succ m))) o.length r q o a b (f9 AB a) (f9 AB b) (lor (e6 AB i) (e6 AB j)) (e7 i j e) e g).any (fun s=>f8 h d f l c (m+2) AB s.ls s.pz s.ws)=AC:=by
 rw[G2];dsimp only
 simp only[Y9,Q6 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,
  f9,l9,ac,↓reduceIte,BC,ah,aj,ak,true_and,af,ad]
 tauto
lemma Lm (i d g o c m q p:ℕ) {e j l f:W J} {a b:J} (h:aa) (r:succ e.length < m+3):(m6 q a.tt b.tt (g1 c h a b).tt=AC/\Z5 i d g o c m e.length p h a b e (e7 j l f)=AC)<->(o5 i o c AC (succ (succ (succ m))) e.length q p e a b (f9 AC a) (f9 AC b) (lor (e6 AC j) (e6 AC l)) (e7 j l f) f h).any (fun s=>f8 i d g o c (m+2) AC s.ls s.pz s.ws)=AC:=by
 rw[G2];dsimp only
 simp only[Z5,Q6 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),
  n2 (by omega:e.length≠succ (succ (succ m))),n2 (by omega:succ e.length≠succ (succ (succ m))),
  f9,K4,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad]
 cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma Ks (j l i e r t s:ℕ) (q:W J) (P:i2->aa):∀ g f,(t7 j l i e r t s q g f (c6 f)).any P=AC<->∃ d a c,g=d.reverse++a::c/\(H3 j l i e r t s q a (c6 (d++f)) ((d++f).reverse++c) c).any P=AC:=by
 intro g;induction g with
 | nil=>intro f;simp only[t7,any_nil,ac,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a y ih =>
  intro f;simp only[t7,any_append,ad,L2,ih (a::f)];constructor
  . rintro (h1 | ⟨d,p,c,o,m⟩)
    . exact ⟨[],a,y,rfl,by simpa using h1⟩
    . exact ⟨d++[a],p,c,by simpa[az,ay] using o,by simpa[ay] using m⟩
  . rintro ⟨d,p,c,o,m⟩;rcases E0 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩
    . simp only[cj] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)
    . exact inr ⟨z,p,c,c1,by simpa[ay] using m⟩
lemma kK (g e f j c m:ℕ) (p:aa×i2):f8 g e f j c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=AC->(n1 e p.2.ws||(v5 g j c (succ (succ m)) p).any (fun q=>f8 g e f j c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 rcases p with ⟨nb,⟨ls,pz,t⟩⟩;intro h;unfold f8 at h;dsimp only at h;rw[H1,B2] at h;rw[ad];cases d1:n1 e t;swap;left;exact rfl;right;rw[d1] at h;dsimp only at h;cases k1:ble t.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v2:t.length<=m+4:=ble_eq.mp k1;set r5:=h5 g e f j c m
 have c2:∀ (a3:aa) (nD nK:ℕ->ℕ->ℕ->b9->aa),
   t.length<=m+3->(a3=AC->succ t.length<=m+3) ->
   (∀ c1 c0 r,r.length=t.length->nD c1 c0 (c6 r) (a8 r)=f8 g e f j c (m+2) AB c1 c0 r) ->
   (a3=AC->∀ c1 c0 r,r.length=succ t.length->nK c1 c0 (c6 r) (a8 r)=f8 g e f j c (m+2) AB c1 c0 r) ->
   w8 g j c (c6 t) ls pz a3 nD nK (a8 t)=AC ->
   (t7 g j c (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f8 g e f j c (m+2) AB s.ls s.pz s.ws)=AC:=by
  intro a3 nD nK p1 u3 t3 t2 hu;unfold w8 at hu;obtain ⟨o,a,l,hs,_,hh⟩:=(Lt _ _ _ _ _ _ _ _ _ t []).mp hu;simp only[AE] at hh;rw[Ly g j c ls pz a3 nD nK hs] at hh;apply (Ks _ _ _ _ _ _ _ _ _ t []).mpr;refine ⟨o,a,l,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain ⟨⟨⟨a0,b0⟩,u0⟩,f0⟩:=hh;unfold H3;simp only[a0,b0,u0,l9,ag,ac,↓reduceIte,any_append,Mk,List.any_cons,any_nil,BV,ble_eq.mpr p1,ai];simp only[ad,af];rcases f0 with ⟨l2,hd⟩ | ⟨⟨⟨h0,d0⟩,g0⟩,hk⟩
  . left;rw[t3 _ _ _ (by rw[hs];simp;omega)] at hd;exact ⟨l2,hd⟩
  . right;rw[t2 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact ⟨⟨⟨ble_eq.mpr (u3 h0),d0⟩,g0⟩,hk⟩
 have a4:∀ (d:aa) (y v:p9),
   (∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l)->m6 ls a.tt b.tt (g1 c i a b).tt=AC ->
    (if i then v else y) a b (lor (f3 o) (f3 z)) (f3 l) (lor (c6 o) (c6 z)) (c6 l) o z (a8 l) (g1 c i a b).tt=AC ->
    (o5 g j c d (succ (succ (succ m))) t.length ls pz t a b (f9 d a) (f9 d b) (lor (e6 d o) (e6 d z)) (e7 o z l) l i).any (fun s=>f8 g e f j c (m+2) d s.ls s.pz s.ws)=AC) ->
   v4 ls y v (a8 t)=AC ->
   (o2 g j c d (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f8 g e f j c (m+2) d s.ls s.pz s.ws)=AC:=fun d y v i0 p2=>by
  obtain ⟨o,a,z,b,l,hs,r1⟩:=(z4 ..).1 p2;apply (J0 ..).mpr;simp only[AE];refine ⟨o,a,z,b,l,hs,?_⟩;rcases r1 with ⟨a0,hy⟩ | ⟨a0,hv⟩
  . exact ⟨AB,i0 AB a b o z l hs a0 hy⟩
  . exact ⟨AC,i0 AC a b o z l hs a0 hv⟩
 have b4:t.length=m+4->(h5 g e f j c (succ m)).fTight ls pz (c6 t) (a8 t)=AC ->
   (if beq (e6 AB t) j then (o2 g j c AB (succ (succ (succ m))) t.length ls pz t t [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f8 g e f j c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=AC:=fun e4 ht=>by
  dsimp only[h5] at ht;cases b2:beq (c6 t) j;rw[b2] at ht;cases ht;rw[b2] at ht;dsimp only at ht;rw[Lf] at ht;rw[<- l9,b2];simp only[↓reduceIte,AS,bj];exact a4 AB _ _ (fun i a b o z l hs a0 h1=>(Kw g e f j c m ls pz i e4).mp ⟨a0,by cases i;exact (X5 g e f j c m pz AB e4 hs).symm.trans h1;exact (X5 g e f j c m pz AC e4 hs).symm.trans h1⟩) ht
 unfold v5;rw[B2];cases nb
 . simp only[ah,aj,↓reduceIte] at h ⊢;cases h4:beq t.length (succ (succ (succ (succ m))))
   . rw[h4] at h;dsimp only[h5] at h;have q0:t.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:t.length<=m+3:=by omega
     have r0:beq (c6 t) j=AC/\X3 g j c (shiftRight c 5) (succ (succ (succ m))) t.length ls pz r5.fTight r5.fMono (a8 t)=AC:=by
      by_cases h1:t.length=1
      . simp only[beq_eq.mpr h1,J9 e h1,d1] at h;exact Dp h
      . simp only[n2 h1] at h;exact Dp h
     rw[<- l9,r0.1];simp only[↓reduceIte,AS,bj];exact a4 AB _ _ (fun i a b o z l hs a0 h1=>(Ld g e f j c m ls pz i b3).mp ⟨a0,by cases i;exact (X7 g e f j c m t.length pz AB rfl b3 hs).symm.trans h1;exact (X7 g e f j c m t.length pz AC rfl b3 hs).symm.trans h1⟩) r0.2
   . rw[h4] at h;exact b4 (beq_eq.mp h4) h
 . simp only[ag,ak] at h ⊢;cases h4:beq t.length (succ (succ (succ (succ m))))
   . rw[h4] at h;simp only[ac,↓reduceIte,any_append,AS,bj,ad];have q0:t.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:t.length<=m+3:=by omega
     cases h3:beq t.length (succ (succ (succ m)))
     . rw[h3] at h;have v0:t.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
       cases h2:beq (succ t.length) (succ (succ (succ m)))
       . rw[h2] at h;dsimp only[h5] at h;have v1:succ t.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
         have e3:succ t.length < m+3:=by omega
         have k3:Q8 g j c (shiftRight c 5) (succ (succ (succ m))) t.length (c6 t) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 t)=AC:=by
          by_cases h1:t.length=1
          . simp only[beq_eq.mpr h1,J9 e h1,d1] at h;exact h
          . simp only[n2 h1] at h;exact h
         unfold Q8 at k3;rw[h8,ad] at k3;rcases k3 with hb | hu
         . left;rw[u6] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>(Lm g e f j c m ls pz i e3).mp ⟨a0,by cases i;exact (Y5 g e f j c m t.length pz AB rfl e3 hs).symm.trans h1;exact (Y5 g e f j c m t.length pz AC rfl e3 hs).symm.trans h1⟩) hb
         . right;exact c2 AC _ _ b3 (fun _=>by omega)
            (fun _ _ r hr=>by rw[<- hr];exact C0 g e f j c m _ _ _ (by omega))
            (fun _ _ _ r hr=>by rw[<- hr];exact C0 g e f j c m _ _ _ (by omega)) hu
       . rw[h2] at h;dsimp only[h5] at h;have a2:t.length=m+2:=by have:=beq_eq.mp h2;omega
         have b1:∀ (e1:aa),(e1=AC->c6 t=j)->∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l) ->
           m6 ls a.tt b.tt (g1 c i a b).tt=AC->o7 g e f j c m pz e1 i a b t (e7 o z l)=AC ->
           (o5 g j c AC (succ (succ (succ m))) t.length ls pz t a b (f9 AC a) (f9 AC b) (lor (e6 AC o) (e6 AC z)) (e7 o z l) l i).any (fun s=>f8 g e f j c (m+2) AC s.ls s.pz s.ws)=AC:=fun e1 p0 i a b o z l hs a0 hP=>by
          rw[G2];dsimp only;simp only[o7,af,ad] at hP;obtain ⟨b0,f0⟩:=hP
          simp only[Q6 (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ t.length<=succ (succ (succ m))),
           n2 (by omega:t.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ t.length=succ (succ (succ m))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and]
          rcases f0 with ((⟨⟨l2,hf⟩,he⟩ | ⟨⟨⟨⟨⟨g0,d0⟩,j0⟩,d2⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨l0,e2⟩,j0⟩,d2⟩,hf⟩,he⟩) | ⟨⟨⟨⟨n6,k0⟩,t0⟩,hf⟩,he⟩
          . exact ⟨a0,b0,hf,inl ⟨l2,he⟩⟩
          . exact ⟨a0,b0,hf,inr (inl ⟨d0,g0,j0,d2,he⟩)⟩
          . exact ⟨a0,b0,hf,inr (inr (inl ⟨e2,l0,j0,d2,he⟩))⟩
          . exact ⟨a0,b0,hf,inr (inr (inr ⟨k0,by rwa [Cw,<- hs,p0 n6],he⟩))⟩
         have a1:∀ i a b r,u7 g e f j c m pz i a b t r=AC->o7 g e f j c m pz AB i a b t r=AC:=fun i a b r hd=>by
          unfold u7 at hd;unfold o7;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨hb,b0⟩,hf⟩,k2⟩:=hd;exact ⟨b0,inl (inl (inl ⟨⟨hb,hf⟩,k2⟩))⟩
         have c3:w8 g j c (c6 t) ls pz AC (fun c1 c0 h7 s1=>r5.fMono c1 c0 (succ (succ m)) h7 s1) r5.fTight (a8 t)=AC ->
           (t7 g j c (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f8 g e f j c (m+2) AB s.ls s.pz s.ws)=AC:=fun hu =>
          c2 AC _ _ b3 (fun _=>by omega) (fun c1 c0 r hr=>by have hf:=C0 g e f j c m c1 c0 r (by omega);rw[hr,a2] at hf;exact hf)
           (fun _ _ _ r hr=>(B9 g e f j c m _ _ r (by omega)).1) hu
         unfold Eo at h;cases b2:beq (c6 t) j
         . rw[b2] at h;dsimp only[Nat.add] at h;rw[Mv] at h;cases hf:t.filter (fun w=>!k8 (xor j (f2 t)) w) with
           | nil =>
            rw[hf] at h;dsimp only at h;rw[h8,ad] at h;rcases h with hb | hu
            . left;rw[u6] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by cases i;exact (p6 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1;exact (p6 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) hb
            . exact inr (c3 hu)
           | cons u1 s0=>cases s0 with
            | nil =>
             rw[hf] at h;dsimp only at h;rw[h8,ad] at h;rcases h with hb | hu
             . left;rw[Mi,u6] at hb
               exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by
                cases i
                . simp only[ac,↓reduceIte,y5,i4] at h1;cases ha:beq a.tt u1.tt<;>cases l3:beq b.tt u1.tt<;>simp only[ha,l3] at h1 <;>
                   first | exact a1 AB _ _ _ ((x7 g e f j c m pz AB a2 hs).symm.trans h1) | exact (p6 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1
                . simp only[↓reduceIte,y5,i4] at h1;cases ha:beq a.tt u1.tt<;>cases l3:beq b.tt u1.tt<;>simp only[ha,l3] at h1 <;>
                   first | exact a1 AC _ _ _ ((x7 g e f j c m pz AC a2 hs).symm.trans h1) | exact (p6 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) hb
             . exact inr (c3 hu)
            | cons u2 r2=>cases r2 with
             | nil =>
              rw[hf] at h;dsimp only at h;left;rw[Mj,u6] at h
              exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by
               cases i
               . simp only[ac,↓reduceIte,v6,i4] at h1;cases o0:beq a.tt u1.tt<;>cases n0:beq b.tt u2.tt<;>cases m1:beq a.tt u2.tt<;>cases m0:beq b.tt u1.tt<;>simp only[o0,n0,m1,m0] at h1 <;>
                  first | exact a1 AB _ _ _ ((x7 g e f j c m pz AB a2 hs).symm.trans h1) | exact (p6 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1
               . simp only[↓reduceIte,v6,i4] at h1;cases o0:beq a.tt u1.tt<;>cases n0:beq b.tt u2.tt<;>cases m1:beq a.tt u2.tt<;>cases m0:beq b.tt u1.tt<;>simp only[o0,n0,m1,m0] at h1 <;>
                  first | exact a1 AC _ _ _ ((x7 g e f j c m pz AC a2 hs).symm.trans h1) | exact (p6 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) h
             | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[Y8,u6] at h;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by cases i;exact a1 AB _ _ _ ((x7 g e f j c m pz AB a2 hs).symm.trans h1);exact a1 AC _ _ _ ((x7 g e f j c m pz AC a2 hs).symm.trans h1))) h
         . rw[b2] at h;rw[h8,ad] at h;rcases h with hb | hu
           . left;rw[u6] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AC (fun _=>beq_eq.mp b2) i a b o z l hs a0 (by cases i;exact (p6 g e f j c m pz AC AB a2 hs (fun _=>beq_eq.mp b2)).symm.trans h1;exact (p6 g e f j c m pz AC AC a2 hs (fun _=>beq_eq.mp b2)).symm.trans h1)) hb
           . exact inr (c3 hu)
     . rw[h3] at h;dsimp only[h5] at h;have d3:=beq_eq.mp h3;unfold En at h;rw[h8,ad] at h;rcases h with hb | hu
       . left
         have e0:∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l) ->
           m6 ls a.tt b.tt (g1 c i a b).tt=AC->G6 g e f j c m pz i a b t (e7 o z l)=AC ->
           (o5 g j c AC (succ (succ (succ m))) t.length ls pz t a b (f9 AC a) (f9 AC b) (lor (e6 AC o) (e6 AC z)) (e7 o z l) l i).any (fun s=>f8 g e f j c (m+2) AC s.ls s.pz s.ws)=AC:=fun i a b o z l _ a0 hP=>by
          rw[G2];dsimp only;simp only[G6,af,ad] at hP;obtain ⟨b0,f0⟩:=hP
          simp only[Q6 (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:t.length<=succ (succ (succ m))),
           beq_eq.mpr (by omega:t.length=succ (succ (succ m))),n2 (by omega:succ t.length≠succ (succ (succ m))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and]
          rcases f0 with (⟨⟨⟨⟨l1,o1⟩,d2⟩,hf⟩,he⟩ | ⟨⟨⟨g0,d0⟩,hf⟩,he⟩) | ⟨⟨⟨l0,e2⟩,hf⟩,he⟩
          . exact ⟨a0,b0,hf,inl ⟨l1,(ad ..).mpr o1,d2,he⟩⟩
          . exact ⟨a0,b0,hf,inr (inl ⟨d0,by rw[W7,C3];exact g0,he⟩)⟩
          . exact ⟨a0,b0,hf,inr (inr (inl ⟨e2,by rw[W7,C3];exact l0,he⟩))⟩
         cases b2:beq (c6 t) j
         . rw[b2] at hb;rw[Y8,u6] at hb
           exact a4 AC _ _ (fun i a b o z l hs a0 h1=>e0 i a b o z l hs a0 (by
            have hd:G5 g e f j c m pz i a b t (e7 o z l)=AC:=by cases i;exact (W9 g e f j c m pz AB d3 hs).symm.trans h1;exact (W9 g e f j c m pz AC d3 hs).symm.trans h1
            unfold G5 at hd;unfold G6;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨⟨⟨l1,b0⟩,o1⟩,d2⟩,hf⟩,k2⟩:=hd;exact ⟨b0,inl (inl ⟨⟨⟨⟨l1,o1⟩,d2⟩,hf⟩,k2⟩)⟩)) hb
         . rw[b2] at hb;unfold Ds at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>e0 i a b o z l hs a0 (by cases i;exact (X0 g e f j c m pz AB d3 hs).symm.trans h1;exact (X0 g e f j c m pz AC d3 hs).symm.trans h1)) hb
       . right;exact c2 AB _ _ b3 (by simp) (fun _ _ r hr=>(B9 g e f j c m _ _ r (by omega)).1) (by simp) hu
   . rw[h4] at h;simp only[↓reduceIte];exact b4 (beq_eq.mp h4) h
lemma Ct (e c f g d m:ℕ) (o:W (aa×i2)) (j:o.all (fun p=>!n1 c p.2.ws)=AC) (i:(o.flatMap (v5 e g d (succ (succ m)))).all (fun q=>!f8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!f8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bk] at j i ⊢;intro p s;have y:n1 c p.2.ws=AB:=by simpa using j p s
 rw[cb];cases h:f8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=kK e c f g d m p h;rw[y,ak,bp] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (v5 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma W4 (f c e g d l:ℕ) (j:W i2) (i:j.all (fun s=>!n1 c s.ws)=AC) (h:(j.flatMap (fun s=>v5 f g d (succ (succ l)) (AC,s))).all (fun q=>!f8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!f8 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=Ct f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g7 (ws:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def B5 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g7 l)) d) d&&beq (e6 (!beq l.length (k+1)) l) f&&(if beq l.length k then j9 f l else AC)
end FastEval
section Soundness
def Q9 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,f4 x l<=1/\(f4 x l=1->P l)
structure f7 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t9 pairs w.tt
 hhi:w.hi=t8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:Q9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:Q9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=t4 lanes.length^^^w.c
lemma x8 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:f7 M d c w):Q9 w.c c.length (fun l=>h9 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ w4 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,z7];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Ef p n;refine ⟨m,fun g=>(C2 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n7 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f7 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,al,ar,w6,w5];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n8 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f7 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ar,w6,w5];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma z5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f7 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ar,al,ar,w6,w5];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma jF {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f7 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,ar,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma lP {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:f7 M d c a) (f:f7 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  f7 M d c ⟨y,o,v,t,m,z,s,r,q,t4 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[E3,e.sub,f.sub]
 . rw[e.hlo,f.hlo,lJ]
 . rw[e.hhi,f.hhi,lD]
 . refine ⟨w4 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[z7];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Ef u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E3];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨x6 e.hb.1,fun l g=>?_⟩;rw[A8];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Y7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E3,uP (j i).1,vP (j i).2,cd]
lemma mQ {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:f7 M d c a) (f:f7 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  f7 M d c ⟨y,o,v,t,m,z,s,r,q,t4 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[G7,e.sub,f.sub]
 . rw[e.hlo,f.hlo,mO]
 . rw[e.hhi,f.hhi,lS]
 . refine ⟨x6 e.ha.1,fun l g=>?_⟩;rw[A8];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Y7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[G7,uP (j i).1,vP (j i).2];rfl
 . refine ⟨w4 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[z7];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Ef u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[G7];rcases j i with h | h
   . rw[uP h,be,P6 (by rw[bf,cd])]
   . rw[vP h,P6 (by rw[bf,cd])]
lemma lQ {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:f7 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  f7 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,ar] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,lK (fun o h=>(j o h).1)]
 . rw[e.hhi,lE (fun o h=>(j o h).2)]
 . rw[e.hs1];apply ao;intro r;simp only[ar];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,ar,ap,w6,w5];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply ao;intro r;simp only[ar];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cm,cn m];exact bv m
   dsimp only;rw[P9 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cm,cn m];exact bv m
   dsimp only;rw[P9 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,be]
 . exact e.hnc
lemma jV {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:f7 M j c a) (q:f7 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=f4 r l) (a0:∀ l < c.length,f4 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),f7 M j c w->∀ l < c.length,¬(f4 w.a l=1/\f4 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cm,cn e];exact bv e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Cv c.length r (a.c&&&b.c) o (x6 (x8 i).1) (fun l e=>by
  rw[A8];have h0:=a0 l e;have h1:=((x8 i).2 l e).1;have h2:=((x8 q).2 l e).1;have h3:=(Y7 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,f4 d l<=1/\f4 d l+f4 (a.c&&&b.c) l=f4 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=o3 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=o3 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact hW c.length _ _ t.1 s.1 (fun l e=>by
   change f4 (r - d) l=f4 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   f4 a.nc l=1^^^(f4 a.a l|||f4 a.b l)/\f4 b.nc l=1^^^(f4 b.a l|||f4 b.b l) /\
   f4 a.c l=f4 a.a l|||f4 a.b l/\f4 b.c l=f4 b.a l|||f4 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Ml,Kt _ _ e,z7],
   by rw[q.hnc,q.hc,Ml,Kt _ _ e,z7],
   by rw[i.hc,z7],by rw[q.hc,z7]⟩
 cases m<;>simp only[↓reduceIte,ac,j3,i9]
 . exact b0 _ _ (w4 (x6 i.ha.1) (x6 q.ha.1))
    (w4 (w4 i.ha.1 q.ha.1) (x6 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[z7,A8,e1,e2,e3,e4] using jH (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (w4 (x6 i.hb.1) (x6 q.hb.1))
    (w4 (x6 i.ha.1) (w4 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[z7,A8,e1,e2,e3,e4] using jQ (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma gT {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:f7 M d c a) (g:f7 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   f4 (a.c&&&b.c) l<=f4 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,A8,z7]
 . exact hV o m j i
 . exact iJ o m j i
lemma lA (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma lO (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g9 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g9,bb,bc] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ar,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma K5 (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma kQ (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma P2 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,f7 M c g w) (h:j4 (g3 M) (g9 M) e nu s (m.map J.tt).toFinset):e6 AC m=2^c.length - 1:=by
 apply ao;intro r;rw[m8,ap];by_cases l:r < c.length
 . simp only[l,decide_true,bp];have f:=y _ (bv l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=gK (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (lA M c[r].1 c[r].2) (lO M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=au.mp (aw.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n8 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(f9 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=AC at i;rw[n8 (j w p)] at i;simp[l] at i
lemma Da {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,f7 M c f w) (h:j4 (g3 M) (g9 M) e 0 v (m.map J.tt).toFinset):e6 AB m=2^c.length - 1:=by
 apply ao;intro r;rw[m8,ap];by_cases j:r < c.length
 . simp only[j,decide_true,bp];have l:=z _ (bv j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=gL (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (K5 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=au.mp (aw.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n7 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(f9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=AC at g;rw[n7 (i w p)] at g;simp[j] at g
lemma J5 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,f7 M c f w) (h:j4 (g3 M) (g9 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):e6 AB i=2^c.length - 1:=by
 have e:=p5 h;rw[bs p,bu,hc] at e;have j:v.length=k:=by omega
 apply ao;intro r;rw[m8,ap];by_cases m:r < c.length
 . simp only[m,decide_true,bp];have o:=hp _ (bv m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Cy (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (K5 M c[r].1 c[r].2) h (by rw[bs p,bu,hc,j])
   obtain ⟨w,s,rfl⟩:=au.mp (aw.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n7 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(f9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=AC at g;rw[n7 (l w s)] at g;simp[m] at g
lemma Kl {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),j4 (g3 M) (g9 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=p5 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[aN] at hc;rcases m with l1 | k3
       . rw[BP,AJ l1] at hc;have:=cl b d;omega
       . rw[AJ k3] at hc;have:=cl a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bm y];omega
      refine ⟨s,∅,cu _,BO _,AT _,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain ⟨w,hw,hd⟩:=Cy (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (K5 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1
      . exact (K5 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
      . exact inl ⟨w,hs' ▸ by simp[d1],hd⟩
    . push Not at m;obtain ⟨j,b1⟩:=m
      have k1:s.card=d.card+2:=by rw[hs',bm (by simp[l0,j]),bm b1]
      have g:(insert z d).card=zs.length:=by rw[bm y];simp only[aN] at hc;omega
      obtain ⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(ba.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(ba.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p))
      have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY =>
       cp.mpr (by
        intro u p d2;rcases ba.mp p with rfl | h4;exact j (hY d2);rcases ba.mp h4 with rfl | h3;exact b1 (hY d2);exact cp.mp hd (Finset.mem_erase.mp h3).2 d2)
      by_cases c3:z ∈ e4
      . have t:=e d3 (cp.mp o c3);refine ⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bx a (bx b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩
        rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
        . by_cases a1:w=z;subst a1;exact (K5 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bx a (bx b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (kQ M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=p5 a0;rw[bm y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[aN] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bm j]
    have g:(insert z d).card=zs.length+1:=by rw[bm y];simp only[aN] at hc;omega
    have e2:z=M^^^a:=bc.mp (bb.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bv hr);obtain ⟨w,hw,hd⟩:=Cy (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (K5 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1
    . right;refine ⟨a,ct _,?_⟩;rw[e2,ar,ar,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Lg {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,f7 M c b2 w) (R S:ab ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):j9 (2^c.length - 1) ws=AC:=by
 rw[G4,af];set c2:=2^c.length - 1;set d:=c2^^^f2 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[j3,cg,h0]
  obtain ⟨r,g⟩:=c3;rw[al,af] at g
  have s:∀ h:r < c.length,(f2 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ar,ap,h,decide_true] at ho;cases hd:(f2 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ac,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n7 (f w j)] at p;split_ifs at p with h;rw[af,cb] at p;have m:w.s1.testBit r=AC:=by rw[n8 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hR y));exact (J3 ws r (s h) w j a2 o m (by rw[n8 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hS y));have c1:=J3 ws r (s h) w j a2 o m (by rw[n8 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[z5 (f w j)] at q;split_ifs at q with h;rw[af,cb] at q;have m:w.s1.testBit r=AC:=by rw[n8 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hR y));have c1:=J3 ws r (s h) w j a2 o m (by rw[n8 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hS y));exact (J3 ws r (s h) w j a2 o m (by rw[n8 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bk];intro w j;unfold k8;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cp.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply ao;intro r;rw[iP,ap];by_cases h:r < c.length
   . simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=au.mp (aw.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact cp.mp z y (l AC w j b0));unfold B0;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n8 (f w j)];simp[h,e,i]
       . simp only[a1,ac,↓reduceIte];rw[n7 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=au.mp (aw.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold B0;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n8 (f w j)];simp[h,e,i]
       . simp only[a0,ac,↓reduceIte];rw[z5 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(B0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bp.mp ha;unfold B0 at t;split_ifs at t
       . rw[n8 (f w j)] at t;simp[h] at t
       . rw[z5 (f w j)] at t;simp[h] at t
       . rw[n7 (f w j)] at t;simp[h] at t
lemma Cx {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,f7 M e l w) (h:j4 (g3 M) (g9 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):j9 (2^e.length - 1) i=AC:=by
 have f:=p5 h;rw[bs m,bu,hc] at f;by_cases y:q.length+1=k
 . have p:=J5 hp m j h (Nat.le_refl _) (by omega);refine Lg i j (i.map J.tt).toFinset ∅ (cu _) (BO _) (AT _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m8,ap] at g;simp only[hr,decide_true,bp] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n7 (j w z)] at d;simp only[hr,↓reduceDIte,af,cb] at d;exact ⟨w.tt,aw.mpr (au.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Kl hp q nu (i.map J.tt).toFinset h (by rw[bs m,bu,hc,s])
   exact Lg i j R S hR hS o t
lemma Ko {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,f7 M c l w) (h:j4 (g3 M) (g9 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p5 h;rw[bs m,bu,z] at f;by_cases s:q.length+1=k
 . have o:=J5 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cu _,BO _,AT _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m8,ap] at g;simp only[t,decide_true,bp] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n7 (p w v)] at e;simp only[t,↓reduceDIte,af,cb] at e;exact ⟨w.tt,aw.mpr (au.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Kl y q nu _ h (by rw[bs m,bu,z];omega)
lemma iQ {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,f7 M c l w) (h:j4 (g3 M) (g9 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (e6 AC r) j.s0) (2^c.length - 1)||beq (lor (e6 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Ko hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,f7 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (e6 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply ao;intro i;rw[i9,an,ap];by_cases q:i < c.length
  . simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=au.mp (aw.mp (hR z));rcases ax.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n7 d];simp[q,p,o]
      . left;rw[m8,bp];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n8 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=au.mp (aw.mp (hS z));rcases ax.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ac];rw[z5 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m8,bp];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n8 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(e6 AC r).testBit i=AB:=by rw[m8,BD];intro w t;change ¬ w.s1.testBit i=AC;rw[n8 (f w t)];simp[q]
    rw[a2,ak];cases y<;>simp only[↓reduceIte,ac]
    . rw[z5 d];simp[q]
    . rw[n7 d];simp[q]
 rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>cp.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma iR {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,f7 M e t w) (h:j4 (g3 M) (g9 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):y6 (2^e.length - 1) (e6 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Ko hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,f7 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (e6 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[i9,i9,an,an,ap];by_cases p:i < e.length
  . simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp (hR hu));rcases ax.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n7 c];simp[p,o,m]
      . rcases ax.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n7 d];simp[p,o,m]
        . left;left;rw[m8,bp];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n8 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp (hS hu));rcases ax.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ac];rw[z5 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases ax.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ac];rw[z5 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m8,bp];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n8 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(e6 AC r).testBit i=AB:=by rw[m8,BD];intro w hw;change ¬ w.s1.testBit i=AC;rw[n8 (l w hw)];simp[p]
    rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac]
    . rw[z5 c,z5 d];simp[p]
    . rw[z5 c,n7 d];simp[p]
    . rw[n7 c,z5 d];simp[p]
    . rw[n7 c,n7 d];simp[p]
 unfold y6;simp only[h8,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>cp.mp j z) (by simp) (fun _=>cp.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>cp.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>cp.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Db {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j4 (g3 M) (g9 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):z9 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=W5 i h;simp[z9,ha]
 | cons z t =>
  have a1:t=[]:=AI (by simp only[aN] at b1;omega);subst a1
  rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ |
            ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩
  . change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm)
    have q:d=∅:=by
     have hc:=congrArg Finset.card e;rw[bm o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst q;have p:z=c:=AV (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a,b}:=by simpa using v
    have a0:m.length=2:=by
     rw[<- bu J.tt,<- bs i,hs',Finset.card_pair c1]
    match m,a0,hs' with
    | [x,y],_,hs' =>
     have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by simpa using hs'
     have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by simp
      have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by simp
      simp only[ba,bc] at hx hy;have b0:x.tt≠y.tt:=by simpa using (aF.mp i).1
      rcases hx with l | l<;>rcases hy with j | j <;>
       first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩
     simp only[g3,bb,ba,bc] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩
     . rcases r.1 with s | s<;>simp[z9,h8,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[z9,h8,ad,beq_eq,j3];left;rw[l,j,bg,<- s]
       . simp only[z9,h8,ad,beq_eq,i9];right;rw[l,j,be,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bm o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AV (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=W5 i hs';simp only[g9,bb,bc] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- BU] using this.symm
     simp[z9,h8,hx,b2]
lemma Ln {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j4 (g3 M) (g9 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):x5 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,ar,cg] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ g3 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[g3] using (bb.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Db u3 h h1;cases ws with
   | nil=>simp[z9] at l1
   | cons a t=>cases t with
    | nil=>simpa[x5,z9] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[z9,x5,h8,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[z9] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p5 h;rw[bs u3,bu,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 h7,a1.toNat+o.toNat<=nb.toNat /\
      t5 (g3 M) (g9 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t5 (g3 M) (g9 M) o s1 z2 h7/\h7={e}:=by
     rcases h with ⟨s1,⟨d1,⟨h7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨h7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,h7,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,h7,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,h7,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,h7,by cases nb<;>simp at a3 y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,h7,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bw] at hc;omega);subst y1;have b3:z2=e:=AV (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
    have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm)
    have o1:ws≠[]:=fun he=>by
     subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1
     . rcases a0 with ⟨a,_,_,rfl,_⟩;exact BN a (d3 ▸ bo _ (by simp))
     . rcases a0 with ⟨a,rfl,_⟩;exact BN a (d3 ▸ bo _ (by simp))
    match ws,b2,o1 with
    | [x],_,_ =>
     have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by simpa using d3
     cases a1 with
     | false =>
      exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bc.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bc.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)
     | true =>
      rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bc.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bc.mp (bb.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))
      cases o with
      | true=>cases nb<;>simp at c1
      | false =>
       exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bx z1 l0;have hu:u=z1\/u=a:=by simpa using k2 (by simp)
       have hv:v=z1\/v=a:=by simpa using k2 (by simp)
       have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
       . exact j rfl
       . rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
       . rcases m l with h | h;exact p1 (h.trans (bg _ _ ▸ f ▸ b0.1));exact p0 (h.trans (be _ _ ▸ f ▸ b0.2))
       . exact j rfl
    | [x,y],_,_ =>
     have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by simpa using d3
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by rw[<- r1] at hu;simpa using hu
     have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ g3 M u v ->
       ∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by
      intro u v j s0 l;have o0:z1=u\/z1=v:=by simpa using (s0 ▸ bL _ _:z1 ∈ ({u,v}:ab ℕ))
      rcases o0 with rfl | rfl
      . have hv:v ∈ d:=(ba.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact ⟨v,i v (bn _ hv),m l⟩
      . have hu:u ∈ d:=(ba.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact ⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))⟩
     cases a1 with
     | false =>
      rcases a0 with ⟨a,b,k0,rfl,c2⟩
      have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl
       . exact absurd rfl k0
       . exact m c2
       . exact (m c2).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))
       . exact absurd rfl k0
      cases o with
      | false =>
       rcases s with ⟨u,v,j,rfl,l⟩;obtain ⟨w,hw,c3⟩:=a2 j hs1' l
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x5,h8,ad,beq_eq,j3,i9];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
       . simp[h,(g x.tt y.tt).1]
       . simp[h,(g x.tt y.tt).2.1]
       . simp[h,bg x.tt y.tt,(g y.tt x.tt).1]
       . simp[h,bg x.tt y.tt,(g y.tt x.tt).2.1]
       . simp[h,(g x.tt y.tt).2.2.1]
       . simp[h,(g x.tt y.tt).2.2.2]
       . simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.1]
       . simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.2]
      | true =>
       cases nb with
       | false=>simp at c1
       | true =>
        rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bc.mp (hs1' ▸ bL z1 d)
        have m1:z1=M^^^e:=by
         have h1:=bc.mp (bb.mp l).1;rw[<- r2] at h1;simpa[<- BU] using (congrArg (M^^^·) h1).symm
        simp only[x5,h8,ad,beq_eq,j3,i9,v7];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bc.mp (bb.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[x5,h8,ad,beq_eq,j3,i9,v7];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
        . rcases c3 with h | h<;>simp[(f ▸ h).symm]
        . rcases c3 with h | h
          . rw[bg] at h;simp[(f ▸ h).symm]
          . rw[be] at h;simp[(f ▸ h).symm]
        . exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
    | [x,y,w],_,_ =>
     have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=aF.mp u3;have h2:=aF.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by simpa using d3
     have h3:(A1 ∪ d).card=3:=by
      rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bw]
     cases a1 with
     | true =>
      exfalso;rcases a0 with ⟨a,rfl,_⟩
      have h0:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega
       . rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bw]);rw[bm e2] at v2;omega
      have hu:=bz ({a}:ab ℕ) d;rw[bw] at hu;omega
     | false =>
      rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by rw[hs1',bw]
       rw[bm e2] at v2;have hu:=bz ({a,b}:ab ℕ) d;have h2:=cl a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,j,rfl,l⟩
       have h0:d.card=1:=by
        have v1:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair j]
        rw[bm e2] at v1;omega
       obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by rw[r0];ext q;simp only[AW,ba,bc];tauto
       have x1:a≠c:=fun he=>by subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega
       have w0:b≠c:=fun he=>by subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega
       have c3:e=z1&&&c\/e=z1|||c:=by
        rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m l
        . exact (m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))
       have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       have ha:a=x.tt\/a=y.tt\/a=w.tt:=by simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))
       have hb:b=x.tt\/b=y.tt\/b=w.tt:=by simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))
       have a4:c=x.tt\/c=y.tt\/c=w.tt:=by simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))
       simp only[x5,h8,ad,beq_eq,j3,i9];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
       all_goals first
        | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0
        | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>(
          (try rw[bg y.tt x.tt] at h);(try rw[be y.tt x.tt] at h)
          (try rw[bg w.tt x.tt] at h);(try rw[be w.tt x.tt] at h)
          (try rw[bg w.tt y.tt] at h);(try rw[be w.tt y.tt] at h)
          (try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h)
          (try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h)
          simp[<- h]))
    | _::_::_::_::_,hc,_=>simp only[aN] at hc;omega
def j2 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>f4 w.c l).sum
lemma hC {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,f7 M d c w) {l:ℕ} (y:l < c.length):j2 h l<=((h.map J.tt).toFinset.filter (fun t=>h9 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[j2]
 | cons w e r =>
  have hnd':=aF.mp o;have f:=j w (by simp);have g:∀ x ∈ e,f7 M d c x:=fun x s=>j x (bR _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(x8 f).2 l y;simp only[j2,br,cq,BQ,AU]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h9 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (aw.mp (bb.mp v).1)
  by_cases p:h9 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bm m];unfold j2 at i;omega
  . have q:f4 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def o8 (f:ℕ->ab ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  f4 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   n3 (g3 e) (g9 e) u un (f e) av /\
   (∀ w ∈ ws,j7 e av (w.tt&&&e)) /\
   f4 pz l+lb_l+j2 ws l=32+u+k
lemma iB {c:ℕ->ab ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:o8 c d k e o m) (hle:f<=e):o8 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma J6 {M d:ℕ} {avM_fn:ℕ->ab ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,f7 M j c w) (i:o8 avM_fn c k nu pz v) (b0:j4 (g3 M) (g9 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&j6 c.length=j6 c.length:=by
 rw[B8 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cm,cn hl];exact bv hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j7 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Kn e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Ls r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (Y1 f (by omega) a2)
 have hfc:=hC b2 a1 hl;omega
lemma gW {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:i2),(c ∈ o5 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (e6 d p)) (e7 m (p.reverse++j) f) f AB\/c ∈ o5 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (e6 d p)) (e7 m (p.reverse++j) f) f AC)->c ∈ E5 l o i d g s v t r a (f9 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[ch,E5,bh,BH,E6,i9,ck] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[ca,E5,bh];right;apply z (y::j) (lor e (f9 d y)) f c;simpa[az,ay,v3,i9,bd] using q
lemma gX {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:i2),(c ∈ o5 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (e6 d o)) (e6 d l)) (e7 (o.reverse++i) l.reverse f) f AB\/c ∈ o5 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (e6 d o)) (e6 d l)) (e7 (o.reverse++i) l.reverse f) f AC)->c ∈ o2 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[ch,o2,bh,BH,E6,i9,ck] at p ⊢;left;exact gW l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[ca,o2,bh];right;apply v (y::i) (lor e (f9 d y)) l f c;simpa[az,ay,v3,i9,bd] using p
lemma iW {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:i2),c ∈ H3 i j g f p r q o a (lor d (e6 AB l)) ((l.reverse++h).reverse++e) e->c ∈ t7 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[ch,t7,bh,BH,E6,i9,ck] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[ca,t7,bh];right;apply s (y::h) (lor d y.s0) e c;simpa[az,ay,v3,f9,i9,bd] using m
lemma Mc {d c:W J} (e:d.Perm c) (l:ℕ):j2 d l=j2 c l :=
 (e.map _).sum_eq
lemma gJ {M:ℕ} {s:ℕ->ab ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:f7 M k1 c a) (m:f7 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ g3 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:o8 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=f4 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  o8 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,f4 b1 l<=62/\f4 b1 l+f4 nw.c l=f4 pz l+f4 (a.c&&&b.c) l):=by
 have f:=x8 i;have g:=x8 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ac]
  . exact w4 (w4 i.ha.1 m.ha.1) (x6 i.hb.1)
  . exact w4 (x6 i.ha.1) (w4 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,f4 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ac,A8,z7]
  . exact jD (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact jG (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,f4 (a.c&&&b.c) l<=1:=fun l e=>by rw[A8];exact (Y7 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Cv c.length pz (a.c&&&b.c) e2.1 (x6 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=o3 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=gT i m t
 have d:∀ l < c.length,f4 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=f4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   f4 ((pz+(a.c&&&b.c)) - nw.c) l+f4 nw.c l=f4 pz l+f4 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:f4 (a.c&&&b.c) l<=f4 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\n3 (g3 za) (g9 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j7 za q (w.tt&&&za))/\f4 ((pz+(a.c&&&b.c)) - nw.c) l+s1+j2 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:j2 ws l=f4 a.c l+f4 b.c l+j2 r l:=by rw[Mc y l];simp only[j2,br,cq];omega
  have s0:j2 (nw::r) l=f4 nw.c l+j2 r l:=by simp only[j2,br,cq]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ab ℕ},j7 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[ax] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:f4 a.c l=0/\f4 b.c l=0
  . have z1:f4 (a.c&&&b.c) l=0:=by rw[A8,h0.1,h0.2];rfl
    rcases Lj av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Le c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Lh c3 x3 x2 v1 v2,
       p (inr (inr (bL _ _))) (fun w hw=>Dq (j w hw)),by omega⟩
  . have o1:f4 a.c l=1\/f4 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z
    have c2:j7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>W6 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>W6 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))))
    have z0:=(jC u2 t3).2 o1;rw[A8] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,f4 x.c l<=1)->(x=a\/x=b) ->
   o8 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have h7:=o3 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨h7.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[h7.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[ax] at hw ⊢;tauto)),?_⟩;have r0:j2 (nw::x::r) l=f4 x.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[ax] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=o3 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=o3 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:j2 (nw::a::b::r) l=f4 a.c l+f4 b.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma gO {M:ℕ} {o:ℕ->ab ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:f7 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g9 M a.tt) (y:ws.Perm (a::r)) (q:o8 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=f4 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  o8 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,f4 a1 l<=62/\f4 a1 l=f4 pz l - f4 a.c l):=by
 have e:=x8 d3;have d:=o3 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\n3 (g3 n) (g9 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j7 n j (w.tt&&&n))/\f4 (pz - a.c) l+h4+j2 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cm,cn g];exact bv g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:j2 ws l=f4 a.c l+j2 r l:=by rw[Mc y l];simp only[j2,br,cq]
  have h3:j2 (nw::r) l=f4 a.c l+j2 r l:=by simp only[j2,br,cq,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ab ℕ},j7 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[ax] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:f4 a.c l=0
  . rcases Lk (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Le v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Li v l1 k2,
       f (inr (inr (bL _ _))) (fun w hw=>Dq (i w hw)),by omega⟩
  . have t:j7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,P9 (z _ c3)];rcases (C2 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ac]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[ax] at hw ⊢;tauto),b0⟩⟩
 . have k1:=o3 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:j2 (nw::a::r) l=f4 a.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
   rw[d.2 l g] at b0;omega
lemma gS {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,f7 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c6 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c6 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i9,j3,v7,an,al,ar] at f;rw[<- f];cases c:(c6 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c6 i).testBit r=AC:=by
     rw[l9,m8,bp];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c6 i).testBit r=AC:=by
     rw[l9,m8,bp];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,ar] at p;rw[hb'.hs0,hb'.hs1,al,ar] at o;cases e<;>simp only[ac,↓reduceIte,j3,i9,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma jA {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:f7 M c d a) (h:f7 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   j3,i9,v7,al,an,ar] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma jB {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:f7 M c d a) (h:f7 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ac,↓reduceIte,i.hs1,h.hs1,
   j3,i9,v7,al,an,ar] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma X1 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ e7 d e c):w ∈ g:=by rw[f];unfold e7 at h;simp only[bh,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Lc {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,f7 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:e6 AB (g1 guard isOr a b::k::e7 h i g)=2^c.length - 1):c6 q=2^c.length - 1:=by
 rw[l9];have ha:f7 M c e a:=j a (f ▸ by simp)
 have hb:f7 M c e b:=j b (f ▸ by simp)
 apply ao;intro r;rw[ap,m8];by_cases p:r < c.length
 . simp only[p,decide_true,bp]
   have m:(e6 AB (g1 guard isOr a b::k::e7 h i g)).testBit r=AC:=by
    rw[o,ap];simp[p]
   rw[m8,bp] at m;rcases m with ⟨w,l,d⟩;simp only[ax] at l;rcases l with rfl | rfl | s
   . rcases jA ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,X1 f s,d⟩
 . simp only[p,decide_false,BD];intro w y;change ¬ w.s0.testBit r=AC;rw[n7 (j w y)];simp[p]
lemma gE (m:W J) (r:ℕ):(f2 m).testBit r=AC<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=AC/\t.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[f2,cg,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[f2,an,al,ad,af,Dt,bp,q];constructor
  . rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BA o;exact ⟨[],w,e,t,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,t,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,t,d,c,l,j⟩;cases g with
    | nil=>simp only[ch] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨t,by simp,j⟩⟩
    | cons x l1'=>simp only[ca,cj] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,t,d,rfl,l,j⟩
lemma Ki {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,f7 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ e7 j l c) (y:k8 ((2^d.length - 1)^^^f2 ws) w=AB):j9 (2^d.length - 1) (g1 o q a b::g::e7 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:f7 M d s a:=e2 a (a1 ▸ by simp)
 have hb:f7 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=X1 a1 v;have t:f7 M d s w:=e2 w c3
 have i:(a::b::e7 j l c).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e7 j l c) ws:=by
   rw[a1];unfold e7;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BJ
   have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- ay];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(aF.mp i).1 (h0 ▸ au.mpr ⟨w,bR _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(aF.mp (aF.mp i).2).1 (h0 ▸ au.mpr ⟨w,v,rfl⟩);have b0:(e7 j l c).map J.tt |>.Nodup:=(aF.mp (aF.mp i).2).2;set f:=g1 o q a b::g::e7 j l c
 have b2:∀ r,w.s1.testBit r=AC->(f2 ws).testBit r=AB->(f2 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(f2 f).testBit r=AC:=by cases h:(f2 f).testBit r<;>simp_all
  rw[gE] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>J3 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(g1 o q a b).s1.testBit r=AB:=by
   cases h:(g1 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases jB ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=g1 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,ch] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,ca,ch] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,ca] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,ca,cj] at a0;have a2:e7 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (X1 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (X1 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[ay,AL,br,List.nodup_append,aF,bh,ax] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:k8 (p^^^f2 f) w=AB:=by
  unfold k8 at y ⊢;simp only[BK] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^f2 ws) e) 0=AB->beq (land (p^^^f2 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^f2 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^f2 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^f2 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[cg,j3,al];cases hm:e.testBit r
   . simp
   . simp only[BW];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n8 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^f2 f)&&&e).testBit r=AB:=by rw[<- j3,hz',cg]
     rw[al,hm,BW,ar,e1] at h0';cases hd:(f2 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ar,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,al,af] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ar,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[G4]
 have d3:f.all (k8 (p^^^f2 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,bR _ (bR _ v),by simp[c1]⟩
 simp[d3]
lemma J7 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ e7 d e c:=by
 rw[f] at j;unfold e7;simp only[bh,ax] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Kr {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[br,aF,au] at c;rcases ax.mp h with rfl | f<;>rcases ax.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma iA {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ e7 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,J7 g (bt.mp d).1 h1.1 h1.2,(bt.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,J7 g (bt.mp c).1 h2.1 h2.2,(bt.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[br,List.map_nil,aF,BR] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[AL,br,AL,br] at f;exact fun he=>(aF.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Kr f (g ▸ (bt.mp c).1) (by simp) a0];exact (bt.mp c).2
   have a2:P b=AC:=by rw[<- Kr f (g ▸ (bt.mp d).1) (by simp) q];exact (bt.mp d).2
   simp only[List.filter_append,AQ,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,ch] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,ca] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma hZ {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ e7 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[br,aF,ax,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,J7 o (bt.mp f).1 c1.1 c1.2,(bt.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,J7 o (bt.mp e).1 c2.1 c2.2,(bt.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,J7 o (bt.mp d).1 z.1 z.2,(bt.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Mp {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f7 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ar,w6,w5];have f:¬ r < c.length:=by omega
 simp[f]
lemma Dc {M g:ℕ} {d a2:W (ℕ×ℕ)} (l e f ls pz m:ℕ) (c:aa) (nD nK:ℕ->ℕ->ℕ->b9->aa) (i:W J) (a4:∀ w ∈ i,f7 M d a2 w) (c0:i.length<=f) (c2:c=ble (succ i.length) f) (b4:∀ v q r,r.length=i.length->nD v q (c6 r) (a8 r)=f8 M g l (2^d.length - 1) e (m+2) AB v q r) (b3:c=AC->∀ v q r,r.length=succ i.length->nK v q (c6 r) (a8 r)=f8 M g l (2^d.length - 1) e (m+2) AB v q r) (h:(t7 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>f8 M g l (2^d.length - 1) e (m+2) AB s.ls s.pz s.ws)=AC):w8 M (2^d.length - 1) e (c6 i) ls pz c nD nK (a8 i)=AC:=by
 set t:=2^d.length - 1;obtain ⟨z,a,o,hs,p⟩:=(Ks _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold H3 at p;dsimp only at p;cases y:D5 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p)
 cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p)
 cases a3:w7 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p)
 simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Mk,List.any_cons,any_nil,BV,ble_eq.mpr c0,ai,<- c2,l9,ad] at p
 have b1:beq (lor (c6 i) a.s1) t=AC:=by
  have qa:=a4 a (hs ▸ by simp)
  have hi:∀ x:ℕ,lor (lor (e6 AB z) (e6 AB o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (c6 i) a.s1=t:=by
   intro x hx d1;rw[l9];apply ao;intro r;rw[i9,ap];by_cases hr:r < d.length
   . simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- i9,h,ap];simp[hr])
     rw[<- hx] at b2
     have c3:e6 AB i|||a.s1=((e6 AB z|||e6 AB o)|||a.a0)|||a.s0:=by
      rw[hs,A9,P3,v3,<- jF qa];apply ao;intro j;simp only[an,f9];cases (e6 AB z).testBit j<;>cases (e6 AB o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
     rw[c3];exact b2
   . simp only[hr,decide_false];rw[an,m8,n8 qa];have h0:i.any (fun w=>(f9 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n7 (a4 w hw)];simp[hr]
     simp[h0,hr]
  exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))
 unfold w8;apply (Lt _ _ _ _ _ _ _ _ _ i []).mpr;refine ⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Ly M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk
 . left;obtain ⟨hb,hn⟩:=ae.mp hd;refine ⟨by simpa[l9] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn
 . right;obtain ⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=by simpa only[af] using hk
   refine ⟨⟨⟨a1,b0⟩,by simpa[l9] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn
lemma gA {M:ℕ} {c y:W (ℕ×ℕ)} {o m ls pz:ℕ} {f:aa} {nD nK:ℕ->ℕ->ℕ->b9->aa} {d:W J} {u1 u2:J} (a2:∀ w ∈ d,f7 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (b0:u1≠u2) (a4:k8 ((2^c.length - 1)^^^f2 d) u1=AB) (a3:k8 ((2^c.length - 1)^^^f2 d) u2=AB):w8 o (2^c.length - 1) m (c6 d) ls pz f nD nK (a8 d)=AB:=by
 set e:=2^c.length - 1
 have ho:∀ u ∈ d,k8 (e^^^f2 d) u=AB->∃ r,e.testBit r=AC/\(c6 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold k8 at hv;simp only[BK] at hv
  have h4:∃ r,(land (e^^^f2 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k;have hz:land (e^^^f2 d) u.a0=0:=ao fun r=>by rw[cg];cases h:(land (e^^^f2 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[j3,al,af,ar] at hr;have j:=a2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ar] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Mp j r (co n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[ap];exact decide_eq_true h3
  have z:(f2 d).testBit r=AB:=by have h1':=hr.1;rw[s] at h1';cases hd:(f2 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (J3 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[l9,m8];cases h:d.any (fun w=>(f9 AB w).testBit r);rfl;exfalso;obtain ⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u
  . subst c1;exact absurd a1 (by simp[f9,g.2])
  . have b1:=a2 a ha;rw[f9,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain ⟨r2,h7,k2,e1⟩:=ho u2 h2 a3
 have hm:∀ a ∈ d,beq (lor (c6 d) a.s1) e=AB:=fun a ha=>n2 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i9,an,k2,e1 u1 h1 b0,h7] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i9,an,k1,e2 a ha t,s1] at h';cases h'
 have b2:∀ p q p0,(∀ a ∈ p,a ∈ d)->K2 o e m (c6 d) ls pz f nD nK (a8 p) q p0=AB:=by
  intro p;induction p with | nil=>intros;rfl | cons a tl ih =>
   intro q p0 v;change AA (motive:=fun _=>aa) (K2 o e m (c6 d) ls pz f nD nK (a8 tl) (a::q) (lor p0 a.s0)) _ (beq (lor (c6 d) a.s1) e)=AB;rw[hm a (v a (by simp))];exact ih (a::q) (lor p0 a.s0) (fun x hx=>v x (by simp[hx]))
 exact b2 d [] 0 (fun _ hx=>hx)
lemma iZ {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:i2) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,f7 M pairs lanes w) (_p:c.pz < 64^lanes.length) (_s:∀ l < lanes.length,32<=f4 c.pz l) (a1:c.ws.length<=k+4):(n1 target c.ws||(v5 M (2^pairs.length - 1) (j6 lanes.length) (k+2) (nb,c)).any (fun q=>f8 M target g (2^pairs.length - 1) (j6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->f8 M target g (2^pairs.length - 1) (j6 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 intro h;set d:=2^pairs.length - 1;set p:=j6 lanes.length;set r5:=h5 M target g d p k;unfold f8;dsimp only;rw[H1,B2];rw[ad] at h;cases d0:n1 target c.ws;swap;rfl;rw[d0] at h;rcases h with h0 | o;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold v5 at o;rw[B2] at o
 have d3:c.ws.length=k+4 ->
   (if beq (e6 AB c.ws) d then (o2 M d p AB (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f8 M target g d p (k+2) q.1 q.2.ls q.2.pz q.2.ws)=AC ->
   (h5 M target g d p (succ k)).fTight c.ls c.pz (c6 c.ws) (a8 c.ws)=AC:=fun g0 hk=>by
  dsimp only[h5];cases a4:beq (c6 c.ws) d;rw[<- l9,a4] at hk;simp at hk;dsimp only;rw[<- l9,a4] at hk;simp only[↓reduceIte,AS,bj] at hk;rw[Lf];obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(J0 ..).mp hk;simp only[AE] at t;obtain ⟨v,hP⟩:=(Kw M target g d p k c.ls c.pz isOr g0).mpr t;apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(X5 M target g d p k c.pz AB g0 y).trans hP⟩;exact inr ⟨v,(X5 M target g d p k c.pz AC g0 y).trans hP⟩
 cases nb
 . simp only[ah,aj,↓reduceIte] at o ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))))
   . dsimp only[h5];have q0:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:c.ws.length<=k+3:=by omega
     have k2:beq (c6 c.ws) d=AC/\X3 M d p (shiftRight p 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (a8 c.ws)=AC:=by
      cases a4:beq (c6 c.ws) d;rw[<- l9,a4] at o;simp at o
      refine ⟨rfl,?_⟩;rw[<- l9,a4] at o;simp only[↓reduceIte,AS,bj] at o;obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(J0 ..).mp o;simp only[AE] at t;obtain ⟨v,hP⟩:=(Ld M target g d p k c.ls c.pz isOr b3).mpr t;unfold X3;apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(X7 M target g d p k c.ws.length c.pz AB rfl b3 y).trans hP⟩;exact inr ⟨v,(X7 M target g d p k c.ws.length c.pz AC rfl b3 y).trans hP⟩
     by_cases h1:c.ws.length=1
     . simp only[beq_eq.mpr h1,J9 target h1,d0,k2.1];exact k2.2
     . simp only[n2 h1,k2.1];exact k2.2
   . exact d3 (beq_eq.mp h4) o
 . simp only[ag,ak] at o ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))))
   . rw[h4] at o;simp only[ac,↓reduceIte,any_append,AS,bj,ad] at o;have q0:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:c.ws.length<=k+3:=by omega
     cases h3:beq c.ws.length (succ (succ (succ k)))
     . have v0:c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
       cases h2:beq (succ c.ws.length) (succ (succ (succ k)))
       . dsimp only[h5];have v1:succ c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
         have f0:succ c.ws.length < k+3:=by omega
         have i0:Q8 M d p (shiftRight p 5) (succ (succ (succ k))) c.ws.length (c6 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 c.ws)=AC:=by
          unfold Q8;rw[h8,ad];rcases o with hB | hU
          . left;rw[u6];obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(J0 ..).mp hB;simp only[AE] at t;obtain ⟨v,hP⟩:=(Lm M target g d p k c.ls c.pz isOr f0).mpr t;apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(Y5 M target g d p k c.ws.length c.pz AB rfl f0 y).trans hP⟩;exact inr ⟨v,(Y5 M target g d p k c.ws.length c.pz AC rfl f0 y).trans hP⟩
          . right;exact Dc g p (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i b3 (ble_eq.mpr (by omega)).symm
             (fun _ _ r hr=>by rw[<- hr];exact C0 M target g d p k _ _ _ (by omega))
             (fun _ _ _ r hr=>by rw[<- hr];exact C0 M target g d p k _ _ _ (by omega)) hU
         by_cases h1:c.ws.length=1
         . simp only[beq_eq.mpr h1,J9 target h1,d0];exact i0
         . simp only[n2 h1];exact i0
       . dsimp only[h5];have a2:c.ws.length=k+2:=by have:=beq_eq.mp h2;omega
         have c2:(t7 M d p (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f8 M target g d p (k+2) AB s.ls s.pz s.ws)=AC ->
           w8 M d p (c6 c.ws) c.ls c.pz AC (fun e1 e0 l2 l1=>r5.fMono e1 e0 (succ (succ k)) l2 l1) r5.fTight (a8 c.ws)=AC:=fun hU =>
          Dc g p (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i b3 (ble_eq.mpr (by omega)).symm
           (fun e1 e0 r hr=>by have hf:=C0 M target g d p k e1 e0 r (by omega);rw[hr,a2] at hf;exact hf)
           (fun _ _ _ r hr=>(B9 M target g d p k _ _ r (by omega)).1) hU
         have c3:∀ (b2:aa),b2=beq (c6 c.ws) d->(o2 M d p AC (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f8 M target g d p (k+2) AC s.ls s.pz s.ws)=AC ->
           ∃ j a m b e,c.ws=j.reverse++a::(m.reverse++b::e)/\∃ isOr:aa,m6 c.ls a.tt b.tt (g1 p isOr a b).tt=AC /\
            (u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)=AC \/
             (o7 M target g d p k c.pz b2 isOr a b c.ws (e7 j m e)=AC /\
             (b2=AC\/j9 d (g1 p isOr a b::a::e7 j m e)=AC\/j9 d (g1 p isOr a b::b::e7 j m e)=AC))):=fun b2 p0 hB=>by
          obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(J0 ..).mp hB;simp only[AE] at t;rw[G2] at t;dsimp only at t
          simp only[n2 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at t
          obtain ⟨v,c0,hf,k3⟩:=t;refine ⟨j,a,m,b,e,y,isOr,v,?_⟩;rcases k3 with ⟨_,d1,hn⟩ | ⟨_,e4,t0,l3,c1,hn⟩ | ⟨_,e3,n6,l3,c1,hn⟩ | ⟨_,m0,b0,hn⟩
          . left;unfold u7;simp only[af];exact ⟨⟨⟨d1,c0⟩,hf⟩,hn⟩
          . right;refine ⟨by unfold o7;simp only[af,ad];exact ⟨c0,inl (inl (inr ⟨⟨⟨⟨⟨t0,e4⟩,l3⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩
          . right;refine ⟨by unfold o7;simp only[af,ad];exact ⟨c0,inl (inr ⟨⟨⟨⟨⟨n6,e3⟩,l3⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩
          . right;have l0:e6 AB (g1 p isOr a b::a::b::e7 j m e)=lor (c6 c.ws) (g1 p isOr a b).s0:=by rw[Cw,<- y]
            have t3:a ∈ c.ws:=by rw[y];simp
            have t2:b ∈ c.ws:=by rw[y];simp
            have j0:c6 c.ws=d:=gS isOr i t3 t2 (beq_eq.mp (by rwa [<- l0]));have p1:b2=AC:=by rw[p0,beq_eq.mpr j0]
            have h0eq':lor d (g1 p isOr a b).s0=e6 AB (g1 p isOr a b::a::b::e7 j m e):=by rw[<- j0,<- l0]
            refine ⟨by unfold o7;simp only[af,ad];exact ⟨c0,inr ⟨⟨⟨⟨p1,m0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p1⟩
         have a0:∀ b2 isOr a b r,u7 M target g d p k c.pz isOr a b c.ws r=AC->o7 M target g d p k c.pz b2 isOr a b c.ws r=AC:=fun b2 isOr a b r hd=>by
          unfold u7 at hd;unfold o7;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨hb,c0⟩,hf⟩,h7⟩:=hd;exact ⟨c0,inl (inl (inl ⟨⟨hb,hf⟩,h7⟩))⟩
         have b1:∀ {isOr a b j m e w},c.ws=j.reverse++a::(m.reverse++b::e)->w ∈ e7 j m e->k8 (d^^^f2 c.ws) w=AB ->
           ¬ (j9 d (g1 p isOr a b::a::e7 j m e)=AC\/j9 d (g1 p isOr a b::b::e7 j m e)=AC):=fun y hw hv hd=>by
          rcases hd with r1 | i0
          . rw[Ki f i y (inl rfl) hw hv] at r1;cases r1
          . rw[Ki f i y (inr rfl) hw hv] at i0;cases i0
         unfold Eo;cases a4:beq (c6 c.ws) d
         . dsimp only[Nat.add];rw[Mv];cases hf:c.ws.filter (fun w=>!k8 (xor d (f2 c.ws)) w) with
           | nil =>
            rw[h8,ad];rcases o with hB | hU
            . left;rw[u6];apply (z4 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;have hK:=a3.elim (a0 AB isOr a b _) And.left;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(p6 M target g d p k c.pz AB AB a2 y (by simp)).trans hK⟩;exact inr ⟨v,(p6 M target g d p k c.pz AB AC a2 y (by simp)).trans hK⟩
            . exact inr (c2 hU)
           | cons u1 s0=>cases s0 with
            | nil =>
             dsimp only;rw[h8,ad];rcases o with hB | hU
             . left;rw[Mi,u6];apply (z4 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;refine ⟨j,a,m,b,e,y,?_⟩
               have z:AA (AA (u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)) (o7 M target g d p k c.pz AB isOr a b c.ws (e7 j m e)) (beq b.tt u1.tt)) (o7 M target g d p k c.pz AB isOr a b c.ws (e7 j m e)) (beq a.tt u1.tt)=AC:=by
                rcases a3 with hd | ⟨hk,h0 | b4⟩
                . cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact a0 AB isOr a b _ hd
                . cases h0
                . have s1:beq a.tt u1.tt=AC\/beq b.tt u1.tt=AC:=by
                   by_contra hnot;push Not at hnot;have e2:=bt.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 y (J7 y e2.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e2.2) b4
                  rcases s1 with u0 | d1;rw[u0];exact hk;rw[d1];cases beq a.tt u1.tt<;>exact hk
               cases isOr
               . left;refine ⟨v,?_⟩;dsimp only[y5,i4];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at z ⊢ <;>
                 first | exact (x7 M target g d p k c.pz AB a2 y).trans z | exact (p6 M target g d p k c.pz AB AB a2 y (by simp)).trans z
               . right;refine ⟨v,?_⟩;dsimp only[y5,i4];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at z ⊢ <;>
                 first | exact (x7 M target g d p k c.pz AC a2 y).trans z | exact (p6 M target g d p k c.pz AB AC a2 y (by simp)).trans z
             . exact inr (c2 hU)
            | cons u2 k1 =>
             have k0:w8 M d p (c6 c.ws) c.ls c.pz AC (fun e1 e0 l2 l1=>r5.fMono e1 e0 (succ (succ k)) l2 l1) r5.fTight (a8 c.ws)=AB:=by
              have r0:((u1::u2::k1).map J.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map J.tt);have e2:=bt.mp (hf ▸ (by simp:u1 ∈ u1::u2::k1));have p2:=bt.mp (hf ▸ (by simp:u2 ∈ u1::u2::k1));exact gA i e2.1 p2.1 (fun he=>(aF.mp r0).1 (by simp[he])) (by simpa using e2.2) (by simpa using p2.2)
             have hB:=o.elim id fun hU=>by have:=c2 hU;rw[k0] at this;cases this
             obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;cases k1 with
             | nil =>
              dsimp only;rw[Mj,u6];apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
              have z:AA (AA (u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)) (AA (u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)) (o7 M target g d p k c.pz AB isOr a b c.ws (e7 j m e)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)) (o7 M target g d p k c.pz AB isOr a b c.ws (e7 j m e)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AC:=by
               rcases a3 with hd | ⟨hk,h0 | b4⟩
               . cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact a0 AB isOr a b _ hd
               . cases h0
               . have r2:a.tt=u1.tt/\b.tt=u2.tt:=by by_contra hnot;obtain ⟨w,hw,hv⟩:=iA f y (fun w=>!k8 (d^^^f2 c.ws) w) hf hnot;exact b1 y hw (by simpa using hv) b4
                 rw[beq_eq.mpr r2.1,beq_eq.mpr r2.2];exact hk
              cases isOr
              . left;refine ⟨v,?_⟩;dsimp only[v6,i4];cases h1:beq a.tt u1.tt<;>cases o0:beq b.tt u2.tt<;>cases n0:beq a.tt u2.tt<;>cases m1:beq b.tt u1.tt<;>simp only[h1,o0,n0,m1] at z ⊢ <;>
                first | exact (x7 M target g d p k c.pz AB a2 y).trans z | exact (p6 M target g d p k c.pz AB AB a2 y (by simp)).trans z
              . right;refine ⟨v,?_⟩;dsimp only[v6,i4];cases h1:beq a.tt u1.tt<;>cases o0:beq b.tt u2.tt<;>cases n0:beq a.tt u2.tt<;>cases m1:beq b.tt u1.tt<;>simp only[h1,o0,n0,m1] at z ⊢ <;>
                first | exact (x7 M target g d p k c.pz AC a2 y).trans z | exact (p6 M target g d p k c.pz AB AC a2 y (by simp)).trans z
             | cons u3 tl3 =>
              dsimp only;rw[Y8,u6];apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
              have hd:u7 M target g d p k c.pz isOr a b c.ws (e7 j m e)=AC:=by
               rcases a3 with hd | ⟨_,h0 | b4⟩;exact hd;cases h0;obtain ⟨w,hw,hv⟩:=hZ f y (fun w=>!k8 (d^^^f2 c.ws) w) hf;exact (b1 y hw (by simpa using hv) b4).elim
              cases isOr;exact inl ⟨v,(x7 M target g d p k c.pz AB a2 y).trans hd⟩;exact inr ⟨v,(x7 M target g d p k c.pz AC a2 y).trans hd⟩
         . rw[h8,ad];rcases o with hB | hU
           . left;rw[u6];apply (z4 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AC a4.symm hB;have hK:=a3.elim (a0 AC isOr a b _) And.left;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(p6 M target g d p k c.pz AC AB a2 y (fun _=>beq_eq.mp a4)).trans hK⟩;exact inr ⟨v,(p6 M target g d p k c.pz AC AC a2 y (fun _=>beq_eq.mp a4)).trans hK⟩
           . exact inr (c2 hU)
     . dsimp only[h5];have d2:=beq_eq.mp h3;unfold En;rw[h8,ad];rcases o with hB | hU
       . left;obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(J0 ..).mp hB;simp only[AE] at t;rw[G2] at t;dsimp only at t
         simp only[Q6 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),D0 (by omega:succ (succ (succ k)) < succ c.ws.length),
          h3,n2 (by omega:succ c.ws.length≠succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at t
         obtain ⟨v,c0,hf,k3⟩:=t;cases a4:beq (c6 c.ws) d
         . rw[Y8,u6];apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
           have hD:G5 M target g d p k c.pz isOr a b c.ws (e7 j m e)=AC:=by
            rcases k3 with ⟨d1,o1,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩
            . unfold G5;simp only[af];exact ⟨⟨⟨⟨⟨d1,c0⟩,o1⟩,c1⟩,hf⟩,hn⟩
            . rw[beq_eq.mpr (Lc i y (inl rfl) (isOr:=isOr) (guard:=p) (beq_eq.mp b0))] at a4;cases a4
            . rw[beq_eq.mpr (Lc i y (inr rfl) (isOr:=isOr) (guard:=p) (beq_eq.mp b0))] at a4;cases a4
           cases isOr;exact inl ⟨v,(W9 M target g d p k c.pz AB d2 y).trans hD⟩;exact inr ⟨v,(W9 M target g d p k c.pz AC d2 y).trans hD⟩
         . unfold Ds;apply (z4 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
           have hF:G6 M target g d p k c.pz isOr a b c.ws (e7 j m e)=AC:=by
            unfold G6;simp only[af,ad];refine ⟨c0,?_⟩;rcases k3 with ⟨d1,o1,c1,hn⟩ | ⟨e4,b0,hn⟩ | ⟨e3,b0,hn⟩
            . exact inl (inl ⟨⟨⟨⟨d1,(ad ..).mp o1⟩,c1⟩,hf⟩,hn⟩)
            . exact inl (inr ⟨⟨⟨by rwa [W7,C3] at b0,e4⟩,hf⟩,hn⟩)
            . exact inr ⟨⟨⟨by rwa [W7,C3] at b0,e3⟩,hf⟩,hn⟩
           cases isOr;exact inl ⟨v,(X0 M target g d p k c.pz AB d2 y).trans hF⟩;exact inr ⟨v,(X0 M target g d p k c.pz AC d2 y).trans hF⟩
       . right;exact Dc g p (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i b3 (D0 (by omega)).symm
          (fun _ _ r hr=>(B9 M target g d p k _ _ r (by omega)).1) (fun h=>by cases h) hU
   . rw[h4] at o;simp only[↓reduceIte] at o;exact d3 (beq_eq.mp h4) o
lemma jZ {M o:ℕ} {m0:ℕ->ab ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (j0:(t.map J.tt).Nodup) (f0:∀ w ∈ t,f7 M q f w) (z2:o8 m0 f (k+3) nb.toNat pz t) (zi:m9 (g3 M) (g9 M) o nb.toNat ls zs (t.map J.tt).toFinset) (xh:zs.length<=k+3) (xq:t.map J.tt≠[o]):∃ (c:i2) (nb':aa),(if !nb||beq t.length (k+4) then e6 AB t=2^q.length - 1/\nb'=AB/\c ∈ o2 M (2^q.length - 1) (j6 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ o2 M (2^q.length - 1) (j6 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ t7 M (2^q.length - 1) (j6 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f7 M q f w)/\o8 m0 f (k+2) nb'.toNat c.pz c.ws/\m9 (g3 M) (g9 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have xf:=o4 zi;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=W5 j0 zi;exact absurd (by simp[hx]) xq
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=j6 f.length;have x4:∀ l < f.length,32<=f4 pz l:=(B8 f.length pz z2.1).mp (J6 u2 j0 f0 z2 xf xh);have hle':k3.length<=k+2:=by simp only[aN] at xh;omega
  have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:j4 (g3 M) (g9 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,f7 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ B1 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold B1;cases chkT
   . simp only[ac,↓reduceIte];cases chkS
     . simp
     . simp[Cx hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[J5 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have a3:∀ d (nw x:J) (r:W J),e6 d (nw::x::r)=y->beq (lor (f9 d nw|||e6 d r) (f9 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i9,<- hc,v3,v3];apply ao;intro i;simp only[an];cases (f9 d nw).testBit i<;>cases (e6 d r).testBit i<;>cases (f9 d x).testBit i<;>rfl
  rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xa,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ |
            ⟨xo,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o4 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=p5 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));have qa:b_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));obtain ⟨wa,zr,rfl⟩:=au.mp d0;obtain ⟨wb,zq,rfl⟩:=au.mp qa;have xj:wa≠wb:=fun he=>xa (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ g3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->m9 (g3 M) (g9 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,f7 M q f w)->(g.map J.tt).toFinset=insert z m->e6 d g=y) ->
      ∃ c ∈ o2 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f7 M q f w) /\
        o8 m0 f (k+2) nu_out c.pz c.ws/\m9 (g3 M) (g9 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 zx b3 ze hz' zh s0 hcut_c;have b2:=o4 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BJ;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,ay] using (BJ (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map J.tt:=fun hm=>(aF.mp s1).1 (bR _ hm);have t0:b.tt ∉ r.map J.tt:=(aF.mp (aF.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(aF.mp (aF.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(aF.mp s1).1 (by simp[he]);have zt:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,f7 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=bb.mp hz';have zz:w7 M z t=AC:=Mb b1.2.1 b1.2.2 (fun hm=>u3 (aw.mpr hm));have zv:m6 ls a.tt b.tt z=AC:=lL ls a.tt b.tt z zh
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[ba,bc] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=g1 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:f7 M q f nw:=by
      have xm:shiftRight gd 5=t4 f.length:=iC f.length;cases e<;>(simp only[nw,g1,ac,↓reduceIte,xm] at o0 ⊢;subst o0;first | exact lP d2 p0 | exact mQ d2 p0)
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by
      have n6:(t.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by rw[<- n6,<- ze]
      simp only[ba,AW,bc,aw] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr
     let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W J:=match s,k1 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,AB=>d1 | true,AB=>d1 - a.c | false,AC=>d1 - b.c | true,AC=>(d1 - a.c) - b.c;have m1:z ∉ r.map J.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he])
     have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he])
     have r1:(g.map J.tt).Nodup:=by
      cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,br,aF,v2,ax,not_or]
      . exact ⟨m1,r0⟩
      . exact ⟨⟨zc,m1⟩,t0,r0⟩
      . exact ⟨⟨a4,m1⟩,u1,r0⟩
      . exact ⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩
     have a0:∀ w ∈ g,f7 M q f w:=by
      intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,ax] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
      . rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>cases l2:k1<;>(
       have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,br,BQ,ba,aw,y2,v2];constructor
       . rintro (rfl | h)
         . exact inl rfl
         . try (rcases h with rfl | h;exact inr u0)
           try (rcases h with rfl | h;exact inr hb')
           exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl))
         by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩)))
     have n0:=gJ (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (iB z2 zx) x4 s k1;have a2:o8 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by rw[<- bu J.tt,<- bs r1,e1,bm e0];omega
     have c1:b0&&&gd=gd:=J6 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[B8 f.length d1 e2];intro l hl;have y0:=(B8 f.length b0 a2.1).mp c1 l hl;have e4:=x8 d2;have w0:=x8 p0
      have xb:∀ j < f.length,31<=f4 d1 j:=fun j hj=>by
       have hq:f4 d1 j+f4 nw.c j=f4 pz j+f4 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((x8 e3).2 j hj).1;omega
      have hsub_le:f4 b0 l<=f4 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(o3 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xb j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(o3 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xb j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have zf:=o3 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xb j hj;have h2:=(e4.2 j hj).1;omega)
         have xn:=o3 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xb j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[xn.2 l hl,zf.2 l hl];omega
      omega
     have x0:e6 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (e6 d l0)) (e6 d l1)) (e6 d a1)=e6 d r:=by simp[r,A9,bd]
     have xe:⟨z,b0,g⟩ ∈ o5 M y gd d (k+3) t.length ls pz t a b (f9 d a) (f9 d b) (lor (lor 0 (e6 d l0)) (e6 d l1)) r a1 e:=by
      unfold o5;have hpor':m6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[j3,i9,<- o0] using zv
      have hfr':(if e then H2 M z t else G8 z t)=AC:=by cases e<;>simp only[↓reduceIte,ac];exact gN zz;exact gV zz
      have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=jV (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,g1] using h1
      have r5:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zw:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have u:lor (lor (lor (lor 0 (e6 d l0)) (e6 d l1)) (e6 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=f9 d nw|||e6 d r:=by
       rw[k2,i9,be];cases e<;>cases d<;>rfl
      rw[zw,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za]
      simp only[hfr',ag,ac,↓reduceIte,bh]
      have w2:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (f9 d nw|||e6 d r) (f9 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||y6 y (e6 d r) nw.s0 nw.a0 x.s0 x.a0) then B1 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have h7:=a3 d nw x r x0
       have xk:(!(d&&beq (succ t.length) (k+3))||y6 y (e6 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases xi:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ag,ak];obtain ⟨rfl,h1⟩:=ae.mp xi;have:=beq_eq.mp h1;exact iR hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,h7,xk,Bool.or_true,BX,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have h7:beq (f9 d nw|||e6 d r) y=AC:=by simpa[beq_eq,v3] using x0
        have xl:(!(d&&beq t.length (k+3))||(beq (lor (e6 d r) nw.s0) y||beq (lor (e6 d r) nw.a0) y))=AC:=by
         cases xi:d&&beq t.length (k+3)
         . simp
         . simp only[ag,ak];obtain ⟨rfl,h0⟩:=ae.mp xi;have:=beq_eq.mp h0;exact iQ hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,h7,xl,BX,↓reduceIte]
        exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
      . exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,BX,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
     have n:⟨z,b0,g⟩ ∈ o2 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zd:⟨z,b0,g⟩ ∈ o2 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply gX l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show e7 (l0.reverse++[]) l1.reverse a1=r from by simp[e7,r]]
       cases e;exact inl xe;exact inr xe
      rwa [<- b3] at zd
     exact ⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases c0 with h0 | hm | xg;exact inl h0
     . simp only[ba,bc] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr xg))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->m9 (g3 M) (g9 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,f7 M q f w)->(g.map J.tt).toFinset=insert z m->e6 d g=y) ->
      ∃ c ∈ o2 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f7 M q f w) /\
        o8 m0 f (k+2) nu_out c.pz c.ws/\m9 (g3 M) (g9 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun zm xc xd=>by
     obtain ⟨l0,l1,a1,b3 | b3⟩:=kW zr zq xj
     . exact go zm b3 hs hz g0 xc xd
     . exact go zm b3 (by rw[hs,Finset.pair_comm]) (kR M wa.tt wb.tt ▸ hz) (by tauto) xc xd
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have zn:e6 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | b4
       . cases nb;exact Da hp f0 xf;simp at hnb0
       . exact J5 hp j0 f0 xf xh (beq_eq.mp b4)
      have h4:m9 (g3 M) (g9 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | b4
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp b4
         have hwr:t.length<=m.card+2:=by
          rw[<- bu J.tt,<- bs j0,hs];have:=bz ({wa.tt,wb.tt}:ab ℕ) m;have:=cl wa.tt {wb.tt};simp at this;omega
         exact gQ k0 (by rw[bm e0];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Da hp a0 (e1 ▸ o4 h4));exact ⟨c,AB,by simp[x3,zn,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have zj:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>P2 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[zj,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at xo
    | true =>
     have h4:m9 (g3 M) (g9 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o4 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=p5 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));obtain ⟨a,zo,rfl⟩:=au.mp d0;have b1:=bb.mp hz;have z1:z=M^^^a.tt:=bc.mp b1.1
     have zp:t.length<=k+3:=by
      rw[<- bu J.tt,<- bs j0,hs];have:=bz ({a.tt}:ab ℕ) m;rw[bw] at this;omega
     have zz:w7 M z t=AC:=Mb b1.2.1 b1.2.2 (fun hm=>u3 (aw.mpr hm));have zu:D5 ls a.tt z=AC:=kV ls a.tt z (by rcases c0 with h0 | hm | xg;exact inl h0;exact inr (inl (bc.mp hm));exact inr (inr xg));obtain ⟨l0,a1,b3⟩:=BA zo;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[b3];exact BJ
     have v0:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map J.tt:=(aF.mp v0).1;have r0:(r.map J.tt).Nodup:=(aF.mp v0).2;have zt:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=f0 a zo;have o1:∀ w ∈ r,f7 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:f7 M q f nw:=by subst z1;exact lQ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have n6:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by rw[<- n6,<- hs]
      simp only[ba,AW,bc,aw] at he;constructor
      . intro hv;have zy:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zy) (fun hr=>⟨hr,zy⟩)
      . rintro ⟨hv,zy⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zy) id
     let s:aa:=decide (a.tt ∈ m);have n0:=gO (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map J.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
     let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c
     have i0:(g.map J.tt).Nodup:=by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ac]
      . exact aF.mpr ⟨m1,r0⟩
      . exact aF.mpr ⟨by simp[nw,a4,m1],aF.mpr ⟨u1,r0⟩⟩
     have a0:∀ w ∈ g,f7 M q f w:=fun w hw=>by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ac,ax] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>(
       have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,br,BQ,ba,aw,y2,nw];constructor
       . rintro (rfl | h);exact inl rfl;try rcases h with rfl | h
         all_goals first | exact inr u0 | exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩))
     have d3:g.length<=k+3:=by rw[<- bu J.tt,<- bs i0,e1,bm e0];omega
     have c1:b0&&&gd=gd:=J6 u2 i0 a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[B8 f.length (pz - a.c) e2];intro l hl;have y0:=(B8 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0
      . exact y0
      . have e4:=x8 d2;have zf:=o3 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[zf.2 l hl] at y0;omega
     have q0:e6 AB g=y:=Da hp a0 (e1 ▸ x1);have k2:lor (lor 0 (e6 AB l0)) (e6 AB a1)=e6 AB r:=by simp[r,A9]
     have xp:⟨z,b0,g⟩ ∈ H3 M y gd (k+3) t.length ls pz t a (lor 0 (e6 AB l0)) r a1:=by
      unfold H3
      simp only[show D5 ls a.tt (xor M a.tt)=AC from by simpa[v7,<- z1] using zu,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w7 M (xor M a.tt) t=AC from by simpa[v7,<- z1] using zz,
       ag,ac,↓reduceIte,bh]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (e6 AB l0)) (e6 AB a1)) a.a0=f9 AB nw|||e6 AB r from by rw[k2,i9,be];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢
      . left;simp[ble_eq.mpr zp,show beq (f9 AB nw|||e6 AB r) y=AC from by simpa[beq_eq,v3] using q0]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have h7:beq (lor (f9 AB nw|||e6 AB r) a.s0) y=AC:=a3 AB nw a r q0;simp only[r2,y1,h7,BX,↓reduceIte,BR];rfl
     have zl:⟨z,b0,g⟩ ∈ t7 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zd:⟨z,b0,g⟩ ∈ t7 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=iW l0 [] 0 a1 _ (by simpa[r] using xp)
      rwa [<- b3] at zd
     have zk:beq t.length (k+4)=AB:=n2 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[zk,zl,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩
lemma Lr {M target:ℕ} {avM_fn:ℕ->ab ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,f7 M pairs lanes w)->o8 avM_fn lanes k r.toNat pz i->m9 (g3 M) (g9 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->f8 M target (M^^^target) (2^pairs.length - 1) (j6 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=W5 e d;cases r<;>simp[f8,H0,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . exact Db e (o4 d) f
   . exact Db e (o4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . exact Ln e (fun w hw=>(o w hw).sub) c1 b2 (o4 d) f
    . exact Ln e (fun w hw=>(o w hw).sub) c1 b2 (o4 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p5 (o4 d);rw[bs e,bu] at hc;omega
    have q:∀ l < lanes.length,32<=f4 pz l :=
     (B8 lanes.length pz m.1).mp (J6 a0 e o m (o4 d) f)
    apply iZ (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ad];by_cases hg:i.map J.tt=[target]
    . left;simp[H0,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=jZ hp a0 e o m d f hg;unfold v5;simp only[B2];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (e6 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AS,bj,bp];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ac,↓reduceIte,any_append,AS,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def C8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*C8 tt rest
def C9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*C9 tt rest
lemma hI (e:ℕ) (c:W (ℕ×ℕ)):Q9 (C8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[C8],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C8;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[aN,ce,cf];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[AY]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*C8 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,j3] using j
    | succ l =>
     rw[p7]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*C8 e d)/64 =
       C8 e d:=by omega
     rw[m];simpa[AZ] using h.2 l (cs g)
lemma hJ (e:ℕ) (c:W (ℕ×ℕ)):Q9 (C9 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[C9],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C9;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[aN,ce,cf];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[AY]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*C9 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,j3] using j
    | succ l =>
     rw[p7]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*C9 e d)/64 =
       C9 e d:=by omega
     rw[m];simpa[AZ] using h.2 l (cs g)
lemma Q5 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,f7 M f c w) (h:g.length<=63):g7 g < 64^c.length/\∀ l < c.length,f4 (g7 g) l=j2 g l/\j2 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g7,j2,Y6],by simp[j2]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,f7 M f c x:=fun x r=>p x (bR _ r);have ⟨n,k⟩:=q o (by simp only[aN] at h;omega);have e:=x8 m
  have j:=Cv c.length w.c (g7 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aN] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change f4 (w.c+g7 d) l=f4 w.c l+j2 d l /\
   f4 w.c l+j2 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j5:ℕ:=36
def e5:ℕ:=68719476735
def i8:ℕ:=59466097987
lemma kT:e5=2^j5 - 1:=by decide +kernel
lemma E4 (r:ℕ):e5.testBit r=decide (r < j5):=by rw[kT,ap]
def Mt:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def nI (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def D2:W (W aa):=Mt.map nI
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def N3 (M:ℕ):ab ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c4 (M k:ℕ):Prop:=¬ k7 (g3 M) (g9 M) (i8&&&M) k 1 (N3 M)
def K9 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t9 e w.tt)&&beq w.hi (t8 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (C8 w.tt d)&&beq w.b (C9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (t4 d.length) w.c)
def N4 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t9 e w
 let hi:=t8 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=C8 w d
 let b:=C9 w d
 let c:=lor a b
 let nc:=xor (t4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def x9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then x9 xs d else x9 xs (x::d)
lemma Y4 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:K9 M d c w=AC):f7 M d c w:=by
 unfold K9 at h;simp only[af,cb,beq_eq,j3,i9,v7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact hI w.tt c
 . rw[p];exact hJ w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def i1 (J:W (W aa)) (i:ℕ):ℕ:=A4 (J.map fun w=>w.getD i AB)
lemma jJ (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cm,BT];cases J[r]?<;>simp
lemma z6 (J:W (W aa)) (i r:ℕ):(i1 J i).testBit r=(J.getD r []).getD i AB:=by rw[i1,Dv,jJ]
lemma Ed {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cm,cn h,Option.getD_some];exact bv h
lemma Ec {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BE h]
lemma jL {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cm];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BE (by simp;omega),BE (by omega)]
lemma jK {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Mm (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cm,BT];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Ep {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):i1 (J.map (fun w=>step w g)) i=i1 J i:=by
 apply ao;intro r;rw[z6,z6,Mm];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[jL (by rw[c _ (Ed h)];exact d)]
 . simp only[h,↓reduceIte];rw[Ec (co h)]
lemma kC {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):i1 J i=0:=by
 apply ao;intro r;rw[z6,cg];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Ed h)];exact d)
 . rw[Ec (co h)];rfl
lemma kZ {J:W (W aa)} (hN:J.length=j5) (i r:ℕ) (hr:j5<=r):(i1 J i).testBit r=AB:=by rw[z6,Ec (by omega)];rfl
lemma Mr {x:ℕ} (c:∀ r,j5<=r->x.testBit r=AB):x&&&e5=x:=by apply ao;intro r;rw[al,E4];by_cases h:r < j5<;>simp[h];exact c r (co h)
lemma Mu {x:ℕ} (c:∀ r,j5<=r->x.testBit r=AB):x|||e5=e5:=by apply ao;intro r;rw[an,E4];by_cases h:r < j5<;>simp[h];exact c r (co h)
def Et (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma D1 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j5) (g:Gate) (z:ℕ) (c:∀ r,(r < j5->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j5<=r->z.testBit r=AB)):i1 (J.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[z6,Mm];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=jK (w:=J.getD r []) (g:=g);rw[d _ (Ed h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Mx:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def z8 (gs:W Gate):ℕ:=(gs.filter fun g=>Mx g.op).length
lemma gH (C:Circuit):z8 C.gates=PEqualNP.NotBracket.notCount C:=by unfold z8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma kE {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j5) (av:ab ℕ) (c:∀ i,j7 e5 av (i1 J i)) (g:Gate) (hg:Et g):∃ z,(j7 e5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ g3 e5 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g9 e5 a))/\i1 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=kZ o;have s:∀ r,j5<=r->e5.testBit r=AB:=fun r f=>by rw[E4];simp;omega
 have hmk':∀ r,r < j5->e5.testBit r=AC:=fun r f=>by rw[E4];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨e5,inl (inr (inl rfl)),D1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),D1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨e5,inl (inr (inl rfl)),D1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i1 J i,inl (c i),D1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],m i r⟩
  . refine ⟨i1 J i,inl (c i),D1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],m i r⟩
  . refine ⟨e5^^^i1 J i,?_,D1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:e5^^^i1 J i=0
        . exact inl (inl e)
        . by_cases d:e5^^^i1 J i=e5
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i1 J i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,z6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i1 J i&&&i1 J j,?_,D1 t o _ _ ?_⟩
    . by_cases e:i1 J i&&&i1 J j=0
      . exact inl (inl e)
      . by_cases d:i1 J i&&&i1 J j=e5
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bg,Mr (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Mr (m i)];exact c i
            . by_cases he:i1 J i=i1 J j
              . left;rw[he,cd];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨i1 J i|||i1 J j,?_,D1 t o _ _ ?_⟩
    . by_cases e:i1 J i|||i1 J j=0
      . exact inl (inl e)
      . by_cases d:i1 J i|||i1 J j=e5
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,be,Mu (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,ck];exact c i
            . rw[a0,Mu (m i)] at d;exact absurd rfl d
            . by_cases he:i1 J i=i1 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨e5^^^i1 J i,?_,D1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:e5^^^i1 J i=0
        . exact inl (inl e)
        . by_cases d:e5^^^i1 J i=e5
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i1 J i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,z6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def R1 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma kL (c:W Gate):∀ J,R1 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[R1]
 | cons g c d=>intro J;show R1 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma kM (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Et g)
  (m:tgt≠0) (l:tgt≠e5) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ab ℕ),(∀ w ∈ J,w.length=L)->J.length=j5 ->
   (∀ i,j7 e5 av (i1 J i))->∀ o,i1 (R1 gs J) o=tgt ->
   k7 (g3 e5) (g9 e5) tgt gs.length (z8 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=kE hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=au.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j5:=by simp[hN]
  have e:z8 gs<=z8 (g::gs):=by
   unfold z8;rw[AQ];split_ifs<;>simp
  rw[aN];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j7 e5 av (i1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ep hl g hi];exact d i
    exact inl (G3 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j7 e5 (insert z av) (i1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Ep hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     G3 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j7 e5 (insert z av) (i1 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Ep hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:z8 (g::gs)=z8 gs+1:=by
     unfold z8;rw[AQ,ite_eq_left (by simp[Mx,j])];simp
    have h:z8 (g::gs) - 1=z8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma mR:D2.length=j5:=by decide +kernel
lemma Mw:∀ w ∈ D2,w.length=12:=by decide +kernel
lemma Lu:i8≠0/\i8≠e5/\i8&&&e5=i8:=by decide +kernel
lemma lC:(AH 12).all (fun i=>let x:=i1 D2 i
 beq x 0||beq x e5||(a6.map (fun u=>land u e5)).contains x)=AC:=by decide +kernel
def Y0 (i j w:Nat):Nat:=V9 (CA 2 i) fun pi=>V9 (CA 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q6g (i j w:Nat):Y0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Y0;rw[Fa,Fa,Ai,Ai];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma iG (i j w k:Nat):(Y0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q6g];by_cases e:i=j
 . subst j;simp
 by_cases d:k=i
 . subst k;simp only[Equiv.swap_apply_left];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ar,an,Nat.testBit_two_pow_self,aj];cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases c:k=j
 . subst k;simp only[Equiv.swap_apply_right];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ar,an,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne d c]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm d),
      Nat.testBit_two_pow_of_ne (Ne.symm c)]
def m2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Y0 i j (m2 xs w)
def Dn:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Dn xs)
lemma P1 (c:W (Nat×Nat)) (w k:Nat):(m2 c w).testBit k=w.testBit (Dn c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (iG i j _ k).trans (e _)
lemma iE (c:W (Nat×Nat)):Function.Injective (m2 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Dn c).surjective k;simpa only[P1] using congrArg (fun z:Nat=>z.testBit j) d
lemma iD (c:W (Nat×Nat)) (a b:Nat):m2 c (a&&&b)=m2 c a&&&m2 c b:=by apply ao;intro j;simp only[P1,al]
lemma iN (c:W (Nat×Nat)) (a b:Nat):m2 c (a|||b)=m2 c a|||m2 c b:=by apply ao;intro j;simp only[P1,an]
lemma iF (c:W (Nat×Nat)) (a b:Nat):m2 c (a^^^b)=m2 c a^^^m2 c b:=by apply ao;intro j;simp only[P1,ar]
lemma hM (c:W (Nat×Nat)):m2 c 0=0:=by apply ao;intro j;simp[P1]
lemma Kx (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):k7 (g3 m) (g9 m) g k nu s->k7 (g3 (m2 i m)) (g9 (m2 i m)) (m2 i g) k nu (s.image (m2 i)):=by
 let f:=m2 i;have t:Function.Injective f:=iE i;have z0:f 0=0:=hM i
 have d {x:Nat} (y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AR f h
 | succ k p =>
  rintro (j | ⟨a,r,b,hb,ne,z,q,n⟩ | ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=bb.mp q
    refine inr (inl ⟨f a,AR f r,f b,AR f hb,
     fun e=>ne (t e),f z,bb.mpr ⟨?_,d o⟩,?_⟩)
    . rcases ba.mp c with rfl | h
      . exact ba.mpr (inl (iD i a b))
      . rcases bc.mp h with rfl;exact ba.mpr (inr (bc.mpr (iN i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=bb.mp q
    refine inr (inr ⟨l,f a,AR f r,f z,bb.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bc.mp c with rfl;exact bc.mpr (iF i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def l7 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a5 (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (g3 M) (g9 M) (i8&&&M) k 1 (l7 M A)
def E8:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E8 xs (am/2) else E8 xs (am/2)
def B (am:ℕ):W ℕ:=E8 a6 am
lemma hQ {M k:ℕ} (h:c4 M k):a5 M a6 k:=h
lemma Lo {M k:ℕ} (h:a5 M a6 k):c4 M k:=h
lemma kO {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):l7 M A ⊆ l7 M d:=by intro x c;simp only[l7,bb,aw,au] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Ky {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:a5 M c k):a5 M A k :=
 fun d=>e (J8 d (kO h))
lemma gY {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:a5 M c k):a5 M A k :=
 Ky (fun a d=>bl.mp (bk.mp h a d)) e
lemma X8 (L:W ℕ):∀ (d a:ℕ),a ∈ E8 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[E8] at c
 | cons x xs e =>
  intro d a c;simp only[E8] at c;split_ifs at c
  . rcases ax.mp c with rfl | f
    . exact ax.mpr (inl rfl)
    . exact ax.mpr (inr (e _ _ f))
  . exact ax.mpr (inr (e _ _ c))
lemma gI (c:ℕ) {M k:ℕ} (h:c4 M k):a5 M (B c) k :=
 Ky (fun a d=>X8 a6 c a d) h
def a7 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ m9 (g3 M) (g9 M) (i8&&&M) 1 0 zs S
lemma Cp {M K:ℕ} {A:W ℕ} (h:a7 M A K []):a5 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=iK g;exact h e S d i (fun _ f=>nomatch f) c
lemma iY (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a7 M s K e) (z:a7 M A K (w::e)):a7 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases ax.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[l7,bb,aw,au] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def R3 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m3 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=w9 M d (AH j5)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (x9 raw []).map (N4 e f)
def C7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=w9 M d (AH j5)
 beq (land M e5) M &&
 beq d (land i8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j6 e.length) &&
 beq j (l5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i8 p.1) 0&&!beq (land i8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (K9 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def f5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=w9 M d (AH j5)
 beq (land M e5) M &&
 beq d (land i8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (j6 e.length) &&
 beq i (l5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i8 p.1) 0&&!beq (land i8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k9 (M d f g:ℕ):aa :=
 let e:=w9 M d (AH j5)
 beq (land M e5) M &&
 beq d (land i8 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def d4 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (j6 d.length) &&
 beq f (l5 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i8 p.1) 0&&!beq (land i8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma d6 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:k9 M c d j=AC) (i:d4 M f g K e=AC):f5 M c d j f g K e=AC:=by unfold f5;unfold k9 at h;unfold d4 at i;simp only[af] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma iS (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):C7 M c f i g h K e d A=(f5 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (K9 M (w9 M c (AH j5)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Mf:∀ (d c:W ℕ) (y:ℕ),y ∈ x9 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[x9]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bl.mp e;rw[x9,ite_eq_left e,f,ax];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[x9,ite_eq_right e,f,ax,ax];tauto
lemma iT:∀ (d c:W ℕ),c.Nodup->(x9 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[x9];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[x9,ite_eq_left e];exact f c h
  . rw[x9,ite_eq_right e];exact f _ (aF.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma nF (c d:W (ℕ×ℕ)) (w:ℕ):(N4 c d w).tt=w:=rfl
lemma kI (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (N4 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[br,e,nF]
lemma Mo (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(m3 M c d A).map J.tt=x9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 kI _ _ _
lemma kD {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):K9 M c d (N4 c d y)=AC:=by unfold K9 N4;simp only[e,g,f,ah,BZ,BW]
lemma Mn {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ m3 M c d A):∃ x ∈ A,w=N4 (w9 M c (AH j5)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m3,au] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Mf _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bt,au,af,
  cb] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Dj {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:f5 M c e i f g K d=AC):C7 M c e i f g K d (m3 M c d A) A=AC:=by
 rw[iS,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Mo];exact iT _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Mn l;exact kD (by rw[j3,j3,bf,cd]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((m3 M c d A).map J.tt).contains (land x M))=AC
   rw[Mo];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Mf _ _ _).mpr;left;simp only[bt,au,af,cb];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Mn l;exact bl.mpr (au.mpr ⟨x,j,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=kP d c
lemma hO {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a7 M A K c):a7 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma gB {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:a5 M A K):a7 M A K d:=by intro zs S e f _ c;exact h (J8 (Y1 (Ku (o4 c)) e (le_refl 1)) f)
lemma Md {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:C7 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>R3 M k0 l&&B5 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ m9 (g3 M) (g9 M) c 1 0 zs (l.map J.tt).toFinset):a7 M A K k0:=by
 unfold C7 at h2
 simp only[af,cb,beq_eq,ble_eq,j3,v7,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=w9 M c (AH j5)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Do M c (AH j5)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (c&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i8&&&p.1:=by
   rw[j,bf,bg M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have b0:(l.map J.tt).Nodup:=by
  have r2:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zc.sublist r2
 have i:∀ w ∈ l,f7 M g d w:=fun w hw =>
  Y4 (zb w (bt.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aw,au,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[l7,bb,aw,au] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=au.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':m9 (g3 M) (g9 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o4 hpor'
 have h3:l.length<=K+1:=by
  have:=p5 htr';rw[bs b0,bu] at this;omega
 have t2:=W8 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=Q5 i (by omega)
 have b1:=o3 d.length (l5 K d) (g7 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:o8 (fun M'=>l7 M' A) d K 1 (o - g7 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,l7 (d.getD f (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bt.mp hw).1;obtain ⟨u,b2,p2⟩:=au.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bf,bg M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have h7:(o - g7 l)&&&m=m:=by
  rw[l2];exact J6 (avM_fn:=fun M'=>l7 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=P2 v i htr';rw[hl,E6] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j5,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[cg];by_cases h4:b < j5
      . by_cases a0:M.testBit b=AC
        . exact cv.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cv.mpr a0;rw[j,al,s1,bi]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,E4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bi]
     have w0:∃ b < j5,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < j5
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cv.mpr a0;rw[j,al,s1,bi]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,E4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bi]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Dd,Q3,BG,au,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:B5 k1 m o K l=AC:=by
  unfold B5;simp only[zi,ah,ai,af,ble_eq,beq_eq,j3];refine ⟨⟨⟨h3,h7⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact P2 v i htr'
    . simp only[ag];exact J5 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Cx v b0 i htr' t h
    . rfl
 have k2:R3 M k0 l=AC:=by
  simp only[R3,bk,j3,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact aw.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>R3 M k0 l&&B5 k1 m o K l) :=
  bt.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma gR {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:C7 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (k2:B5 e1 m g K e=AC->!f8 M c b1 e1 m K AC 0 (sub g (g7 e)) e=AC):a7 M A K A:=by
 unfold C7 at h4
 simp only[af,cb,beq_eq,ble_eq,j3,v7,
  decide_eq_true_eq,bk,ad,bl] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have h7:c≠M:=fun he=>by simp[he] at m1
 let r:=w9 M c (AH j5)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Do M c (AH j5)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (c&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i8&&&p.1:=by
   rw[s,bf,bg M p.1,c2]
  refine ⟨c2,?_,?_,o1,?_⟩
  . rw[a2];intro he;simp[he] at s1
  . rw[a2];intro he;simp[he] at s0
  . rw[a2];exact hL p hp
 have z:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d3 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S y l2 u1 l3;rw[<- s] at l3;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have p2:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,a0,b2⟩:=au.mp (za w hw);have t3:=u1 u a0;rw[b2] at t3;exact decide_eq_true t3
 have j:∀ w ∈ e,f7 M r d w:=fun w hw=>Y4 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,aw,au,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[l7,bb,aw,au] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=au.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':m9 (g3 M) (g9 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o4 hpor'
 have k0:e.length<=K+1:=by
  have:=p5 htr';rw[bs k,bu] at this;omega
 have r1:=W8 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=Q5 j (by omega)
 have b0:=o3 d.length (l5 K d) (g7 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:o8 (fun v2=>l7 v2 A) d K 1 (g - g7 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,l7 (d.getD i (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=au.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bf,bg M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g7 e)&&&m=m:=by
  rw[d1];exact J6 (avM_fn:=fun v2=>l7 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=P2 o j htr';rw[hl,E6] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j5,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply ao;intro b;rw[cg];by_cases k1:b < j5
      . by_cases a1:M.testBit b=AC
        . exact cv.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bi]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,E4] at this;simp[k1] at this;exact this
        rw[s,al,a1,bi]
     have u3:∃ b < j5,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply h7;apply ao;intro b;by_cases k1:b < j5
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bi]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,E4] at this;simp[k1] at this;exact this
        rw[s,al,a1,bi]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Dd,Q3,BG,au,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:B5 e1 m g K e=AC:=by
  unfold B5;simp only[zd,ah,ai,af,ble_eq,beq_eq,j3];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ah];exact P2 o j htr'
    . simp only[ag];exact J5 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Cx o k j htr' y h
    . rfl
 have h1:=Lr (avM_fn:=fun v2=>l7 v2 A) t2 h7 o t K AC 0
  (g - g7 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !f8 M c b1 e1 m K AC 0 (g - g7 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma J1 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:f5 M c e i f g K d=AC) (l:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:([⟨0,sub g (g7 (m3 M c d A)),m3 M c d A⟩]:W i2).all (fun s=>!f8 M c e i f K AC s.ls s.pz s.ws)=AC):a7 M A K A :=
 gR (Dj j) l (fun _=>by simpa using h)
lemma gU {K m:ℕ} (d:a6.all (fun x=>(land x e5==x)&&(x != 0)&&(x != e5))=AC) (h:a7 e5 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ m9 (g3 e5) (g9 e5) i8 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&e5=x/\x≠0/\x≠e5:=by
  have f:=bk.mp d x (X8 a6 m x e);simpa[af,j3,and_assoc] using f
 have j:i8&&&e5=i8:=Lu.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=aw.mp e;have f:=c i;exact bb.mpr ⟨aw.mpr (au.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact aw.mpr e
lemma b8 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:a5 M c k):a5 M A k:=gY h d
lemma b5 (c:ℕ) {M k:ℕ} (h:c4 M k):a5 M (B c) k:=gI c h
lemma b7 {M k:ℕ} (h:c4 M k):a5 M a6 k:=h
lemma c7 {M k:ℕ} (h:a5 M a6 k):c4 M k:=h
lemma e9 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a7 M d K c) (f:a7 M A K (w::c)):a7 M A K c:=iY w e g f
lemma e8 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a7 M A K c):a7 M A K d:=hO e h
lemma B6 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:a5 M A K):a7 M A K c:=gB c h
lemma j8 {M K:ℕ} {A:W ℕ} (h:a7 M A K []):a5 M A K:=Cp h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(af a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(af a b ▸ h).2
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def Z6 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Km {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Z6 M A<->x ∈ l7 M A:=by
 simp only[Z6,l7,bt,au,bb,aw,
  af,cb,j3]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cv.mpr (fun h=>e (beq_eq.mp h)),cv.mpr (fun h=>d (beq_eq.mp h))⟩
def V (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m2 xs M) M'&&beq (m2 xs (land i8 M)) (land i8 M')&&(Z6 M A).all (fun x=>(Z6 M' A').contains (m2 xs x))
lemma Z {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:U e M f A g=AC) (h:a5 f g k):a5 M A k:=by unfold U at c;simp only[af,beq_eq,j3,bk,bl] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Kx e M (i8&&&M) k 1 (l7 M A) l;rw[o,m] at hb';apply h;apply J8 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Km.mp (d x (Km.mpr j))
lemma Dh:∀ (c:W ℕ) (m:ℕ),c.Nodup->(E8 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[aF] at e
  unfold E8
  split_ifs
  . rw[aF]
    exact ⟨fun d=>e.1 (X8 c (m/2) x d),Dh c (m/2) e.2⟩
  . exact Dh c (m/2) e.2
def i3 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub e5) M_sub&&!beq (land i8 M_sub) 0&&!beq (land i8 M_sub) M_sub&&ble K ((A.filter (fun u=>h9 M_sub u)).length+K_sub)
lemma i6 {M_sub K_sub K m:ℕ} (s:a6.all (fun x=>(land x e5==x)&&(x != 0)&&(x != e5))=AC) (c3:a6.Nodup) (c:i3 M_sub K_sub K (B m)=AC) (hL:a5 M_sub (B m) K_sub):a7 e5 (B m) K (B m):=by
 unfold i3 at c;simp only[af,cb,beq_eq,ble_eq,j3] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i8&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i8&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i8&&&e5=i8:=Lu.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&e5=x/\x≠0/\x≠e5:=by
  have hp:=bk.mp s x (X8 a6 m x hx);simpa[af,j3,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[l7,bb,aw,au] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact aw.mpr o
  . intro hx;have o:=aw.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o4 l
 have g:∀ t ∈ (B m).toFinset,j7 M_sub (l7 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=aw.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Kn j c2 c1 zs 1 (B m).toFinset (l7 M_sub (B m)) b2 g;have v:(B m).Nodup:=Dh a6 m c3
 have f:((B m).toFinset.filter (fun w=>h9 M_sub w=AC)) =
   ((B m).filter (fun w=>h9 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h9 M_sub w=AC)).card =
   ((B m).filter (fun w=>h9 M_sub w)).length:=by
  rw[f,bs (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (Y1 d1 d (le_refl 1))
def K3 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i2
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i2) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i2) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j9 e l) (beq len K))
       (beq (e6 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AF (motive:=fun _=>W i2) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i2)
       (AA (motive:=fun _=>W i2) []
        (K3 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i2) []
       (V9 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i2) []
         (V9 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i2) []
           (K3 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def y4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i2:=K3 h e K g M d (L1 AC d) 0 f 0 []
lemma kA (d c:W J):g7 (d++c)=g7 d+g7 c:=by
 induction d with
 | nil=>simp[g7]
 | cons w e ih=>change w.c+g7 (e++c)=(w.c+g7 e)+g7 c;omega
lemma Cq {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,f7 M c e w) (r:ℕ) (j:c.length<=r):(e6 d g).testBit r=AB:=by
 rw[m8];simp only[BD];intro w h;have i:=Mp (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,al,i,bi];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Kv {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,f7 M c e w) (h:e6 AB g=2^c.length - 1):e6 AC g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m8,bp] at o;obtain ⟨w,j,d⟩:=o;rw[m8,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Cq f r i,ap];simp[l]
lemma Kj {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,f7 M c d w) (g:∀ w ∈ f,f7 M c d w) (e:e6 AC (l++p)=2^c.length - 1):lor (e6 AC l) (e6 AC f)=2^c.length - 1:=by
 apply ao;intro r;change ((e6 AC l)|||(e6 AC f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,A9,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[m8,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(e6 AC f).testBit r=AC:=by
      rw[m8,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Cq h r j,Cq g r j,ap];simp[q]
lemma hH {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,f7 M l c w) (s:∀ w ∈ q,f7 M l c w) (v:(p++q).length<=K+1) (hg:(l5 K c - g7 (p++q))&&&j6 c.length=j6 c.length):(l5 K c - g7 p)&&&j6 c.length=j6 c.length:=by
 have y:=W8 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,f7 M l c w:=fun w hw=>by
  rcases bh.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=Q5 o (by omega);have i:=Q5 m (by simp at v;omega)
 have h:=o3 c.length (l5 K c) (g7 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=o3 c.length (l5 K c) (g7 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[B8 c.length _ h.1] at hg;rw[B8 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:j2 p e<=j2 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[j2]
  | cons w ws ih=>simp only[ca,j2];exact Nat.add_le_add_left ih _
 omega
lemma Kk {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,f7 M d lanes w)->R3 M c3 (c.reverse++l2)=AC->B5 (2^d.length - 1) (j6 lanes.length) (l5 K lanes) K (c.reverse++l2)=AC->(⟨0,l5 K lanes - g7 (c.reverse++l2),c.reverse++l2⟩:i2) ∈ K3 (2^d.length - 1) (j6 lanes.length) K c3 M s (L1 AC s) c.length (l5 K lanes - g7 c.reverse) (e6 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold B5 at v;simp only[af,cb,ble_eq,beq_eq,j3] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:e6 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kv t l
  unfold K3
  have h0:(!c.isEmpty&&beq (e6 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (j9 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (e6 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[n5];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,l5 K lanes - g7 c.reverse,c.reverse⟩:i2) ∈
   AA (motive:=fun _=>W i2) [] [⟨0,l5 K lanes - g7 c.reverse,c.reverse⟩]
    (AA
     (AA AC (j9 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (e6 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,f7 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:f7 M d lanes w:=t w (BF _ (List.mem_cons_self));have i:∀ x ∈ s,f7 M d lanes x:=fun x hx=>t x (BF _ (bR _ hx))
  have k1:∀ x ∈ c.reverse++l2,f7 M d lanes x:=fun x hx=>by
   rcases bh.mp hx with ha | hl
   . exact g x ha
   . exact t x (BF _ (z.subset hl))
  have h:=v;unfold B5 at h;simp only[af,cb,ble_eq,beq_eq,j3] at h
  have m:e6 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kv k1 l
  rw[jX AC (w::s)];unfold K3;simp only[bh];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[br,aF] at h4;rw[AL,bh] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (e6 AC c.reverse) (e6 AC s)=2^d.length - 1 :=
    Kj hsub' g i m
   simp only[a1,j,BZ]
   have hnd':((c.reverse++s).map J.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map J.tt)
   have hwf':∀ x ∈ c.reverse++s,f7 M d lanes x:=fun x hx=>by
    rcases bh.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=AC:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aN] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:g7 (w::c).reverse=g7 c.reverse+w.c:=by
    rw[az,kA];change g7 c.reverse+(w.c+0)=_;omega
   have e2:sub (l5 K lanes - g7 c.reverse) w.c =
     l5 K lanes - g7 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,f7 M d lanes x:=fun x hx=>by
    rw[az,bh,BR] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,f7 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(l5 K lanes - g7 (w::c).reverse)&&&j6 lanes.length =
     j6 lanes.length:=by
    apply hH o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (e6 AC c.reverse) w.s1=e6 AC (w::c).reverse:=by
    rw[az,A9];change (e6 AC c.reverse)|||w.s1=(e6 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (e6 AC (w::c).reverse) (e6 AC s)=2^d.length - 1:=by
    apply Kj hsub' o i;rw[q];exact m
   simp only[y,n5,↓reduceIte,Fa,e2,j3,a2,BZ,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[az,ay] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,f7 M d lanes x:=by
    simpa[az,ay] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma iO {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:C7 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,a5 p.1 A (p.2 - 1)) (k1:(y4 c2 j f K k2 M m).all (fun s=>!f8 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a7 M A K k2:=by
 have m1:=b2;unfold C7 at b2
 simp only[af,cb,beq_eq,ble_eq,j3,v7,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=w9 M d (AH j5)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Do M d (AH j5)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (g3 p.1) (g9 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i8&&&p.1:=by
   rw[l1,bf,bg M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,f7 M a1 c w:=fun w hw=>Y4 (x w hw);apply Md m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bt.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - g7 l,l⟩:i2) ∈ y4 c2 j f K k2 M m:=by
  unfold y4;rw[d3,r,t]
  have h1:=Kk p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g7,e6] using h1
 have c3:∀ w ∈ l,f7 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o4 d2
 have p1:l.length<=K+1:=by
  have:=p5 htr';rw[bs e1,bu] at this;omega
 have o0:=W8 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=Q5 c3 (by omega)
 have z:=o3 c.length (l5 K c) (g7 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:o8 (fun t2=>l7 t2 A) c K 1 (f - g7 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have h7:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,l7 (c.getD g (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=au.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bf,bg M _,h7.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Lr (avM_fn:=fun t2=>l7 t2 A) s0 r2 h3 o K AC 0
  (f - g7 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - g7 l,l⟩ c1;change !f8 M d a2 c2 j K AC 0 (f - g7 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:f5 M c f i e g K d=AC) (m:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:(y4 i e g K j M (m3 M c d A)).all (fun s=>!f8 M c f i e K AC s.ls s.pz s.ws)=AC):a7 M A K j :=
 iO (Dj l) m h
lemma f6 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:f5 M c f i e g K d=AC) (l:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:(y4 i e g K [] M (m3 M c d A)).all (fun s=>!f8 M c f i e K AC s.ls s.pz s.ws)=AC):a5 M A K :=
 Cp (d9 j l h)
lemma m4 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:f5 M c f i e g K d=AC) (m:∀ p ∈ d,c4 p.1 (p.2 - 1)) (h:(y4 i e g K [] M (m3 M c d a6)).all (fun s=>!f8 M c f i e K AC s.ls s.pz s.ws)=AC):c4 M K :=
 Lo (f6 j (fun p l=>hQ (m p l)) h)
abbrev F1 (cell target ngoal m60 guard k:ℕ) (s:i2):aa :=
 !f8 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev K8 (cell target ngoal m60 guard k:ℕ) (q:aa×i2):aa :=
 !f8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (y4 M60 GD BI K req M (m3 M T L A)).all (F1 M T NG M60 GD K)
lemma jR {K v t:ℕ} {g:W ℕ} (b0:f5 e5 i8 t v 0 0 K []=AC) (y:a6.all (fun x=>(land x e5==x)&&(x != 0)&&(x != e5))=AC) (a2:(y4 v 0 0 K [] e5 (m3 e5 i8 [] a6)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a7 e5 (B m) K (B m)):c4 e5 K:=by
 have c:=Dj (A:=a6) b0;have a0:=c;unfold C7 at c
 simp only[af,cb,beq_eq,ble_eq,j3,v7,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=w9 e5 i8 (AH j5)
 have i:∀ w ∈ m3 e5 i8 [] a6,f7 e5 r [] w :=
  fun w hw=>Y4 (k w hw)
 apply Lo;apply Cp;apply Md a0 a9;intro l hl zs hz hp;obtain ⟨d,j⟩:=bt.mp hl;have p:l.Sublist (m3 e5 i8 [] a6):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - g7 l,l⟩:i2) ∈
   y4 v 0 0 K [] e5 (m3 e5 i8 [] a6):=by
  unfold y4
  have h1:=Kk (lanes:=[]) b1 (fun _ h=>by cases h)
   (m3 e5 i8 [] a6) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,j6,l5] using z)
  rw[q];simpa[g7,e6,j6,l5] using h1
 have h:=bk.mp a2 ⟨0,0 - g7 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact gU y (a1 m hm) zs hz hp
abbrev cw:=[(15270936590,9)]
abbrev cx:=[(16361717775,10)]
abbrev cy:=[(453097179,11)]
abbrev cz:=[(11448363,9)]
abbrev da:=[(46903590955,10)]
abbrev db:=[(46182346795,10)]
abbrev dc:=[(32715696000,10)]
abbrev dd:=[(238551054,8)]
abbrev de:=[(234881934,8)]
abbrev df:=B 4093
abbrev dg:=B 4094
abbrev dh:=B 4087
abbrev di:=B 3839
abbrev dj:=B 4063
abbrev dk:=B 3967
abbrev dl:=B 4079
abbrev dm:=B 4031
abbrev dn:=B 2047
abbrev dp:=B 4091
abbrev dq:=B 2039
abbrev dr:=B 3071
abbrev ds:=B 3838
abbrev dt:=B 3837
abbrev du:=B 3583
abbrev dv:=B 2031
abbrev dw:=B 2045
abbrev dx:=B 3831
abbrev dy:=B 3835
abbrev dz:=B 3823
abbrev ea:=B 4030
abbrev eb:=B 4023
abbrev ec:=B 3807
abbrev ed:=B 3063
abbrev ee:=B 2046
abbrev ef:=B 3966
abbrev eg:=B 3551
abbrev eh:=B 2015
abbrev ei:=B 3965
abbrev ej:=B 3959
abbrev ek:=B 3069
abbrev el:=B 3999
abbrev em:=B 4029
abbrev en:=B 3935
abbrev eo:=B 2043
abbrev ep:=B 4015
abbrev er:=B 3582
abbrev es:=B 3581
abbrev et:=B 3575
abbrev eu:=B 3039
abbrev ev:=B 3055
abbrev ew:=B 3951
abbrev ex:=B 3567
abbrev ey:=B 3070
abbrev ez:=B 4027
abbrev fa:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fb:=8726282760
abbrev fc:=34905131040
abbrev fd:=1090785345
abbrev fe:=1056964608
abbrev ff:=67645734912
abbrev fg:=2181570690
abbrev fh:=17452565520
abbrev fi:=0xfffffffffffffffffffffffff
abbrev fj:=0x7fffffffffffffff
abbrev fk:=4363141380
abbrev fl:=16515072
abbrev fm:=51266715695
abbrev fo:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fp:=0x7ffffffffffffffffffffffff
abbrev fq:=258048
abbrev fs:=0xffffffffffffffff
abbrev ft:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fu:=46182346795
abbrev fv:=0x820820820820820820820820820820820820820820820820820820820820820820820
abbrev fw:=67612438400
abbrev fx:=0xffffffffffffffffffffffff
abbrev fy:=0x20820820820820820820820820820820820820820820820820820820820820820
abbrev fz:=66521915261
abbrev ga:=63366479611
abbrev gb:=0x7ffffffff
abbrev gc:=0x20820820820
abbrev gf:=16361717775
abbrev gg:=453097179
abbrev gh:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gi:=0x820820820820
abbrev gj:=0x20820820
abbrev gk:=66537906045
abbrev gl:=64356331520
abbrev gm:=50164067200
abbrev gn:=33814343711
abbrev gp:=0x820820820
abbrev gq:=0x820820
abbrev gr:=0x20820820820820820820820820820820820820820820
abbrev gu:=32723435550
abbrev gv:=503441310
abbrev gw:=460173339
abbrev gx:=66521665405
abbrev gy:=59466097987
abbrev gz:=46182346752
abbrev ia:=42013556739
abbrev ib:=29444124699
abbrev ic:=15270936590
abbrev ie:=1056698240
abbrev ig:=67628433470
abbrev ii:=0xfffffffff
abbrev ij:=990101243
abbrev ik:=62159822400
abbrev il:=9253158956
abbrev im:=15032443776
abbrev io:=255652815
abbrev ip:=234939278
abbrev iq:=494262109
abbrev ir:=44722028544
abbrev it:=44711280681
abbrev iu:=63250341888
abbrev iv:=46903590955
abbrev iw:=15036113792
abbrev ix:=0x820820820820820820820820820820820820
abbrev iy:=452986587
abbrev iz:=9253378748
abbrev ja:=61203521145
abbrev jb:=60129775104
abbrev jc:=45801799722
abbrev jd:=32723558400
abbrev je:=32715694080
abbrev jf:=19629342738
abbrev jg:=0x820820820820820
abbrev jh:=238551054
abbrev ji:=234939264
abbrev jj:=49085153325
abbrev jk:=44023582761
abbrev jl:=0x820820820820820820
abbrev jm:=0x20820820820820
abbrev jn:=503441280
abbrev jo:=63250345600
abbrev jp:=47982840576
abbrev jq:=45108166698
abbrev jr:=37583364099
abbrev js:=11998593024
abbrev jt:=0x20820
abbrev ju:=973319808
abbrev jv:=369190272
abbrev jw:=65431392000
abbrev jx:=58384753920
abbrev jy:=44034330624
abbrev jz:=27924103194
abbrev ka:=15270936576
abbrev kb:=419532825
abbrev kc:=402695235
abbrev kd:=374956032
abbrev ke:=374865942
abbrev kf:=0xfffff
abbrev kg:=8598982696
abbrev kh:=1006882560
abbrev ki:=0xffffffff
abbrev kj:=11448363
abbrev kk:=57311003969
abbrev kl:=46171077355
abbrev km:=44023585344
abbrev kn:=28353495066
abbrev ko:=23997276160
abbrev kp:=15267323904
abbrev kq:=15267266574
abbrev kr:=426088025
abbrev ks:=419534400
abbrev kt:=323825683
abbrev ku:=251720655
abbrev kv:=184594443
abbrev kw:=153354249
abbrev kx:=0x3fffffffffffff
abbrev ky:=9227684480
abbrev kz:=732692523
abbrev la:=469878528
abbrev lc:=323747859
abbrev ld:=61069295616
abbrev lf:=61069066240
abbrev lg:=54767428675
abbrev lh:=47244823296
abbrev li:=27263078425
abbrev lj:=15036112896
abbrev lk:=15036055566
abbrev ll:=9210911292
abbrev lm:=6444023814
abbrev ln:=6442475904
abbrev lp:=102236166
abbrev lq:=49073359725
abbrev lr:=32715696000
abbrev lu:=27263078400
abbrev lv:=26843648025
abbrev lw:=15036055552
abbrev lx:=12888096768
abbrev ly:=8599050936
abbrev lz:=6444048384
abbrev ma:=834928689
abbrev mb:=511303710
abbrev md:=477218560
abbrev me:=167813130
abbrev mf:=6922266
abbrev mg:=0xfffffffffffffff
abbrev mh:=65431146300
abbrev mi:=62159818809
abbrev mj:=62159588985
abbrev ml:=53435436145
abbrev mm:=48330178605
abbrev mn:=47256174636
abbrev mo:=47244643072
abbrev mq:=44711283264
abbrev mr:=32723435520
abbrev ms:=28353495040
abbrev mt:=27924209664
abbrev mu:=23997186070
abbrev mv:=19629416448
abbrev mw:=18538823697
abbrev mx:=1040445312
abbrev my:=956305017
abbrev mz:=889195893
abbrev na:=869007411
abbrev nd:=469763840
abbrev nf:=436315802
abbrev ng:=238551950
abbrev nh:=184595147
abbrev ni:=184595136
abbrev nj:=0x9658a8a28a28a28a28a27a28a28a288a39258e38e69a69a69a69a59639669a6965965
abbrev nl:=0x7ffffffffffffffffffffff
abbrev nm:=11537196
abbrev nn:=0x28a279e6968aa9aa28e49249679e79e69a69679e7a289e79e88e7a23a279e7963
abbrev np:=8707899404
abbrev nq:=7653818371
abbrev nr:=939757056
abbrev ns:=939527736
abbrev nt:=65431392060
abbrev nv:=64340868859
abbrev nx:=61218459705
abbrev ny:=57318606145
abbrev nz:=47982837760
abbrev oa:=419534425
abbrev ob:=402695426
abbrev oc:=318846163
abbrev od:=289669137
abbrev oe:=28353601562
abbrev og:=15267267456
abbrev oh:=11814089408
abbrev oi:=58254
abbrev oj:=3728256
abbrev ok:=0x20820820820820820820
abbrev ol:=9814708224
abbrev oo:=9219299900
abbrev oq:=511305600
abbrev os:=486659933
abbrev ot:=436314138
abbrev ou:=426086425
abbrev ov:=151032384
abbrev ow:=108186
abbrev ox:=100663686
abbrev oy:=6817434
abbrev oz:=2928651
abbrev pc:=2883595
abbrev pe:=0x3ffff
abbrev pf:=62292467712
abbrev pg:=55170080768
abbrev ph:=50478382063
abbrev pk:=49392126894
abbrev pl:=47244823340
abbrev pm:=46170901227
abbrev pn:=45097331370
abbrev po:=32715696030
abbrev pp:=30534647808
abbrev pr:=30534533120
abbrev ps:=28353603200
abbrev pt:=25106358275
abbrev pu:=0x20820820820820820
abbrev pv:=5058579
abbrev pw:=973316154
abbrev py:=971247225
abbrev ra:=822287424
abbrev rb:=698616384
abbrev rc:=587406008
abbrev rd:=511303680
abbrev re:=436315776
abbrev rf:=410035456
abbrev rg:=391999511
abbrev rh:=369100182
abbrev ri:=318844947
abbrev rj:=201327372
abbrev rk:=187478027
abbrev rl:=187432971
abbrev rm:=184550091
abbrev rn:=167772810
abbrev ro:=100745884
abbrev rp:=9186250752
abbrev rq:=8707985436
abbrev rr:=10915881
abbrev rs:=64340868800
abbrev rt:=62174760960
abbrev ru:=61069295672
abbrev rv:=58392051714
abbrev rx:=57310971201
abbrev ry:=49392315264
abbrev rz:=47256357632
abbrev sc:=46182170667
abbrev sd:=45801971712
abbrev se:=45097328640
abbrev sf:=44722028585
abbrev sg:=40936448256
abbrev sh:=3993615
abbrev si:=3195648
abbrev sj:=30541987840
abbrev sk:=27924211328
abbrev sl:=27924209690
abbrev sn:=24032313346
abbrev so:=2396169
abbrev sp:=20803788803
abbrev sq:=15267324800
abbrev sr:=15036056448
abbrev ss:=15032442880
abbrev su:=13089374208
abbrev sv:=0x238e38e38e39a59659a69a59a69249249248269a48e4
abbrev sw:=886259712
abbrev sx:=872418612
abbrev sy:=869216307
abbrev s2:=749734656
abbrev s3:=704815146
abbrev s4:=460175067
abbrev s5:=436209306
abbrev s6:=409247747
abbrev s7:=352322901
abbrev s8:=234881934
abbrev s9:=204473088
abbrev ta:=0x3cd25054f0cc5411c44c354019649539921c51b098
abbrev tb:=9236381756
abbrev tc:=9227618944
abbrev td:=9210694204
abbrev te:=8691122204
abbrev tf:=8640335896
abbrev tg:=7190235
abbrev th:=3670926
abbrev ti:=104025
abbrev tj:=0xc45566dc
abbrev tk:=62159588928
abbrev tm:=61203287673
abbrev tn:=57797512565
abbrev tp:=53016036416
abbrev tq:=52613553265
abbrev tr:=50925592
abbrev ts:=50401944
abbrev tu:=48318569325
abbrev tv:=47994372096
abbrev tw:=47982840620
abbrev tx:=47256177408
abbrev ty:=46903767040
abbrev tz:=46182173419
abbrev ua:=45108338688
abbrev ub:=44034162688
abbrev uc:=43620761640
abbrev ud:=40358903845
abbrev ue:=38177484800
abbrev uf:=27917395584
abbrev ug:=27262976025
abbrev uh:=20724842515
abbrev ui:=15270993934
abbrev uj:=11814088704
abbrev uk:=10740080640
abbrev ul:=0x863965965967a27a69a69a69a639689a8a28
abbrev um:=0x6537166d5
abbrev uo:=973319866
abbrev uq:=903086133
abbrev ur:=855641331
abbrev ut:=839065600
abbrev uu:=721596459
abbrev uv:=646662784
abbrev uw:=503318430
abbrev ux:=453095451
abbrev uy:=419432000
abbrev uz:=410027264
abbrev va:=409240641
abbrev vb:=402695424
abbrev vc:=3994575
abbrev vd:=3727360
abbrev ve:=369188864
abbrev vf:=3461965
abbrev vg:=318846144
abbrev vh:=306708498
abbrev vi:=1597824
abbrev vj:=137666883
abbrev vk:=117985932
abbrev vl:=0xfffffffffffffffffffffffffffffffffff
abbrev vm:=9143785984
abbrev vn:=162279
abbrev vo:=1040445374
abbrev vp:=1022611200
abbrev vq:=0x238e19259659e79269a79e78e28e58e6
abbrev vr:=0x20820820820820820820820820820820
abbrev vs:=6657625
abbrev vt:=4792338
abbrev vu:=3727374
abbrev vv:=2662410
abbrev vw:=1573254
abbrev vx:=15445632
abbrev vy:=14913024
abbrev vz:=12249984
abbrev wc:=11983725
abbrev wd:=0x248e38e39659659659648a5924924
abbrev we:=0x20820820820820820820820820820
abbrev wf:=973082298
abbrev wg:=971480697
abbrev wh:=956538432
abbrev wi:=906194304
abbrev wj:=835129344
abbrev wk:=822086769
abbrev wl:=766771245
abbrev wm:=749734700
abbrev wn:=596377635
abbrev wo:=587345955
abbrev wp:=503439390
abbrev wq:=419432025
abbrev wr:=419430425
abbrev wt:=410289473
abbrev wu:=357826581
abbrev wv:=221511693
abbrev ww:=218104653
abbrev wx:=178923
abbrev wy:=151031817
abbrev wz:=66537656189
abbrev xb:=66537652285
abbrev xc:=64340865083
abbrev xd:=62174527488
abbrev xe:=60144222208
abbrev xf:=56237262080
abbrev xg:=54526156800
abbrev xh:=54525952050
abbrev xi:=54089786368
abbrev xj:=53435433009
abbrev xk:=52613383233
abbrev xl:=52613350465
abbrev xm:=50466061295
abbrev xn:=50176125870
abbrev xo:=50175934510
abbrev xp:=49404373934
abbrev xq:=49392315310
abbrev xr:=48330362925
abbrev xt:=47994372140
abbrev xu:=47256354860
abbrev xv:=47256177452
abbrev xw:=47244643116
abbrev xx:=46171074603
abbrev xy:=45801802410
abbrev xz:=45097331328
abbrev ya:=45067
abbrev yc:=44711448617
abbrev yd:=41886154791
abbrev ye:=37717540867
abbrev yf:=37581004867
abbrev yg:=33806217247
abbrev yh:=32723560320
abbrev yi:=30534647836
abbrev yj:=29451202587
abbrev yk:=29451202560
abbrev yl:=28998217755
abbrev ym:=28360310784
abbrev yn:=28353601536
abbrev yo:=27924104858
abbrev yp:=27924103168
abbrev yq:=27917393920
abbrev yr:=25769903616
abbrev yu:=25088061463
abbrev yv:=24032354304
abbrev yw:=23991510400
abbrev yx:=23622321558
abbrev yy:=20406153235
abbrev yz:=19332071442
abbrev za:=16110059535
abbrev zb:=15267267470
abbrev zd:=10905190410
abbrev ze:=0x9a69a69e39228659658a59248a6
abbrev zf:=0x88a849786
abbrev zg:=0x820820820820820820820820820
abbrev zh:=0x6c12426130151941da71f1212a0
abbrev zi:=0x5cb48a4c95867456046436c1700
abbrev zj:=0x40e102288
abbrev zk:=0x3cd3106c160464368224718a01c
abbrev zl:=0x11000f0cc15170a6096c674b495
abbrev zm:=9177315
abbrev zn:=2929355
abbrev zo:=2884299
abbrev zp:=2622090
abbrev zq:=9194129980
abbrev zr:=9186050088
abbrev zt:=9160559232
abbrev zu:=8691204096
abbrev zv:=8598323244
abbrev zw:=8590475904
abbrev zx:=8590475264
abbrev zy:=8590137912
abbrev zz:=8590072488
abbrev L0:=83972636
abbrev L7:=79059
abbrev L8:=6445637888
abbrev St:=6445637632
abbrev aa0:=58240
abbrev aa1:=203889
abbrev aa2:=158080
abbrev aa3:=11717376
abbrev aa4:=112347
abbrev aa5:=1056444350
abbrev aa6:=10383399
abbrev aa7:=1006636860
abbrev aa8:=1005326075
abbrev aa9:=0x8618618e38e38e38e3861861
abbrev ab0:=0x820820820820820820820820
abbrev ab1:=0x70d6506cf60c2811c4243180
abbrev ab2:=0x4d959c55b5dd
abbrev ab3:=0x40e102288594
abbrev ab4:=0x4d11000f0cc64770a6096c6
abbrev ab5:=0x218a49a69a69a69a19229a5
abbrev ab6:=0x20820820820820820820820
abbrev ab7:=971480640
abbrev ab8:=971477049
abbrev ab9:=922975735
abbrev ac0:=905973174
abbrev ac1:=886046772
abbrev ac2:=855850227
abbrev ac3:=771754926
abbrev ac4:=754977645
abbrev ac5:=704817792
abbrev ac6:=637749888
abbrev ac7:=54093
abbrev ac8:=453097152
abbrev ac9:=436207642
abbrev ad0:=410034178
abbrev ad1:=402753024
abbrev ad2:=285282321
abbrev ad3:=221512525
abbrev ad4:=187478720
abbrev ad5:=153354816
abbrev ad6:=137363714
abbrev ad7:=134258946
abbrev ad8:=134217986
abbrev ad9:=118050836
abbrev ae0:=101269532
abbrev ae1:=101188236
abbrev ae2:=100680332
abbrev ae3:=0x8a07516906cf60c288102
abbrev ae4:=9850917
abbrev ae5:=6923930
abbrev ae6:=6923904
abbrev ae7:=6922240
abbrev ae8:=3728270
abbrev ae9:=1835463
abbrev af0:=183040
abbrev af1:=145635
abbrev af2:=104000
abbrev af3:=0x269a49e49249a18e29a6
abbrev af4:=0x239669a48628a48a4926
lemma i5:a6.all (fun x=>(Nat.land x e5==x)&&(x != 0)&&(x != e5))=AC:=by decide +kernel
lemma i7:a6.Nodup:=by decide +kernel
abbrev fW:List (ℕ×ℕ):=[]
abbrev fX:=[(vd,5)]
abbrev fY:List (ℕ×ℕ):=[]
abbrev eJ:List (ℕ×ℕ):=[]
abbrev eK:List (ℕ×ℕ):=[]
abbrev eL:=[(ov,5),(ad1,5),(uy,5)]
abbrev eM:=[(lj,8),(vi,4),(lz,5),(vd,5),(lw,5),(si,5),(oj,7),(lx,5)]
abbrev eN:=[(sh,10)]
abbrev eO:List (ℕ×ℕ):=[]
abbrev eP:=[(im,7),(oj,7),(sr,6),(lx,5),(si,5),(ln,5),(ss,5),(vd,5),(lz,5),(vi,4)]
abbrev eQ:=[(vw,4)]
abbrev eR:=[(zo,6),(ae9,5)]
abbrev eS:List (ℕ×ℕ):=[]
abbrev eT:=[(od,5),(6391296,5),(vs,8),(ou,8),(6389784,4),(4526097,4)]
abbrev eU:=[(ae7,5),(yz,5),(7188507,9),(mt,8),(27269632025,10),(vt,5),(mf,7),(jz,7),(lc,7),(vh,4),(pv,7),(od,5),(yp,5)]
abbrev eV:=[(yj,12)]
abbrev eW:List (ℕ×ℕ):=[]
abbrev eX:=[(ms,5)]
abbrev eY:=[(nd,5),(436314112,5),(la,7),(ve,5),(re,7)]
abbrev Oi:=[(af0,5),(ln,5),(aa2,5),(aa0,5),(mo,4),(im,7)]
abbrev Oj:=[(lp,5),(lm,5),(lx,5),(ic,9),(lj,8),(238608398,9)]
abbrev Ok:=[(ui,11)]
abbrev Ol:=[(sh,10)]
abbrev Om:=[(vw,4)]
abbrev On:=[(me,5),(pc,5),(vv,5),(so,5),(kw,5),(ya,5),(kv,7),(rl,7)]
abbrev Oo:=[(nz,4)]
abbrev Op:=[(la,6),(7456512,5)]
abbrev Oq:=[(vd,5),(vi,5),(si,5),(aa0,5)]
abbrev Os:=[(ka,8)]
abbrev Ot:=[(910,5),(aa0,5)]
abbrev Ou:=[(oy,7),(pc,5),(1235,5)]
abbrev Ov:=[(lk,7),(jh,7),(lw,5),(ms,5),(ac9,5),(jz,7),(kn,7),(mu,8)]
abbrev Ow:=[(lc,7),(mw,5),(jf,5),(yz,5)]
abbrev Ox:=[(pr,5),(mr,8),(kn,7),(jz,7),(mu,8)]
abbrev Oy:=cw
abbrev Oz:=[(rm,6),(kv,6),(ni,6),(45771,6)]
abbrev Pa:=[(mu,8),(kn,6),(kq,6),(mr,8),(ic,8),(pr,5),(lw,5)]
abbrev Pb:=[(ot,7)]
abbrev Pc:=[(369098774,5),(119304199,8),(kt,8),(5767190,5),(ve,5),(pv,7),(kd,7),(ke,7)]
abbrev Pd:=[(mv,5),(jf,5),(yy,8),(mu,8),(ko,8),(7518056455,8),(rg,10)]
abbrev Pe:=[(si,5),(s9,5)]
abbrev Pf:List (ℕ×ℕ):=[]
abbrev Pg:=[(44023417449,4)]
abbrev Ph:=[(zm,4),(44034165312,6),(zo,6),(sc,8),(pm,6)]
abbrev Pi:=[(md,8),(ad3,8),(wu,6),(494260253,9),(vf,8),(5591061,4),(3461133,6)]
abbrev Pj:=[(kr,10)]
abbrev Pk:=[(od,5),(so,5),(kw,5)]
abbrev Pl:=[(ou,9)]
abbrev Pm:=[(vf,8),(426088000,7),(wu,6),(ou,8),(wv,6),(ad3,8),(md,7),(477216796,6)]
abbrev Pn:=[(kd,6)]
abbrev Po:=[(jf,5),(me,5),(ot,6),(kn,6)]
abbrev Pp:=[(ko,7),(mr,7),(sj,7),(vd,5),(je,8)]
abbrev Pq:=[(ko,8)]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Ps:=[(pp,6),(yn,6),(ko,7),(mt,6),(lj,6),(ka,6),(kp,6),(mr,7),(rd,7),(sj,7),(ym,5),(30072225792,5)]
abbrev Pt:=[(kd,6),(sl,9),(sj,7),(sh,9),(gf,10),(7188507,9),(vt,5),(yp,5),(lz,5),(wu,6),(ke,6),(kt,8),(2928640,5),(ae7,5),(1863687,7),(mf,7),(vu,7),(26850201625,8),(31632773149,11),(jd,9),(yk,9)]
abbrev Pu:=[(1597446,5),(ae7,5),(vu,8),(mf,8),(5767190,5),(kd,7),(ke,7)]
abbrev Pv:=[(mb,11)]
abbrev Pw:=[(aa0,5),(910,5),(49932,5),(24966,5)]
abbrev Px:=[(1235,5),(oa,8),(L7,7),(ni,8),(iy,9),(oc,9),(af2,4),(ov,5)]
abbrev Py:=[(oc,8),(74898,5),(uy,5),(re,7),(oa,9),(ow,8),(iy,9)]
abbrev Pz:=[(mw,5),(kb,7),(lv,6),(ad2,5)]
abbrev Qa:=[(74898,5),(ac8,8),(nf,8),(L7,8),(iy,9),(nh,9)]
abbrev Qb:=[(ov,5),(aa4,8),(nh,8),(ks,8),(iy,9),(nf,9),(af2,5)]
abbrev Qc:=[(s5,6),(rm,6),(ti,6),(45771,6),(74898,5),(iy,8),(vg,6),(99864,5),(uy,5),(ov,5),(ad1,5),(50344128,5),(12483,5),(1235,5),(ks,7),(L7,7),(ow,7),(ni,7),(re,6)]
abbrev Qd:=cy
abbrev Qe:=[(ol,5),(60144451584,7),(jy,7),(lu,7),(ld,7),(xd,8)]
abbrev Qf:=[(37590282240,6)]
abbrev Qg:=[(lf,5),(xe,5),(rt,10),(gz,9),(iu,9),(ir,7),(55630049280,9),(ue,7),(xg,6),(43631247360,5)]
abbrev Qh:=[(gz,10)]
abbrev Qi:=[(gz,10)]
abbrev Qj:=[(gz,9),(js,8),(sd,8),(ir,8)]
abbrev Qk:=[(ty,11)]
abbrev Ql:=[(iu,10)]
abbrev Qm:=[(11814043648,5),(ue,7),(js,7),(gz,9),(sd,7),(29444124672,9),(iu,9),(rt,10),(ir,7),(ms,5),(se,5),(xg,6),(20724920320,8)]
abbrev Qn:=[(kt,9),(kb,8),(oz,8),(rl,7),(pc,5),(rk,9),(wr,5)]
abbrev Qo:=dd
abbrev Qp:=[(th,7),(lp,5),(rn,5),(ox,5),(jh,7),(zp,5)]
abbrev Qq:=[(ox,5),(910,5)]
abbrev Qr:=de
abbrev Qs:=[(ip,9),(ji,7),(29127,8),(nh,9),(251659215,9)]
abbrev Qt:=[(ku,11)]
abbrev Qu:=[(jv,6),(s8,8),(la,6),(rj,5),(jn,9),(rh,6),(wp,8)]
abbrev Qv:=[(ku,11)]
abbrev Qw:=[(zn,10)]
abbrev Qx:=[(vc,11)]
abbrev Qy:=[(nf,9)]
abbrev Qz:=de
abbrev Ra:=de
abbrev Rb:=[(oi,7),(ji,7)]
abbrev Rc:=[(ip,9)]
abbrev Rd:=[(uw,9)]
abbrev Re:=[(jn,9)]
abbrev Rf:=[(jn,8),(rn,5),(re,6),(rh,6),(nd,5),(me,5),(ot,7),(s5,6)]
abbrev Rg:=[(oz,8)]
abbrev Rh:=[(ot,6),(mf,6),(kb,7),(lc,7),(rk,9),(4980755,5),(vh,5)]
abbrev Ri:=[(ux,9)]
abbrev Rj:=[(kt,9)]
abbrev Rk:=[(ri,6),(kv,6),(kw,5),(kt,8),(so,5),(kb,7)]
abbrev Rl:=[(oi,6),(ox,5),(ng,9),(jh,7),(ku,10),(zp,5),(kw,5),(me,5),(so,5),(pc,5),(ya,5),(lp,5),(rl,7),(rk,9),(vc,10)]
abbrev Rm:List (ℕ×ℕ):=[]
abbrev Rn:=[(rr,6)]
abbrev Ro:List (ℕ×ℕ):=[]
abbrev Rp:=[(lh,6)]
abbrev Rq:=[(nr,6)]
abbrev Rr:=[(pw,8),(nr,6),(ns,5),(wf,7),(ju,8)]
abbrev Rs:=[(mn,6),(xw,5),(nm,5)]
abbrev Rt:=[(jy,6),(xe,5),(42960158760,5),(rr,6),(14909496,5),(13045809,5),(15175737,8)]
abbrev Ru:=[(jj,10)]
abbrev Rv:=[(rb,6),(14683704,5),(ma,6)]
abbrev Rw:=[(ma,6),(rb,6),(14683704,5),(kz,8),(na,8),(15208122,7),(py,9)]
abbrev Rx:=[(kj,9),(sy,10),(xb,11),(nx,10),(ie,11)]
abbrev Ry:=[(ju,8)]
abbrev Rz:=[(jn,8)]
abbrev Sa:=[(mx,9),(lf,5),(jp,7),(iu,8)]
abbrev Sb:=dc
abbrev Sc:=[(42949839360,5),(jb,7),(ju,8),(iu,8)]
abbrev Sd:=[(ps,9)]
abbrev Se:=[(jo,10),(lr,10)]
abbrev Sf:=[(je,9),(iu,9)]
abbrev Sg:=[(ps,9)]
abbrev Sh:=[(it,6),(jc,6),(jq,6),(kz,8)]
abbrev Si:=[(jw,10)]
abbrev Sj:List (ℕ×ℕ):=[]
abbrev Sk:List (ℕ×ℕ):=[]
abbrev Sl:=[(lc,6),(ma,5),(wn,4)]
abbrev Sm:=[(jk,6),(it,6),(ol,4),(43620925440,4),(wy,4)]
abbrev Sn:=[(it,6),(jk,6),(ld,6),(ru,7),(li,8),(yc,7)]
abbrev So:=[(mq,6),(jb,6),(ks,7)]
abbrev Sp:=[(km,7),(jb,7)]
abbrev Sq:=[(lu,7),(ld,7)]
abbrev Sr:=[(ld,6),(44711280640,4),(tk,7),(wh,7),(ra,4),(mq,6),(ks,6),(jb,6),(lu,6)]
abbrev Ss:=[(ju,7),(45801974400,7),(iu,8),(jb,6)]
abbrev Su:=[(iu,8),(jv,6),(yw,7),(jb,6),(jp,6),(ld,6),(gm,9),(jw,9),(ju,7),(kh,7),(lf,5),(jo,9)]
abbrev Sv:=[(oe,9)]
abbrev Sw:=[(li,9)]
abbrev Sx:=[(kv,8)]
abbrev Sy:=[(kb,8)]
abbrev Sz:=[(mw,5),(ug,6),(ya,5),(me,5),(kb,7),(kv,7),(oe,8)]
abbrev Ta:=dc
abbrev Tb:=dc
abbrev Tc:=[(kp,6),(ji,7),(jp,7),(og,7)]
abbrev Td:=[(jp,6),(nz,4),(ln,5),(im,7),(kp,7),(13086277632,5)]
abbrev Te:=[(im,8)]
abbrev Tf:=[(ji,8)]
abbrev Tg:=[(og,6),(jp,6),(ln,5),(ss,5),(af0,5),(ji,7),(im,7)]
abbrev Th:=[(gm,10)]
abbrev Ti:=[(je,9)]
abbrev Tj:=[(sq,8),(og,6),(jw,9),(ld,6),(yn,6),(jb,6),(jv,6),(uf,6),(jn,8)]
abbrev Tk:=[(s5,6),(jv,6),(74898,5),(ow,7),(nd,5),(la,7),(rh,6),(ip,9)]
abbrev Tl:=[(ox,5),(rj,5)]
abbrev Tm:=[(kh,8),(ow,7),(wi,7),(ac0,7),(ip,9),(gv,10),(ac3,7)]
abbrev Tn:=[(s9,5)]
abbrev To:=[(jb,6),(aa1,5),(km,6),(237177,7)]
abbrev Tp:=[(jp,6),(sx,5),(aa7,7)]
abbrev Tq:=[(aa7,7),(my,8),(mq,6),(mz,8),(lq,9),(mh,9),(ac4,7)]
abbrev Tr:=[(sk,9),(tg,10)]
abbrev Ts:=[(zn,9),(oh,9)]
abbrev Tt:=[(sl,9),(tg,10)]
abbrev Tu:=[(ti,7),(jb,7),(jk,7),(yr,5),(lv,7),(km,7)]
abbrev Tv:=[(gz,9),(ja,10)]
abbrev Tw:=[(ja,10)]
abbrev Tx:=[(ma,5),(630456357,4),(ac1,4)]
abbrev Ty:=[(aa1,4)]
abbrev Tz:=[(ud,5),(698613801,5),(ub,5),(it,6),(xt,7),(ir,6),(wl,7)]
abbrev Ua:=[(lh,6),(oi,7),(pn,7)]
abbrev Ub:=[(lk,7),(kq,6),(lm,5),(ka,7),(js,7)]
abbrev Uc:=[(ka,6),(js,6),(jh,7),(kq,7),(zd,5)]
abbrev Ud:=dd
abbrev Ue:=[(lk,7),(js,6),(jh,7),(234881038,5),(lw,5),(pc,5),(lm,5)]
abbrev Uf:=[(oi,7),(wx,7),(km,6),(lh,6),(vn,8),(kl,9),(xq,9),(16106189775,10)]
abbrev Ug:=[(xm,11)]
abbrev Uh:=cz
abbrev Ui:=cz
abbrev Uj:=cz
abbrev Uk:=[(gz,9)]
abbrev Ul:=[(oz,6),(9318435,5),(rr,5),(11182122,5)]
abbrev Um:=[(mn,5)]
abbrev Un:=[(ub,5),(jk,6),(se,5),(gz,8),(9318435,5),(kj,7),(jq,6),(37590282275,6)]
abbrev Uo:=db
abbrev Up:=[(lx,5),(si,5),(af0,5),(12884951808,5),(lh,7)]
abbrev Uq:=[(45108338730,9)]
abbrev Ur:=[(oz,8)]
abbrev Us:=[(gz,9)]
abbrev Ut:=cz
abbrev Uu:=[(ua,6),(jy,6),(3222024192,5),(uk,5),(10740039690,5),(vv,5),(jq,7),(kj,7)]
abbrev Uv:=db
abbrev Uw:=[(pf,9)]
abbrev Ux:=[(tg,10)]
abbrev Uy:=[(jy,6),(xx,7),(so,5),(sc,8),(798723,5)]
abbrev Uz:=db
abbrev Va:=[(uj,6),(jq,6),(oz,6),(jy,6),(jk,6),(ua,6),(xx,7),(kj,7)]
abbrev Vb:=[(uj,6),(jy,6),(lv,6),(jq,6),(ae5,8),(aa4,8),(fu,9),(km,6),(oy,6),(pv,6),(yl,9)]
abbrev Vc:=[(fw,11),(vo,11),(gx,11),(ga,12),(788724719,11),(ja,9),(ac2,10),(jb,6),(855850176,7)]
abbrev Vd:=[(jc,7)]
abbrev Ve:=[(uu,7),(ur,7),(lf,5),(mi,9),(rs,11),(46892321515,10),(xc,11),(uo,10),(956538489,10),(xy,8)]
abbrev Vf:=[(lq,10)]
abbrev Vg:=[(ja,10)]
abbrev Vh:=[(ur,7),(mz,7),(ri,7)]
abbrev Vi:=[(rr,5),(ac7,6),(ae4,4),(aa3,5),(nm,4),(vf,7)]
abbrev Vj:=[(jw,9),(ru,7),(kh,7),(sx,4),(mh,8)]
abbrev Vk:=[(mz,7),(mi,9),(it,6),(jk,6),(mj,9),(1023663997,10),(nt,10)]
abbrev Vl:=[(61069299200,9)]
abbrev Vm:=[(jw,10)]
abbrev Vn:=[(mh,9)]
abbrev Vo:=[(mj,9)]
abbrev Vp:=[(xj,6)]
abbrev Vq:=[(ml,8)]
abbrev Vr:=[(ml,6),(mz,7)]
abbrev Vs:=[(tn,8),(mh,8),(my,7),(it,6),(mq,6)]
abbrev Vt:=[(wk,5),(mi,9),(mz,7),(my,7),(jp,6),(jw,9),(km,6),(jb,6),(it,6),(gx,10),(ik,9),(kh,7),(tn,8),(ra,4),(39728601445,5),(40349206885,5),(56706993460,5),(tq,5)]
abbrev Vu:=[(kh,7),(md,7),(vy,5),(s2,5)]
abbrev Vv:=[(vs,8)]
abbrev Vw:=[(oa,8)]
abbrev Vx:=[(rr,5),(rb,5),(ma,5),(vy,5),(py,8),(oa,8),(ra,4),(ns,4),(ab7,8),(ab8,8),(15179385,8),(kr,9)]
abbrev Vy:=[(uw,9),(ke,7),(oy,7),(ng,9)]
abbrev Vz:=[(fz,12),(aa5,11),(iv,10),(wg,10),(sy,10),(kj,9),(766774125,8),(py,8),(ga,12)]
abbrev Wa:=[(sf,9)]
abbrev Wb:=[(vu,7),(jh,6),(mf,7),(rd,8)]
abbrev Wc:=da
abbrev Wd:=cw
abbrev We:=[(ir,8)]
abbrev Wf:=cx
abbrev Wg:=[(jc,6),(za,7),(ka,7),(ir,7),(40812150822,6)]
abbrev Wh:=[(jj,10)]
abbrev Wi:=cx
abbrev Wj:=[(jc,7),(wn,4),(it,7),(kz,7),(ir,6)]
abbrev Wk:=da
abbrev Wl:=cw
abbrev Wm:=[(sf,9)]
abbrev Wn:=cx
abbrev Wo:=cx
abbrev Wp:=[(jh,6),(js,6),(it,7),(kq,7)]
abbrev Wq:=da
abbrev Wr:=[(kz,7),(it,6),(jq,6),(ir,6),(wn,4),(ub,5),(xo,9),(wl,7),(jj,9),(iv,9)]
abbrev Ws:=[(51130368,5),(ad5,5),(2929344,7),(2396736,5),(2928640,5)]
abbrev Wt:=[(255590415,9)]
abbrev Wu:=cw
abbrev Wv:=[(jh,7),(kq,6),(pc,5),(lp,5),(kw,5),(rl,7)]
abbrev Ww:=dd
abbrev Wx:=cx
abbrev Wy:=cx
abbrev Wz:=cx
abbrev Xa:=[(kd,6),(oj,6),(ae6,6),(jn,8),(rd,7),(md,7),(7456512,5),(5857280,4)]
abbrev Xb:List (ℕ×ℕ):=[]
abbrev Xc:=[(za,7),(sc,8),(ir,6),(it,6),(kw,5),(gf,9),(yd,6),(mm,8)]
abbrev Xd:=[(jk,7)]
abbrev Xe:=[(xz,5),(174762,4)]
abbrev Xf:=[(ya,5),(af1,5),(wx,7),(jk,6),(pn,6)]
abbrev Xg:=[(jh,6),(ic,8),(kq,6),(su,5),(lm,5),(jj,9)]
abbrev Xh:=[(ic,8),(jh,6),(js,6),(iv,9),(119275527,5),(ir,6),(14176747533,6),(lk,6),(mn,5),(jq,6)]
abbrev Xi:=[(vp,8),(vz,7),(s2,5),(920346624,7),(vx,7),(oq,9)]
abbrev Xj:=[(ji,7),(kh,8)]
abbrev Xk:=[(jv,7),(ju,8)]
abbrev Xl:=[(mx,9)]
abbrev Xm:=[(kh,7),(vx,7),(jn,8),(s2,5),(vy,5),(sw,4),(kd,6),(vz,7)]
abbrev Xn:=cy
abbrev Xo:=cy
abbrev Xp:=cy
abbrev Xq:=cy
abbrev Xr:=[(iy,8),(nh,8),(oa,8),(oc,8),(kb,6),(ri,6),(ni,6),(rm,6),(ti,6),(vg,6),(s5,6),(ow,6),(aa4,8),(ac8,8),(nf,8),(ux,8)]
abbrev Xs:=[(vg,6),(my,7),(kb,6),(ns,4),(ra,4),(gg,10),(rm,6),(s5,6),(ti,6),(ow,6),(ni,6),(ri,6),(939753528,4),(174762,4),(wk,5),(ac5,4),(wo,4),(587204835,4),(s3,5),(nr,5),(af1,5),(aa1,4),(wx,7),(ur,7),(212211,7),(ju,7),(uu,7),(pw,7),(wh,7)]
abbrev Xt:=[(fm,11),(xo,9),(wx,7),(ur,7),(kj,7),(jv,6),(fw,11),(jq,6),(15441978,7),(rs,11),(mq,6),(my,7),(vx,7),(13578291,7),(323825664,6),(ke,6),(ju,7),(na,7),(kh,7),(iv,9),(49404370944,8),(pf,8),(gz,8),(aa6,7),(vn,7),(vz,7),(uq,7),(nx,9),(wg,10),(ie,10),(fu,10),(ij,11),(fz,12),(ae4,4),(ma,5),(ac1,4),(47256354816,6),(mi,9),(wc,8),(uu,7),(mz,7),(jc,6),(it,6)]
abbrev Xu:=[(2470,5),(910,5),(mo,4)]
abbrev Xv:=[(49932,5),(aa2,5),(tx,6),(ln,5),(iw,9),(24966,5),(oi,8),(2470,5),(6442451334,5),(pk,8),(sr,6),(910,5)]
abbrev Xw:=[(xp,12)]
abbrev Nb:=[(vd,5),(ss,5),(lz,5),(ln,5),(im,8),(lx,5),(oq,10),(kd,7),(jv,7),(je,8),(si,5)]
abbrev Nc:=cw
abbrev Nd:=cw
abbrev Nf:=cw
abbrev Ng:=cw
abbrev Nh:=[(xt,7),(ic,8),(lm,5),(su,5),(ke,6),(kq,6),(jh,6)]
abbrev Ni:=[(lq,10)]
abbrev Nj:=[(af0,5),(20805,4),(mo,4),(49932,5)]
abbrev Nk:=[(s7,6),(20805,4),(nd,5),(rj,5),(49932,5),(la,7),(lq,9),(tu,9)]
abbrev Nl:=[(ks,8)]
abbrev Nm:=[(oa,9)]
abbrev Nn:=[(os,10)]
abbrev No:=[(ti,6),(s7,6),(lh,6),(ac4,7),(ks,7),(kh,8),(mj,9),(ww,6)]
abbrev Np:=[(fz,12)]
abbrev Nq:=[(65447116800,10)]
abbrev Nr:=[(iq,11)]
abbrev Ns:=[(49085156205,11)]
abbrev Nt:=[(wz,12)]
abbrev Nu:=[(rz,9)]
abbrev Nv:=[(yi,7),(469878556,7),(jw,9),(pl,7),(tw,7)]
abbrev Nw:=[(jw,9),(jj,9),(xr,9),(os,9),(su,5),(pl,7),(nt,10),(lx,5),(tx,6)]
abbrev Nx:=[(kq,6),(jv,6),(ac7,6),(ic,8),(ww,6),(rg,9),(fm,11),(aa2,5),(2470,5),(lm,5),(si,5),(lz,5),(lx,5),(su,5),(wm,7),(rh,6),(117469639,7),(os,9),(385971671,9),(xr,9),(iw,9),(ip,9),(ig,11),(gk,13)]
abbrev Ny:=[(oy,6),(jz,6)]
abbrev Nz:=[(mb,9),(oq,9),(jw,9),(iv,9),(ic,8),(li,8),(kt,8),(os,9),(fw,11),(mi,9),(ik,9),(ae8,8),(oc,8),(nf,8),(62415,8),(11995755200,8),(ae5,8),(nh,8),(iy,8),(rs,11),(xc,11),(yg,11),(jd,9),(gg,10),(fm,11),(ph,12),(lv,6),(kd,6),(jp,6),(mq,6),(lh,6),(lc,6),(yo,7),(pv,6),(ke,6),(ug,6),(lu,6),(ir,6),(ml,6),(js,6),(53448278065,6),(tv,6),(ua,6),(ga,12),(gm,9),(yl,9)]
lemma c5:(((((((((((U (V 0x65854f48d040) me kw dg dg)&&(U (V 0x7cd88f10371b) jf me dg dg))&&((U (V 0x71b89b7db8597448c1) lf jf dn dg)&&(U (V 0x65d7e3) ms lf dk dn)))&&((U (V 0x39935c3db81f822) ss ms di dk)&&(U (V 0x3cd55f4e1520) vd ss di di)))&&((dx.all (fun a=>di.contains a))&&(U (V 0x6d46133c83070c2040) vw wy a6 a6)))&&(((((U (V 0x341382) vi vw a6 a6)&&(U (V 0x341404) mv jf dk dk))&&((U (V 0x70d65089f) mv mv dr dk)&&(U (V 0xd11061949f5a2) od mv dr dr)))&&((U (V 0x604700496) od od dm dr)&&(U (V tj) kw od dm dm)))&&((U (V 0x3db318) so kw dm dm)&&(U (V 0x38c843800512) lx so di dm))))&&(((((U (V 0x261220) si lx di di)&&(U (V 0x6cf68e) s9 si di di))&&((U (V 0x2886875062446c1540) 1235 s9 df di)&&(U (V 0x3c140434084788a7c6) yq 1235 dj df)))&&((U (V 0x31005f0220e1) ya yq dg dj)&&(U (V 0x48d54f4cc001) pc ya dg dg)))&&((U (V 0x8128434c37c1541500) lw pc dh dg)&&(U (V 0x8506cf70f88f8ca749) ad1 lf df dn))))&&(((((U (V 0x26119e) ov ol df dj)&&(U (V 0x6cf70d68c843881800) pr ya dj dg))&&((U (V 0x2a2261220) nd pr df dj)&&(U (V 0x18861a) uy nd df df)))&&((U (V 0x6042444043031802807006c03c0) wq ks dm df)&&(U (V 0x8404080a8497c651c55b4d8) lk wq dk dm)))&&((U (V 0x2012431c23933d535481f) im lk di dk)&&(U (V 0x3cd24755f4e1520) oj im di di))))&&((((((((U (V 0x3904d951c822) lz mv di dr)&&(dx.all (fun a=>dh.contains a)))&&((U (V 0x4f4ce4c708950831301549405f0e1020) sh iw eb dx)&&(U (V 0x4f10c4c958635b418) vt ov dh df)))&&((U (V 0x7dc84e6cd808888687) ln pr di dj)&&(U (V 0x7c1843800206512) sr zo di dm)))&&((U (V 0x40e2885948a0) sk iw dr di)&&(U (V 0x7167d665385054d6cd80a389687) je sk dj dr)))&&(((((U (V 0x44e75a8e0) iu je dj dj)&&(U (V 0x3cd3103910d901c05b09d55f4a24e1523) sh iu dh dj))&&((U (V 0x40e102594) 7188507 sh dh dh)&&(U (V 0x40e5948a0) mt lj ed dx)))&&((U (V 0x243180) ad5 kw dm dm)&&(U (V 0x2865923db418) 6391296 ad5 dr dm)))&&((U (V 0x5415c34804c25c71494865488538d57927d4) sc 3933135 dm dm)&&(U (V 0x7011035804056135953176df12159e3e3) ou sc dh dm))))&&(((((U (V 0x11000f0cc49529c19b258) vs ou dh dh)&&(U (V 0x8158cf40b588244843) 6389784 mo ed dt))&&((U (V 0x81284c4095882c48c0) 4526097 mo ed dt)&&(ed.all (fun a=>dr.contains a))))&&((ed.all (fun a=>dh.contains a))&&(U (V zf) 27269632025 kr ed ed)))&&((U (V 0x40328030905c35b1d8) L7 wq df dm)&&(U (V 0x6cd61064c3c16446c00c76ca3c6) kv L7 dg df))))&&(((((U (V 0x38c7c1843800698) kp kv dj dg)&&(U (V 0x3cd40e0d905b11a05f0e1720) ot kp dl dj))&&((U (V 0x4d959c55b) mf ot dh dl)&&(U (V 0x7cd85088f0c4556) jz mf dh dh)))&&((U (V 0x48d54f4cc001619) rl kv dg dg)&&(U (V 0x10359571b) lc rl dg dg)))&&((U (V 0x701580613) lc lc dr dg)&&(U (V 0xd04f10c4814c358011959b418) pv kv dh dg)))))&&((((((((U (V 0x7cf88d84c4c3581540) yp ya dh dg)&&(U (V 0x8d47538086878426c1) nz vw a6 a6))&&((U (V 0x5b4dd65a1215a3720) vh nz a6 a6)&&(U (V 0x70a6896c8) nd nd dl df)))&&((U (V 0x3ca40934855c59b4da) ae7 nd dh dl)&&(U (V 0x4d08e) lm lz di di)))&&((U (V 0x1025948a0) yz lm dr di)&&(U (V 0x4d4d065109951c69d) lp ut dh dr)))&&(((((U (V 0x70140435c6df3e2) 436314112 jf dr dg)&&(U (V 0x88a8497c6658) ms uy dj df))&&((eu.all (fun a=>dj.contains a))&&(U (V 0x85a70a88a6496c87c84043833c1) la kn ev eu)))&&((U (V 0x39169d) ve ut dr dr)&&(U (V 0x6cd309607403701280) re kv dr dg)))&&((ev.all (fun a=>dl.contains a))&&(ev.all (fun a=>dr.contains a)))))&&(((((U (V 0x4d4d07cf64e0c754a8496c809951c81b) ic jn dx ev)&&(U (V 0x1d3296) 74898 vt df dh))&&((U (V 0x39008420a) 24966 74898 df df)&&(U (V 0x1ce3c1242) aa0 24966 di df)))&&((U (V 0x5014c2699) lp lp dg dh)&&(U (V 0x6c17428538d40d915a) uc lp dl dg)))&&((U (V 0x30340501b11d621723) ad2 uc dg dl)&&(U (V 0x45070d30b607384200) aa2 ad2 di dg))))&&(((((U (V 0x3cd247) af0 aa2 di di)&&(dt.all (fun a=>di.contains a)))&&((U (V 0x4f6514ce4c708968b50805f0e16e3560) 238608398 ry dx dt)&&(U (V 0x81284c4c33832431c23413c15415012017c0) sh iw et dx)))&&((U (V 0x102288594) oy th a6 a6)&&(U (V 0x8364770a689515) ke oy a6 a6)))&&((U (V 0x341404382) kd ke a6 a6)&&(U (V 0x4d955b) vv me dg dg)))))&&((((((((U (V 0x8957d270f64c103040) so jf dg dg)&&(U (V 0x48f7cf84c6446034034c36c1581880340540) sl rk dh dg))&&((U (V 0x81c6178577958946847436c08c0) ug tv a6 a6)&&(U (V 0x4043033c089c79b858) lu ug a6 a6)))&&((U (V 0x44c7588de) ld lu a6 a6)&&(U (V 0x39169d823) pp ld a6 a6)))&&((U (V 0x6506cf68e35c7e2) kp pp a6 a6)&&(U (V 0x50d54f4ce69981f) ka kp a6 a6)))&&(((((U (V 0x5151d921b25a35f3a13e0) oj ka a6 a6)&&(U (V 0x40e288594) ae6 oj a6 a6))&&((U (V 0x58d4d054f10704a0c9) mf ae6 a6 a6)&&(U (V 0x7cd85080f0c4083556515) lk mf a6 a6)))&&((U (V 0x81c7db85a50a4c95483834023c1) la lk a6 a6)&&(U (V 0x7c01c2806113892294) yx ae9 a6 a6)))&&((U (V 0x81c54a6c88474c46425818817c1) ym yx a6 a6)&&(U (V 0x41329539951c21b3df2a2261) 7456512 ym a6 a6))))&&(((((U (V 0x88a849808) sj md a6 a6)&&(U (V 0x50f4c9348) vi aa0 dp di))&&((dy.all (fun a=>di.contains a))&&(dy.all (fun a=>dp.contains a))))&&((U (V 0x55480f84e7cd6896c8647) ka oj eg dy)&&(U (V 0x4d15108e) 2470 aa2 di di)))&&((U (V 0xc524b) 910 2470 di di)&&(U (V 0x3cd6c1643682247) ji oi di di))))&&(((((U (V 0x6cd24e687) ji ji df di)&&(U (V 0x3cd2470d905b09a) oi ji df df))&&((U (V zj) ow oi df df)&&(U (V 0x58d4d054f2811c4243) oy ow dg df)))&&((U (V 0x4c464308750a689715) ke oy dk dg)&&(U (V tj) jh ke dk dk)))&&((U (V 0x4d951c55b822) lw ms dk dk)&&(U (V 0x70d6cf60e1070c9008) wr aa0 dm di)))))=AC:=by decide +kernel
abbrev q6m:=N (G (E (F c5)))
abbrev q6o:=H (F (E c5))
abbrev q6q:=H c5
abbrev q6w:=O (E (G (G c5)))
abbrev tH:=F c5
abbrev tO:=G c5
abbrev tP:=O (F (F q6q))
abbrev tR:=E c5
abbrev tS:=N (G (G q6q))
abbrev uI:=O q6o
abbrev uX:=H tH
abbrev vI:=N (H (F q6q))
abbrev wS:=H q6q
abbrev wT:=E q6q
abbrev xB:=O (H uX)
abbrev xM:=G q6q
abbrev xR:=H tO
abbrev xS:=F tO
abbrev xT:=E tO
abbrev xV:=G tH
abbrev xW:=F tH
abbrev xY:=G tR
abbrev xZ:=H tR
abbrev yA:=E tR
abbrev zK:=F q6q
abbrev zL:=N q6o
abbrev zN:=G tO
abbrev zO:=E tH
abbrev qi:=F tR
abbrev qp:=E uX
lemma c9:(((((((((((U (V 0x40658) ac9 wr dk dm)&&(U (V 0x1025948a0) jz lk dk dk))&&((U (V um) kn jz dk dk)&&(U (V 0x896792) mw od dr dr)))&&((U (V 0x28005c1d82a219e) 1235 mw dg dr)&&(U (V 0x3414c46437c038750a689806413715892) ko 7079643 dk dg)))&&((U (V 0x4d11008e) mu ko dk dk)&&(en.all (fun a=>dk.contains a))))&&(((((U (V 0x4d110) jf mv dr dr)&&(U (V 0x6c18445406137967598dc5d88df) xd uh dj dr))&&((U (V 0x8df81e7596985d3512) mr xd dj dj)&&(U (V 0x89c7db85a58a4c95484043833c1) jz la eu ev)))&&((U (V 0x7d589250a4c98065863046846434023c1700) mu vs dj dh)&&(U (V 0x6c16436828537d5814) ic ic ec dx)))&&((U (V 0x1d3296214) jv kd a6 a6)&&(U (V 0x4d11008e) rh jv a6 a6))))&&(((((U (V 0x6c160468224718a0d901c) ww rh a6 a6)&&(U (V 0x2431801c204865a) rm ww a6 a6))&&((U (V 0x8c18437802c7759) mq rm a6 a6)&&(U (V 0x2061cb69865d81e7e3) og mq a6 a6)))&&((U (V 0x2c77598df) jp og a6 a6)&&(U (V 0xc914b04865a7e0) jc jp a6 a6)))&&((U (V 0x8569d823) kq jc a6 a6)&&(U (V 0x3cd2478538967d5) uf ae6 a6 a6))))&&(((((U (V 0x31018a05f0220e1) 45771 uf a6 a6)&&(U (V 0x4d00f0cc6476096c6) kv 45771 a6 a6))&&((U (V 0x30e18861a) vg jv a6 a6)&&(U (V 0x18d2501cc3ca6196dc) ni vg a6 a6)))&&((U (V 0x18d28f1cc00110340961971b) oc nh a6 a6)&&(U (V 0x3093482884073873c64c4603642701501540) ae8 oc a6 a6)))&&((U (V 0x3cd6c16436822478537d5814) sq ae8 a6 a6)&&(U (V 0x50d54f4ce0870c904869981f) ic sq a6 a6))))&&((((((((U (V 0x11004f0ce89c7db85a6617e0) kn pp a6 a6)&&(U (V 0x81f89f6d5714693) lw pr dj dj))&&((dj.all (fun a=>a==fk||ec.contains a))&&([fg,fk,fb,fh].all (fun r=>(fk::[fg,fb,fh]).contains r))))&&((dj.all (fun a=>a==fh||eu.contains a))&&([fg,fb,fh].all (fun r=>(fh::[fg,fb]).contains r))))&&((dj.all (fun a=>a==fg||en.contains a))&&([fg,fb].all (fun r=>(fg::[fb]).contains r))))&&(((((dj.all (fun a=>a==fb||eg.contains a))&&([fb].all (fun r=>(fb::[]).contains r)))&&((U (V 0x7967d58148538926046436826c1700) gf gu dh dj)&&(U (V 0x8a07dc84e6cd8c8747) ln lf df dn)))&&((U (V 0x4c7508) lz ln dh df)&&(U (V 0x8a07147d46538c8747245844541) xh sr dj di)))&&((U (V 0x161979f) xj xh dj dj)&&(U (V 0x8569d2a219e223) s7 xj df dj))))&&(((((U (V 0x58a486508) wu s7 dh df)&&(U (V 0x4c758a486) kt oc a6 a6))&&((U (V 0x3cd4c3541480) 2928640 ya dh dg)&&(U (V 0x4d09000f384303516495) 1863687 mf dh dh)))&&((U (V 0x390084516) vu mf dh dh)&&(U (V zf) 26850201625 vs dh dh)))&&((U (V 0x34140338259571b) kd jh dk dk)&&(U (V 0x691644404742701341) 369098774 ut dk dr))))&&(((((U (V 0x44e14275a) pw wp dl dl)&&(U (V 0x54d4d048f5d16c16446037456196dc01b) kz pw dg dl))&&((U (V 0x75a6d43856453034c36025c2480540340040) 119304199 kz dk dg)&&(U (V 0x840834d951c59b) 5767190 ac9 dk dk)))&&((U (V 0x7144d0382642341) ve lp dk dg)&&(U (V 0x65070d60c4c4581480) pv lc dk dr)))&&((U (V 0x5814c448041935c31889f) yy uh dk dr)&&(U (V 0x390084516822) 7518056455 yy dk dk)))))&&((((((((U (V 0x3cd3106c16047006822531962922140d955f2a219e220) iq yu du dk)&&(et.all (fun a=>du.contains a)))&&((U (V 0x39008420a516) vf vs dh dh)&&(U (V 0x6cf60c68e) ad3 vf dh dh)))&&((U (V 0x2c75d38df) tx sr di di)&&(U (V 0x1884947a0) 44034165312 tx dm di)))&&((U (V 0x8c17808458477860cb0d3792257) 44023417449 zm dm dm)&&(U (V 0x1c42431802c504a7e2) pm tm dm dm)))&&(((((U (V 0x70110358040568708950638b6135953176df12159e3e3) 494260253 tz dh dm)&&(U (V 0xc454a4865086dc) wv s7 dh df))&&((U (V 0x3db31839a) 3461133 wv dh dh)&&(U (V 0x148030508750638b113592417) 5591061 zm dh dm)))&&((eb.all (fun a=>dm.contains a))&&(U (V 0x30e18849461a) 426088000 md a6 a6)))&&((U (V 0x68408350038570a68958640b6e20a155e3e3) 477216796 tm dh dm)&&(dh.all (fun a=>a==fd||eb.contains a)))))&&((((([fd,fk,fb,fh].all (fun r=>(fd::[fk,fb,fh]).contains r))&&(dh.all (fun a=>a==fh||ed.contains a)))&&(([fk,fb,fh].all (fun r=>(fh::[fk,fb]).contains r))&&(dh.all (fun a=>a==fk||dx.contains a))))&&(([fk,fb].all (fun r=>(fk::[fb]).contains r))&&(dh.all (fun a=>a==fb||et.contains a))))&&((U (V 0x88a849786808) 31632773149 iq dh dh)&&(U (V 0x4d07cf64e89571481b) mr sj a6 a6))))&&(((((U (V 0xd004f10e05c35b0da362661060) ot pp a6 a6)&&(U (V 0x88d70f801384683859) je oe di dg))&&((U (V 0x40e5948a0) mt lj a6 a6)&&(U (V um) yn mt a6 a6)))&&((U (V 0x4d064e7143df5626e0) rd ko a6 a6)&&(U (V 0x3c140438284788a80855f5a2520) 30072225792 yx a6 a6)))&&((a6.all (fun a=>a==fg||dk.contains a))&&([fg,fk].all (fun r=>(fg::[fk]).contains r))))))&&((((((((a6.all (fun a=>a==fk||di.contains a))&&([fk].all (fun r=>(fk::[]).contains r)))&&((U (V 0x30e49461a7a0) yk jd a6 a6)&&(U (V 0x7d58148533cd247) im oj dy dy)))&&((U (V 0x54d50f4ce0c708904851f4e1560) vu im ej dy)&&(U (V 0x54d58f4ce0c710904859f421560) mf im ej dy)))&&((U (V 0x4c7508) 1597446 24966 dh df)&&(ej.all (fun a=>dh.contains a))))&&(((((ej.all (fun a=>dk.contains a))&&(dh.all (fun a=>a==fg||ej.contains a)))&&(([fd,fg,fk,fb,fh].all (fun r=>(fg::[fd,fk,fb,fh]).contains r))&&([fd,fk,fb,fh].all (fun r=>(fb::[fd,fk,fh]).contains r))))&&(([fd,fk,fh].all (fun r=>(fk::[fd,fh]).contains r))&&([fd,fh].all (fun r=>(fh::[fd]).contains r))))&&(([fd].all (fun r=>(fd::[]).contains r))&&(i3 gn 12 14 eb))))&&(((((eb.all (fun a=>dh.contains a))&&(U (V zh) iy ic ek ec))&&((U (V 0x6c160464370024718a) iy iy em ek)&&(U (V 0x70140328060730935b) oc iy em em)))&&((U (V 0x6cd24e68771f4212a0) jn sq a6 a6)&&(U (V 0x3cd31024718a0d901c05b09a) 62415 jn a6 a6)))&&((U (V 0x78d38c60c8476c62431034028813c0200700) li 62415 a6 a6)&&(U (V 0x2a226119e) oa li a6 a6))))&&(((((U (V 0x1d3214) ox lp dg dg)&&(U (V 0xc26476c825a) rn ox dg dg))&&((U (V 0x4d955b) zp rn dg dg)&&(U (V 0x2812431074133d5) 99864 zp df dg)))&&((U (V 0x39008420a) 49932 99864 df df)&&(dt.all (fun a=>df.contains a))))&&((U (V 0x3cd6c1643682247) ji oi dt dt)&&(U (V 0x30e18861a) ni ji em dt)))))=AC:=by decide +kernel
abbrev q6p:=N (F (E (E c9)))
abbrev q6u:=F c9
abbrev q6A:=E c9
abbrev tB:=H c9
abbrev tJ:=G c9
abbrev uB:=H q6u
abbrev uC:=H q6A
abbrev uD:=F q6u
abbrev uY:=G (H tB)
abbrev vE:=G q6A
abbrev vK:=E q6u
abbrev vU:=G q6u
abbrev vV:=F q6A
abbrev vY:=G tB
abbrev wB:=G tJ
abbrev wC:=O (F uB)
abbrev xN:=E q6A
abbrev yC:=H tJ
abbrev yD:=F tJ
abbrev yE:=E tJ
abbrev yF:=F tB
abbrev yG:=E tB
abbrev zP:=N (E wB)
abbrev zQ:=O (E vK)
abbrev zR:=O (E uC)
abbrev qj:=H tB
abbrev qk:=F uD
abbrev qq:=N uY
abbrev qr:=O (E vY)
abbrev qs:=N (G vU)
abbrev qt:=N (E uB)
abbrev qu:=O (G vE)
abbrev qw:=N (E vE)
abbrev qx:=O (G uC)
lemma c8:(((((((((((U (V 0x7506cf68c8ca849806) af2 nz a6 a6)&&(em.all (fun a=>df.contains a)))&&((U (V 0x3c12446c0407706319) oa iy ek ek)&&(U (V zj) ow oi ek dt)))&&((ek.all (fun a=>df.contains a))&&(ek.all (fun a=>dr.contains a))))&&((U (V 0x64c58a4074c77064862443c16c0) ac8 kt a6 a6)&&(U (V ab3) ae5 ae8 a6 a6)))&&(((((U (V um) nf ae5 a6 a6)&&(U (V 0x18d28f1ce30740918801f121060) L7 im ei dy))&&((U (V 0x18d25028f0010c4307) ti ow dp df)&&(U (V 0x11000f0cc70a6096c6) kb ti dg dp)))&&((U (V 0x161979f) it jc a6 a6)&&(U (V 0x3db31845d) jk it a6 a6)))&&((U (V 0x4111058a3) lv jk a6 a6)&&(U (V 0x10389579271b) mw kw dg dg))))&&(((((ey.all (fun a=>dg.contains a))&&(U (V 0x6906cf64c08404051c55b4d88227de) ic li ds ey))&&((U (V 0x6431c211371529425a01f6211a0) iy ic ei ds)&&(U (V 0x31034f60464370005b4a24e159e) kt li ep ey)))&&((U (V 0x1d064c3c12446c01d329671239921c698) jn kt dz ep)&&(U (V 0x6cd0d024e60700a30918805c61a) nh jn ei dz)))&&((ei.all (fun a=>df.contains a))&&(U (V 0x4d1100cc3c06537166d21d929c258) nf kt es ep))))&&(((((U (V zh) iy ic es ds)&&(U (V zj) aa4 62415 a6 a6))&&((U (V 0x28d18f24e40730918871f6216e0) ks im es dy)&&(U (V 0x28d18f24e407309188) af2 aa0 du di)))&&((es.all (fun a=>df.contains a))&&(es.all (fun a=>du.contains a))))&&((U (V um) s5 oy a6 a6)&&(U (V 0x2a226119e) ti lv a6 a6))))&&((((((((U (V ab1) iy aa4 a6 a6)&&(U (V 0x34130249461a) 51130368 lp dh dh))&&((U (V 0x1d3192) 50344128 51130368 df dh)&&(U (V 0x30e18805f020) 12483 ln df df)))&&((U (V 0x30e18861a) ni ji df df)&&(U (V 0x3cd2476df722661) re uf a6 a6)))&&((df.all (fun a=>a==fb||es.contains a))&&([fd,fg,fb,fh].all (fun r=>(fb::[fd,fg,fh]).contains r))))&&(((((df.all (fun a=>a==fg||ei.contains a))&&([fd,fg,fh].all (fun r=>(fg::[fd,fh]).contains r)))&&((df.all (fun a=>a==fh||ek.contains a))&&(df.all (fun a=>a==fd||em.contains a))))&&((i3 gg 10 14 em)&&(U (V 0x6cd0d024c701280607) gg gg dm df)))&&((i3 gg 10 14 ep)&&(ep.all (fun a=>dm.contains a)))))&&(((((U (V 0x18d25028f1cc0010c46196dc) gg gg dp df)&&(i3 s4 11 14 ez))&&((ez.all (fun a=>dp.contains a))&&(U (V 0x59c55b5dd) xe lf dn dn)))&&((U (V 0x3cd4505415c44808478ca786) jy L7 dj df)&&(U (V 0x40c59289e) 60144451584 jy dj dj)))&&((U (V zf) lu ks dj df)&&(U (V 0x70d6cf68e41929f261220) la kp df dj))))&&(((((U (V 0x44e88a8498c875a) ld la dj df)&&(U (V 0x44e4d959c55b5da8e0) pf je dj dj))&&((U (V 0x3104967a2) gz pf dj dj)&&(U (V 0x6cf60c751) ir jy dj dj)))&&((U (V 0x4813037806055c74498c674b3557d265759f42189e723) 55630049280 tz dj dm)&&(U (V 0x7d58d46916cd60c4c35c2780480) 37590282240 wv dj dh)))&&((U (V 0x341404445) xg xh dj dj)&&(U (V 0x75854f5cc8498c6) 43631247360 ov dj df)))))&&((((((((eh.all (fun a=>dn.contains a))&&(eh.all (fun a=>dj.contains a)))&&((U (V 0x3cd2478537d5814) iw iw ec dx)&&(U (V 0x30e1884947a0) oh iw el ec)))&&((U (V 0x3cd54f84c4475c98c685349579279f) gz oh en el)&&(U (V 0x48d54f4cc5d179f) gz gz el en)))&&((U (V 0x78d7cf84e6076496c849f4e1560) js im eg dy)&&(U (V 0x7cd8cf84e6477496c84618e0) sd im eg dy)))&&(((((U (V 0x78d8cf84e6077496c849f5e1560) ir im eg dy)&&(U (V 0x7d569365360e48d70d40c8438016c18803c0) je rk du dg))&&((U (V 0x31044e4d949c55b5da7a28e0) gz je du du)&&(eg.all (fun a=>du.contains a))))&&((U (V 0x40c6536d571275789e) iu gz eu el)&&(U (V 0x7c1843780) 11814043648 pc dj dg)))&&((U (V 0x7c1843780) js rl dj dg)&&(U (V 0x44e75a8e0) sd kp dj dj))))&&(((((U (V 0x30e61a7a0) 29444124672 je dj dj)&&(U (V 0x4508e2) se yq dj dj))&&((U (V 0x81b8957147cf4044c4382642341) rd mu du dj)&&(U (V 0x4d07cf64e89571431949c79b61a) 20724920320 rd dj du)))&&(([fd,fg,fb,fh,fc].all (fun r=>(fh::[fd,fg,fb,fc]).contains r))&&([fd,fg,fb,fc].all (fun r=>(fb::[fd,fg,fc]).contains r))))&&(([fd,fg,fc].all (fun r=>(fg::[fd,fc]).contains r))&&(dj.all (fun a=>a==fd||el.contains a)))))&&((((([fd,fc].all (fun r=>(fd::[fc]).contains r))&&(dj.all (fun a=>a==fc||eh.contains a)))&&(([fc].all (fun r=>(fc::[]).contains r))&&(i3 gl 11 14 el)))&&((el.all (fun a=>dj.contains a))&&(U (V 0x34140330259549471b61a35f121020) kt ic ea ec)))&&((U (V 0x70d6cf60e1070c900841931a) kb ji ea dt)&&(U (V 0x31049605f0220e1) oz mt eb ed)))))&&((((((((U (V 0x3cd5414c3480) oz oz ea eb)&&(ea.all (fun a=>dg.contains a)))&&((ea.all (fun a=>dm.contains a))&&(i3 gw 10 14 ea)))&&((i3 gg 10 14 dm)&&(i3 gn 12 14 et)))&&((et.all (fun a=>dh.contains a))&&(i3 gg 10 14 es)))&&(((((U (V 0x50d54f4ce0870c9048699) jh ji ef dt)&&(U (V 0x20d28f1ce40969971b) jv ji dp df))&&((U (V 0x4d11008e4c758a508) ke jv dg dp)&&(U (V tj) jh ke dg dg)))&&((U (V 0x8420a516) th oy dg dg)&&(dg.all (fun a=>a==fg||ef.contains a))))&&(([fg].all (fun r=>(fg::[]).contains r))&&(U (V 0x2012431c23933d5354699) ip ng df dg))))&&(((((U (V 0x3872473073462063c68428017c0) 29127 im ei dy)&&(ds.all (fun a=>dg.contains a)))&&((ds.all (fun a=>di.contains a))&&(U (V 0x8586898066431c27c0) 251659215 zb ei ds)))&&((U (V 0x60e6c83c61c3642340) ku ku er ei)&&(U (V 0x6c1643682247) s8 s8 dz ds)))&&((U (V 0x8569d261223) rj uc dl dl)&&(dz.all (fun a=>dl.contains a)))))&&(((((U (V zk) ku gv ds dz)&&(U (V 0x5f0e101e) zn oh ea el))&&((U (V ta) vc gw ef ea)&&(U (V 0x2012431c23933d5354) oi th a6 a6)))&&((U (V 0x6441c33406ca3c6418) nf iy ex ek)&&(di.all (fun a=>a==63||ds.contains a))))&&(([63,4032,fe].all (fun r=>(63::[4032,fe]).contains r))&&(di.all (fun a=>a==fe||dz.contains a))))))=AC:=by decide +kernel
abbrev q6r:=F c8
abbrev q6s:=E c8
abbrev tA:=G c8
abbrev tI:=H c8
abbrev tM:=N (G (G q6r))
abbrev tV:=O (H (E q6r))
abbrev uE:=F q6s
abbrev uK:=G q6s
abbrev uL:=H q6s
abbrev uM:=E q6s
abbrev vM:=G tA
abbrev vN:=F tA
abbrev wD:=H tI
abbrev wF:=F q6r
abbrev wG:=E q6r
abbrev wI:=N (E uE)
abbrev wN:=G tI
abbrev wU:=G q6r
abbrev wV:=H q6r
abbrev xD:=E tA
abbrev yI:=H tA
abbrev yK:=F tI
abbrev yL:=E tI
abbrev zS:=O (G vN)
abbrev zT:=N (G vM)
abbrev zU:=N (G uK)
abbrev zV:=N (F uL)
abbrev zW:=N (E uM)
abbrev qy:=O (F vM)
abbrev qz:=O (E vN)
lemma d8:((((((((((([4032,fe].all (fun r=>(fe::[4032]).contains r))&&(di.all (fun a=>a==4032||dt.contains a)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(dz.all (fun a=>di.contains a))))&&((U (V 0x28d70f10e201683649) uw ip dk df)&&(ew.all (fun a=>dk.contains a))))&&((U (V 0x3cd5414c38537d5) uk vv dh dg)&&(U (V 0x6536d505f0e1) me uk dl dh)))&&(((((U (V 0x2431c204865a) rn rj dl dl)&&(dl.all (fun a=>a==fh||ev.contains a)))&&(([fg,fk,fb,fh].all (fun r=>(fh::[fg,fk,fb]).contains r))&&(dl.all (fun a=>a==fg||ew.contains a))))&&(([fg,fk,fb].all (fun r=>(fg::[fk,fb]).contains r))&&(dl.all (fun a=>a==fk||dz.contains a))))&&((dl.all (fun a=>a==fb||ex.contains a))&&(U (V zk) ku gv dg dl))))&&(((((U (V 0x4c758a486) 4980755 1235 dg dg)&&(U (V 0x70d6505814c4) vh vt dg dh))&&((U (V 0x6506cf60e70d68c1c4243281200) ux jn ez dz)&&(U (V 0x110330740934661971b) ri rm a6 a6)))&&((U (V 0x18d20f24e001083307) ac7 oi du di)&&(U (V 0xf0cc10e4026096c6708) kb ac7 dm du)))&&((dm.all (fun a=>a==fe||ep.contains a))&&([63,fq,fl,fe].all (fun r=>(fe::[63,fq,fl]).contains r)))))&&(((((dm.all (fun a=>a==fq||ez.contains a))&&([63,fq,fl].all (fun r=>(fq::[63,fl]).contains r)))&&((dm.all (fun a=>a==63||ea.contains a))&&([63,fl].all (fun r=>(63::[fl]).contains r))))&&((dm.all (fun a=>a==fl||eb.contains a))&&([fl].all (fun r=>(fl::[]).contains r))))&&((U (V ta) vc gw dg dm)&&([fd,fg,fk,fb].all (fun r=>(fg::[fd,fk,fb]).contains r)))))&&((((((((dg.all (fun a=>a==fd||ea.contains a))&&([fd,fk,fb].all (fun r=>(fd::[fk,fb]).contains r)))&&((dg.all (fun a=>a==fk||ds.contains a))&&(dg.all (fun a=>a==fb||er.contains a))))&&((U (V 0x3cd40c6c16437006822472868537d5892814118) po io dl dg)&&(i3 po 11 14 ex)))&&((ex.all (fun a=>dl.contains a))&&(U (V 0xd61018f6441c36ca) gg gg du df)))&&(((((i3 gg 10 14 (B 3579))&&((B 3579).all (fun a=>du.contains a)))&&((i3 ty 10 14 eg)&&(i3 ku 10 14 er)))&&((i3 gg 10 14 du)&&(U (V 0x2c34457422954177142613e36e0) nr mn dv ds)))&&((U (V 0x6106cf75118a49c55b5dd) rb nr dq dv)&&(U (V 0x10900614b59571b) ma rb dq dq))))&&(((((U (V 0xc45563dc31845d) rr ma dq dq)&&(U (V 0x2c37426c8295117714) ns nm dv ds))&&((U (V 0x3db45d39a) lh jp a6 a6)&&(U (V 0x4f1d164e1432c57422c96c81212a3720) wf pl dl di)))&&((dv.all (fun a=>dl.contains a))&&(U (V 0x4d11000f15130364770a60974b19b) ac2 uo dw dv)))&&((U (V 0x4c758a4865cb) sy ac2 dq dw)&&(U (V 0x55b5dd) 42960158760 uc dh dl))))&&(((((U (V 0x1432c98d5857814) xw nm ds ds)&&(U (V 0x1437452c22c968b0156171941217232a0) mz xv dw ds))&&((U (V 0xc40c254a4865cb5883dc31845d41a) 15175737 mz dq dw)&&(U (V 0x69771261054f6cf74e78a8498c8) ir la a6 a6)))&&((U (V 0x3db31845d) jy ir a6 a6)&&(U (V 0x4437455c230960b4884217235a0) wj xw dq ds)))&&((U (V 0xd010c1515565523dc0d815d) 14909496 wj dq dq)&&(U (V 0x31049601c11815d) 13045809 wj dq dq)))))&&((((((((dq.all (fun a=>dn.contains a))&&(dq.all (fun a=>dh.contains a)))&&((U (V 0x8a05947516906cf60c102) jj nx dq dq)&&(U (V 0x59c55b5dd) 14683704 ns dq dv)))&&((U (V 0x4d0d000f1516476ca60974b4d955c49b5dd) kz ju dq dv)&&(U (V 0x10359571b) na kz dq dq)))&&((U (V ab2) 15208122 wf dh dl)&&(U (V 0x3414043833c044564770a6896c674b51551221b698) ie aa8 dq dq)))&&(((((dl.all (fun a=>a==fc||dv.contains a))&&(U (V 0x7cd8508cf0c41434c754a5c9) jq ow dh df))&&((U (V 0x6536d5757) jc jq dl dh)&&(U (V 0x2012432c569981f) jp jc dl dl)))&&((U (V 0x44e75a8e0) iu je dn di)&&(dv.all (fun a=>dn.contains a))))&&((U (V 0x3cd6cf84c24e6c16437c01c2247689806413715892294) lr vc dk dg)&&(U (V 0x6cd85024e68780a7dc) lr lr dl dk))))&&(((((U (V 0x3c14432472c98538d5) 42949839360 zp dp dg)&&(U (V 0x2812432c54133d545789f) jb jq dp dh))&&((U (V 0x2011c31802c50932151922d739935b31845d) vn kz df dg)&&(U (V 0x28d24c2d11ce7016c07456424073c6288) ju vn dp df)))&&((eo.all (fun a=>dp.contains a))&&(eo.all (fun a=>dn.contains a))))&&((U (V 0x7cd7cf64c1d18537d56d225789f42171e2a3) ps gz dp du)&&(dp.all (fun a=>a==fc||eo.contains a)))))&&(((((U (V 0x6cd69070f64c7013846836c08538168957d225921c29b1d8) lr gw dp dg)&&(U (V um) ps sk dr dr))&&((U (V 0x4d955b5dd) jq jc a6 a6)&&(ee.all (fun a=>dg.contains a))))&&((U (V 0x2012432802c56936d57127573993db41845d81f89e) jw iv dw ee)&&(U (V 0x30e1887a0) km lh a6 a6)))&&((U (V 0x40c28689e) jb km a6 a6)&&(U (V 0x1d3296214) yw ko a6 a6)))))&&((((((((U (V 0x4d11000f303495) pv mf a6 a6)&&(U (V 0x70d65060c5814c4480) lc pv a6 a6))&&((U (V 0x6cf75168e) s2 aa3 a6 a6)&&(U (V 0xc914b0483d545735465a) s3 s2 a6 a6)))&&((U (V 0x4d00f1513031d919b2dd) af1 s3 a6 a6)&&(U (V 0x70d60c7512811802c5107) wk af1 a6 a6)))&&((U (V 0x58a4865cb) ma wk a6 a6)&&(U (V 0x5cb74b50a6895487080c2102) sx nm a6 a6)))&&(((((U (V 0x40444538258a5cb508) sw sx a6 a6)&&(U (V 0x30e2962d719461a) ra sw a6 a6))&&((U (V 0x65060c75104a00614b35c) wo ra a6 a6)&&(U (V 0x48d4cc5d1001619) wn wo a6 a6)))&&((U (V zi) my na a6 a6)&&(U (V 0x1c42431802c504a35c3db31845d) wx my a6 a6)))&&((U (V 0x18d20f1cc2d1001083389) vn wx a6 a6)&&(U (V 0x4c74865cb508) aa6 vn a6 a6))))&&(((((U (V 0x8cd5cc15114e8015000858535520d73d4) xu aa6 a6 a6)&&(U (V 0x40e1026d57577148a0) ru xu a6 a6))&&((U (V 0x6d46133c8307842781) ol vw a6 a6)&&(U (V 0x8db69180f) 43620925440 nz a6 a6)))&&((U (V 0x6506cf68c7511c42432002c535c3987e281e) gm mi a6 a6)&&(U (V 0x31018a7a2) km jb dp dp)))&&((U (V 0x6cd85024e60778a1887598dc2da8df7a0) tk yw a6 a6)&&(U (V tj) kz na a6 a6))))&&(((((U (V 0x13133d5352457619) uu kz a6 a6)&&(U (V 0x70d6cf60c7512812431802c5419) wh uu a6 a6))&&((U (V 0x6cd84e6077887538d4) 44711280640 vi a6 a6)&&(U (V 0x2a226119e) ks lu a6 a6)))&&((a6.all (fun a=>a==ff||dj.contains a))&&([4032,fq,ff].all (fun r=>(ff::[4032,fq]).contains r))))&&((a6.all (fun a=>a==fq||dp.contains a))&&([4032,fq].all (fun r=>(fq::[4032]).contains r))))))=AC:=by decide +kernel
abbrev q6v:=H d8
abbrev sY:=G d8
abbrev sZ:=F d8
abbrev tE:=E d8
abbrev tQ:=O (F (F q6v))
abbrev uF:=G q6v
abbrev uZ:=G sY
abbrev vA:=E tE
abbrev vO:=H sZ
abbrev wH:=H sY
abbrev wJ:=F sZ
abbrev wK:=E sZ
abbrev wO:=E sY
abbrev wW:=H q6v
abbrev wX:=E q6v
abbrev xE:=G sZ
abbrev xH:=O (E vA)
abbrev xO:=F q6v
abbrev yN:=F sY
abbrev yP:=G tE
abbrev yR:=H tE
abbrev yS:=F tE
abbrev zX:=N (H uF)
abbrev zY:=N (H wK)
abbrev zZ:=O (F vA)
abbrev qc:=N (F vO)
abbrev qd:=O (F wJ)
lemma d7:(((((((((((a6.all (fun a=>a==4032||df.contains a))&&(U (V 0x38c20669881e) jw ik a6 a6))&&((U (V 0x3cd38c5414c35005c5247206) vz wx a6 a6)&&(U (V 0x40e288594) vx vz a6 a6)))&&((U (V 0x6537166d5757) ju vx a6 a6)&&(U (V 0x38c206698) kh wh a6 a6)))&&((U (V 0x6506cf7511c42432c535c7e2) 45801974400 ru a6 a6)&&(dn.all (fun a=>a==4032||dw.contains a))))&&((((([4032,fq,fe,ff,fh].all (fun r=>(4032::[fq,fe,ff,fh]).contains r))&&(U (V 0x70d6506cf10704a0c989f) oe ps dk dr))&&((ef.all (fun a=>dk.contains a))&&(U (V 0x4d00f0ce6476096c805f321020) kv im er dy)))&&(([fd,fg,fb,fh].all (fun r=>(fd::[fg,fb,fh]).contains r))&&([fg,fb,fh].all (fun r=>(fb::[fg,fh]).contains r))))&&((dg.all (fun a=>a==fh||ey.contains a))&&([fg,fh].all (fun r=>(fh::[fg]).contains r)))))&&(((((U (V 0x70d6506cf68c2811c424320039889f81e) lr ib df dg)&&(U (V 0x2012431c569969d81f823) og jc dl dl))&&((U (V 0x8446c07dc05b658) zd wr dl dm)&&(U (V 0x7cf84e64e6838016c1) 13086277632 zd dj dl)))&&((ec.all (fun a=>di.contains a))&&(ec.all (fun a=>dj.contains a))))&&(([4032,fq,fe,ff].all (fun r=>(4032::[fq,fe,ff]).contains r))&&(di.all (fun a=>a==fq||dy.contains a)))))&&((((([fq,fe,ff].all (fun r=>(fq::[fe,ff]).contains r))&&(di.all (fun a=>a==ff||ec.contains a)))&&(([fe,ff].all (fun r=>(ff::[fe]).contains r))&&([fe].all (fun r=>(fe::[]).contains r))))&&((a6.all (fun a=>a==fb||du.contains a))&&([4032,fq,fe,ff,fg,fk,fb,fh,fc].all (fun r=>(fb::[4032,fq,fe,ff,fg,fk,fh,fc]).contains r))))&&(([4032,fq,fe,ff,fg,fk,fh,fc].all (fun r=>(fk::[4032,fq,fe,ff,fg,fh,fc]).contains r))&&([4032,fq,fe,ff,fg,fh,fc].all (fun r=>(fg::[4032,fq,fe,ff,fh,fc]).contains r)))))&&(((((((([4032,fq,fe,ff,fh,fc].all (fun r=>(4032::[fq,fe,ff,fh,fc]).contains r))&&(a6.all (fun a=>a==fc||dn.contains a)))&&(([fq,fe,ff,fh,fc].all (fun r=>(fc::[fq,fe,ff,fh]).contains r))&&(a6.all (fun a=>a==fh||dr.contains a))))&&(([fq,fe,ff,fh].all (fun r=>(fh::[fq,fe,ff]).contains r))&&([fq,fe,ff].all (fun r=>(ff::[fq,fe]).contains r))))&&(([fq,fe].all (fun r=>(fq::[fe]).contains r))&&(a6.all (fun a=>a==fe||dl.contains a))))&&(((((U (V 0x20d25028f2d13876996dc) kh ju df dp)&&(U (V 0x8364770a68974b21b) ac0 wf df dl))&&((U (V 0x341404445382) wi ac0 df df)&&(U (V 0x4d08c206698) ox 50344128 df df)))&&((U (V 0x6cf68e) rj 49932 df df)&&(U (V 0x7432c2689715117294) aa7 wm df di)))&&((U (V zi) my na dw dq)&&(U (V 0x40c5cb48a586745604700) aa1 wj dw dq))))&&(((((U (V 0x3cd40c38c247286206745684643700) 237177 wi df df)&&(dw.all (fun a=>df.contains a)))&&((U (V ae3) lq ja dw dw)&&(U (V 0x6cf75168e) tw pl di di)))&&((U (V 0x7432c26896210231a0) ac4 tw df di)&&(U (V 0x8370a68974b21b) sx ns dw dv)))&&((U (V 0x3cd3106c160464374568224718a01c) 788724719 vo df df)&&(U (V 0x4437452c230960b18835b65d1da4217232a0) 855850176 tw df di))))&&(((((U (V 0x54d0d024c5812804d959c55b1d849f2a226119e) tg ib dr dg)&&(U (V 0x30e1884947a0) oh iw dm di))&&((U (V 0x5f0e101e) zn oh dm dm)&&(U (V 0x58d4d054f10704a0c989f) sl sk dk dr)))&&((U (V 0x3cd25054f0cc5411c44c354019649525929c19b1d8) tg gw dk dg)&&(U (V 0x28f24c40928689b858) yr ov dp df)))&&((U (V 0xc900614b) jk km dp dp)&&(U (V zf) lv ti dp dp)))))&&((((((((U (V 0x25084c0d12c48c0886) ja ja du dp)&&(U (V 0x8587158925c48c0) ub mw dn dg))&&((U (V 0x11015108e) ac1 sw a6 a6)&&(U (V 0x31049601c15d09a) ae4 sw a6 a6)))&&((U (V 0x75168e60c) 630456357 ae4 a6 a6)&&(U (V tj) wl uq dn dn)))&&((U (V 0x6cf75168e) xt xu a6 a6)&&(U (V 0x31018a01c11815d) aa1 ra a6 a6)))&&(((((U (V 0x8a075169060c5cb50a486102) ud tq a6 a6)&&(U (V tj) 698613801 ma a6 a6))&&((U (V 0x7438c02c271589211729485825a1a0) mj jj dg dn)&&(U (V 0x1c42431802c504a35c3db31845d7e2) kl mj df dg)))&&((U (V 0x830400858157d28578d421b1d825d2da) pk wl du dn)&&(U (V 0x8c12c34428473c8360) pn pk df du)))&&((U (V 0x844d951c822) lm jf dk dk)&&(U (V 0x50d54f4ce69981f) ka kp dj dj))))&&(((((en.all (fun a=>dj.contains a))&&(U (V 0x49461a7a0) js ka a6 a6))&&((U (V 0x8569d823) kq jc dl dl)&&(ew.all (fun a=>dl.contains a))))&&((U (V 0x6c1687089) 234881038 rn dk dl)&&(U (V 0x6d57537128438c1880) pc lf dk dn)))&&((dk.all (fun a=>a==63||ef.contains a))&&([63,fl,fe,ff].all (fun r=>(63::[fl,fe,ff]).contains r)))))&&(((((dk.all (fun a=>a==fe||ew.contains a))&&([fl,fe,ff].all (fun r=>(fe::[fl,ff]).contains r)))&&((dk.all (fun a=>a==fl||ej.contains a))&&([fl,ff].all (fun r=>(fl::[ff]).contains r))))&&((dk.all (fun a=>a==ff||en.contains a))&&([ff].all (fun r=>(ff::[]).contains r))))&&((U (V 0x2013838001d33557d22142593db85839a19f321) 16106189775 gf df dk)&&(U (V 0x40e1022885948a0) ga ph df df)))))&&((((((((U (V 0x48d54f4cc5d1001) kj kj eo dq)&&(U (V 0x3cd5414c34805c5) kj kj ee dq))&&((U (V 0x85970f88d4448c1) se jf dn dg)&&(U (V 0x8e07de89e6914d06cf54f5ce70d48d64c) gz je dn di)))&&((U (V 0x4c74865cb) 9318435 af1 a6 a6)&&(U (V 0x70d6cf7512812432c5419) nr s3 a6 a6)))&&((U (V 0x59c55b5dd) vy nr a6 a6)&&(U (V 0x31000a0c914b496) rr vy a6 a6)))&&(((((U (V 0x3104967a2) uj mt a6 a6)&&(U (V 0x5f0e101e) oz uj a6 a6))&&((U (V 0x4d955b5dd) 11182122 s3 a6 a6)&&(U (V 0x8502518ca7dc35b1dd) xz nr a6 a6)))&&((U (V 0x50d54f5d10870c914b81f) mn xz a6 a6)&&(U (V 0x4438c05c55c23557d24d70543217e37e0) 37590282275 mm a6 a6)))&&((dn.all (fun a=>a==ff||eh.contains a))&&([63,fq,fl,ff].all (fun r=>(ff::[63,fq,fl]).contains r)))))&&(((((dn.all (fun a=>a==fl||dq.contains a))&&([63,fq,fl].all (fun r=>(fl::[63,fq]).contains r)))&&((dn.all (fun a=>a==63||ee.contains a))&&([63,fq].all (fun r=>(63::[fq]).contains r))))&&((dn.all (fun a=>a==fq||eo.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((U (V 0x39020a822) 12884951808 yr dp dp)&&(U (V 0x8cd80f84e4478498082d981b85a) lh ji dp df))))&&(((((U (V 0x54f5d14ce0c914b0483547e0) 45108338730 rz ej dy)&&(U (V 0x54f4cc5d13527de) ua jy a6 a6))&&((U (V 0x7cd78f495321) 3222024192 uk dh dh)&&(U (V 0x4d0d07c1844556) 10740039690 vt dh dh)))&&((U (V 0x4d955b) vv me dh dl)&&(dh.all (fun a=>a==fc||dq.contains a))))&&(([fd,fg,fb,fc].all (fun r=>(fc::[fd,fg,fb]).contains r))&&([fd,fg,fb].all (fun r=>(fb::[fd,fg]).contains r))))))=AC:=by decide +kernel
abbrev q6t:=G d7
abbrev q6x:=H d7
abbrev tC:=F d7
abbrev tF:=E d7
abbrev tX:=E q6t
abbrev tY:=N (G (F q6x))
abbrev tZ:=G q6x
abbrev uG:=G q6t
abbrev vF:=F q6t
abbrev vJ:=F tC
abbrev vZ:=F tF
abbrev wL:=E tC
abbrev wQ:=H tF
abbrev wY:=H q6t
abbrev wZ:=H q6x
abbrev xA:=E q6x
abbrev xF:=O (G uG)
abbrev xI:=N (H tX)
abbrev xJ:=E tF
abbrev xP:=F q6x
abbrev yU:=G tC
abbrev yV:=H tC
abbrev yW:=G tF
abbrev qb:=N (E tZ)
abbrev qe:=N (G tZ)
abbrev qf:=O (H vZ)
lemma f1:((((((((((([fd,fg].all (fun r=>(fd::[fg]).contains r))&&(U (V ab3) tg vc dg dg))&&((U (V 0x4a0c900614b35c3db31845d7e2) xx tk a6 a6)&&(U (V 0x30e49405f020) 798723 lz dm di)))&&(([fd,fc].all (fun r=>(fc::[fd]).contains r))&&(a6.all (fun a=>a==fd||dm.contains a))))&&((U (V 0x3cd3108537967d58920d901c05b118) yl yk a6 a6)&&(a6.all (fun a=>a==63||dg.contains a))))&&((((([63,4032,fq,fl,ff,fd,fg,fb,fh,fc].all (fun r=>(63::[4032,fq,fl,ff,fd,fg,fb,fh,fc]).contains r))&&([4032,fq,fl,ff,fd,fg,fb,fh,fc].all (fun r=>(ff::[4032,fq,fl,fd,fg,fb,fh,fc]).contains r)))&&((a6.all (fun a=>a==fl||dh.contains a))&&([4032,fq,fl,fd,fg,fb,fh,fc].all (fun r=>(fl::[4032,fq,fd,fg,fb,fh,fc]).contains r))))&&(([4032,fq,fd,fg,fb,fh,fc].all (fun r=>(fc::[4032,fq,fd,fg,fb,fh]).contains r))&&([4032,fq,fd,fg,fb,fh].all (fun r=>(4032::[fq,fd,fg,fb,fh]).contains r))))&&(([fq,fd,fg,fb,fh].all (fun r=>(fq::[fd,fg,fb,fh]).contains r))&&([fd,fh].all (fun r=>(fd::[fh]).contains r)))))&&((((([fh].all (fun r=>(fh::[]).contains r))&&(U (V 0x1d32961922d7) ur na a6 a6))&&((U (V 0x6506cf60c7511c42431802c504a7e2) 46892321515 ja dl dp)&&(U (V 0x30e18861a7a0) rs fw a6 a6)))&&((U (V 0x70d6506cf60c69110704a0c900608b39d89f823) yg rs a6 a6)&&(U (V 0x44e14275a8e0) xc yg a6 a6)))&&((U (V 0x71b65844b3ca409307346103040) 956538489 uo dv dv)&&(i3 nv 12 14 dv))))&&(((((U (V 0x89f7516506cf70d60c2c51c4243281180) nv nv eo dv)&&(i3 nv 12 14 eo))&&((i3 gl 11 14 eh)&&(U (V ae3) lq ja dl dp)))&&((U (V 0x2961922d7214) mz uq dn dn)&&(U (V 0x70d65060e10704a00831a) ri jv dl dp)))&&((U (V 0x3cd3106c160470074568224718a0d9) 1023663997 ab9 ee dv)&&(U (V 0x5061c33832424c23023c1200540) ac7 th a6 a6))))&&((((((((U (V 0x50a38920608b55c3db3980dd4a232121e023) vf tk a6 a6)&&(U (V 0x6cf84c0d124e7438c02c2689806715892117294) mh wc a6 a6))&&((ee.all (fun a=>dn.contains a))&&(U (V 0x6cd25184e7478c871f4212a38a0) 61069299200 ry eh dt)))&&((U (V 0x1438c07452c28d579261719412189e7232a0) ml mm a6 a6)&&([63,4032,ff].all (fun r=>(ff::[63,4032]).contains r))))&&(([63,4032].all (fun r=>(63::[4032]).contains r))&&(U (V 0x8c02c52c27d21d705485825d0da1a31a0) pm ud a6 a6)))&&(((((U (V 0x2013838000852c74498c608b8df321823) 39728601445 pm a6 a6)&&(U (V 0x2016838000852c77498c608b8df621823) 40349206885 pm a6 a6))&&((U (V 0x7007456822922d721411889e) 56706993460 ud a6 a6)&&([63,4032,fq,fe,ff].all (fun r=>(4032::[63,fq,fe,ff]).contains r))))&&(([63,fq,fe,ff].all (fun r=>(ff::[63,fq,fe]).contains r))&&([63,fq,fe].all (fun r=>(63::[fq,fe]).contains r))))&&((dn.all (fun a=>a==fe||dv.contains a))&&(U (V ab3) 15179385 wc a6 a6))))&&(((((U (V zl) ab8 15179385 a6 a6)&&(U (V 0x9000f0cc1516846036c074551649521c19b2582dd) 766774125 ab8 a6 a6))&&((U (V 0x18849461a) rb s2 a6 a6)&&(U (V 0x30e18849461a) ab7 vp a6 a6)))&&((U (V zl) py ab7 a6 a6)&&(U (V 0x1022886d5757714) ns nm a6 a6)))&&((U (V 0x70d65060c7515814c44805c5) sy sy ee dq)&&(U (V 0x28d70f10e201683649) uw ip dg di))))&&(((((U (V ab2) pf iu dn dn)&&(U (V 0x54d6cf0d184e5c774914b8c849f6210237a0) sf ry eh dt))&&((U (V 0x4d0d008e5566dc) jh kd a6 a6)&&(U (V 0x54d4d048f5ce6c16446037428537d67958d46196dc01b15a) iv mb el et)))&&((U (V 0x8537967d58140d901c05b09a4a2) za mr a6 a6)&&(U (V 0x7ca8c88066854c46025c2701500) 40812150822 s7 dj df)))&&(([fd,fg,fk,fb,fc].all (fun r=>(fg::[fd,fk,fb,fc]).contains r))&&([fd,fk,fb,fc].all (fun r=>(fb::[fd,fk,fc]).contains r))))))&&(((((((([fd,fk,fc].all (fun r=>(fk::[fd,fc]).contains r))&&(U (V 0x161979f) it jc dl dl))&&((U (V 0x6c16436828537d5814) ic ic dz ds)&&(U (V 0x6cf75160e0c914b0084947a0) sf rz ep dy)))&&((U (V 0x6c16046436828537967d581401c4a2) gf gu du dk)&&(ex.all (fun a=>du.contains a))))&&(([fd,fg,fk,fb,fc].all (fun r=>(fb::[fd,fg,fk,fc]).contains r))&&([fd,fg,fk,fc].all (fun r=>(fg::[fd,fk,fc]).contains r))))&&(((((dl.all (fun a=>a==fd||ep.contains a))&&([fd,fk,fc].all (fun r=>(fd::[fk,fc]).contains r)))&&(([fk,fc].all (fun r=>(fk::[fc]).contains r))&&(U (V 0x6106cf64c75100a0c904614b49c55b4d85dd7a27de) iv ik a6 a6)))&&((U (V 0x50d54f5d14ce0870c914b04869981f) xo gm a6 a6)&&(U (V 0x2441c318054a4c94863dc35b318) 2929344 wq dm dm)))&&((U (V 0x1884943db31a) 2396736 s9 dm di)&&(U (V 0x6cd54f0cc6474c904661349501269951b098) 255590415 ad4 ea eb))))&&(((((er.all (fun a=>du.contains a))&&([fd,fg,fk,fb].all (fun r=>(fk::[fd,fg,fb]).contains r)))&&(([fd,fg,fb].all (fun r=>(fg::[fd,fb]).contains r))&&([fd,fb].all (fun r=>(fb::[fd]).contains r))))&&((U (V 0x35b39d41a4e15235a0) 5857280 nz a6 a6)&&(U (V 0x6cd85054f0ce6477ca4c904861379649501469981c01b09a) gf oq a6 a6)))&&((U (V 0x5c48c050a80608b55c8580dd4a2) mm ml dm dj)&&(U (V 0x44e1428497868c8) jk ac7 du du))))&&(((((U (V 0x71b69958f50d44b5cb409387) ac5 sw a6 a6)&&(U (V 0x3cd2470d905b15d) 174762 ac5 a6 a6))&&((U (V 0x70d6cf60c7512812431802c510789f) mj kl df dg)&&(U (V 0x5c47438c050a68980608b55c8584a2) jj mj di df)))&&((U (V 0x849808) su s9 di di)&&(U (V 0x8569d823) 14176747533 it a6 a6)))&&((U (V 0xd48f6114c364509951b69d) 119275527 s3 a6 a6)&&([63,fl,fe,ff,fd,fg,fk,fb,fc].all (fun r=>(fk::[63,fl,fe,ff,fd,fg,fb,fc]).contains r))))))&&(((((((([63,fl,fe,ff,fd,fg,fb,fc].all (fun r=>(fd::[63,fl,fe,ff,fg,fb,fc]).contains r))&&([63,fl,fe,ff,fg,fb,fc].all (fun r=>(fg::[63,fl,fe,ff,fb,fc]).contains r)))&&(([63,fl,fe,ff,fb,fc].all (fun r=>(fb::[63,fl,fe,ff,fc]).contains r))&&([63,fl,fe,ff,fc].all (fun r=>(63::[fl,fe,ff,fc]).contains r))))&&(([fl,fe,ff,fc].all (fun r=>(fc::[fl,fe,ff]).contains r))&&(U (V 0xc40403ca40934644b6dc658) pw my a6 a6)))&&((U (V ab2) 15441978 pw a6 a6)&&(U (V 0x40e102594) 13578291 aa6 a6 a6)))&&(((((U (V 0x69858a4884c7404302341) 323825664 rh a6 a6)&&(U (V 0x3904d951c55b5dd822) 49404370944 iu dn dn))&&((U (V 0x39044e51c55b5da8228e0) 47256354816 pp a6 a6)&&(U (V 0x1025943db31845d41a8a0) nx jj dn dn)))&&((U (V 0x4c758a5cb508) 920346624 wi dh df)&&([4032,fq,fl,fe].all (fun r=>(fe::[4032,fq,fl]).contains r))))&&(([4032,fq,fl].all (fun r=>(fq::[4032,fl]).contains r))&&([4032,fl].all (fun r=>(4032::[fl]).contains r)))))&&(((((U (V ab1) gg gg dg df)&&(U (V ab4) gg gg dl df))&&((U (V 0x11000f0cc7226216de) kb lv a6 a6)&&(U (V zj) ow oi a6 a6)))&&((U (V ab4) ux aa4 a6 a6)&&(U (V 0xc43ca40944b6dc) 939753528 ns a6 a6)))&&((U (V 0x18d1cc2d1001619) 587204835 wo a6 a6)&&(U (V 0x39108569d823) yi ru a6 a6))))&&(((((U (V 0x80d68c3ca8476c64043841442c3442881700) 212211 yi a6 a6)&&([63,4032,fq,fe].all (fun r=>(4032::[63,fq,fe]).contains r)))&&(([63,fq,fe].all (fun r=>(fq::[63,fe]).contains r))&&([63,fe].all (fun r=>(fe::[63]).contains r))))&&(([63].all (fun r=>(63::[]).contains r))&&(i3 mb 10 14 ej)))&&((i3 ku 10 14 ei)&&(i3 po 11 14 ew)))))=AC:=by decide +kernel
abbrev tG:=G f1
abbrev tK:=H f1
abbrev tL:=F f1
abbrev tN:=E f1
abbrev wA:=G tG
abbrev wM:=H tG
abbrev wR:=G tK
abbrev xK:=H tL
abbrev xL:=F tL
abbrev yY:=F tG
abbrev yZ:=E tG
abbrev zB:=H tK
abbrev zC:=F tK
abbrev zD:=E tK
abbrev zE:=G tL
abbrev zF:=E tL
abbrev zG:=G tN
abbrev zH:=F tN
abbrev zI:=H tN
abbrev zJ:=E tN
abbrev qg:=O (H wM)
lemma g6:((((((((i3 s4 11 14 (B 3963))&&(((B 3963).all (fun a=>dp.contains a))&&(i3 gl 11 14 en)))&&((((i3 io 11 14 ef)&&(ef.all (fun a=>dg.contains a)))&&(U (V 0x28d70f10c181603649) gg gg dk df))&&(i3 gg 10 14 dk)))&&((((i3 ui 10 14 dx)&&(U (V 0x1d3214) 6442451334 lm di di))&&(i3 xn 12 14 dt))&&(i3 po 11 14 dz)))&&((((U (V 0x4c758a508) kd jv dp dp)&&(U (V 0x7147cf54a88a8496c88084044c41c3382642341) oq gu dp dk))&&(i3 yh 11 14 dy))&&(i3 iw 9 14 ec)))&&(((((i3 io 11 14 ds)&&((U (V 0x6506cf74e60e70d68c44c7ca8061c42438432c22008c0) os gm a6 a6)&&(U (V 0x31034f60464370068248a4c958650805b) rg os a6 a6)))&&((((U (V 0x20d08c69118160564b) 117469639 vn a6 a6)&&(U (V 0x1d3296192214) 385971671 rg a6 a6))&&(U (V 0x3db31845d39a) xr jj di di))&&(di.all (fun a=>a==fl||dx.contains a))))&&(((([fl,fe,ff].all (fun r=>(fl::[fe,ff]).contains r))&&(dw.all (fun a=>dn.contains a)))&&(U (V 0x38908b3210231a0) 20805 mo dt dt))&&(U (V 0x6cf60c75168e) lq tu dt dt)))&&((((U (V 0x70d6cf69160e1070c908b00841961d31a29f0e10231a0) os gm dm di)&&(em.all (fun a=>dm.contains a)))&&([fd,fk,fb,fh,fc].all (fun r=>(fd::[fk,fb,fh,fc]).contains r)))&&([fk,fb,fh,fc].all (fun r=>(fh::[fk,fb,fc]).contains r)))))&&((((([fk,fb,fc].all (fun r=>(fb::[fk,fc]).contains r))&&((df.all (fun a=>a==fk||dt.contains a))&&(df.all (fun a=>a==fc||dw.contains a))))&&((((U (V 0x38c51269881e) 65447116800 rt dj dj)&&(U (V 0x5c47438c02c250a68980655c8584a2) 49085156205 gx ds dw))&&(U (V 0x6906ca3c87442c3442) 469878556 kh a6 a6))&&([63,4032,fq,fl,fe,ff].all (fun r=>(fq::[63,4032,fl,fe,ff]).contains r))))&&(((([63,4032,fl,fe,ff].all (fun r=>(63::[4032,fl,fe,ff]).contains r))&&([4032,fl,fe,ff].all (fun r=>(fl::[4032,fe,ff]).contains r)))&&([4032,fe,ff].all (fun r=>(ff::[4032,fe]).contains r)))&&([4032,fe].all (fun r=>(4032::[fe]).contains r))))&&((((i3 gn 12 14 ed)&&(i3 gg 10 14 ek))&&(i3 po 11 14 ev))&&(i3 s4 11 14 (B 3067)))))&&((((((((B 3067).all (fun a=>dp.contains a))&&(i3 gl 11 14 eu))&&(i3 gg 10 14 ey))&&(U (V 0x1d004f64c2446c0706) gg gg dr df))&&((((i3 gg 10 14 dr)&&(i3 gn 12 14 dh))&&(i3 gg 10 14 df))&&(i3 po 11 14 dl)))&&((((i3 s4 11 14 dp)&&(i3 gl 11 14 dj))&&(i3 io 11 14 dg))&&(U (V 0x30e18861a7a0) 11995755200 sq a6 a6)))&&((((U (V 0x7016436c06854133553d239711971b11809d59f42135e523) mb iv a6 a6)&&(U (V 0x39008420a516822) ph ga a6 a6))&&(U (V 0x8926048444c46437015417c0580) jz lc a6 a6))&&(U (V 0x1438c07455c28d579261779412189e7235a0) 53448278065 mm a6 a6))))=AC:=by decide +kernel
abbrev uV:=H g6
abbrev uW:=E g6
abbrev vC:=F g6
abbrev vD:=G g6
lemma k4:((((((((f5 kw 136577025 16777224 255 0 0 4 fW)&&(f5 lj St zx pe 32 34 7 fX))&&((f5 wy 134250497 16781320 511 0 0 3 fY)&&(f5 jf 19595788290 33554448 255 0 0 4 eJ)))&&((f5 ol 1207992320 8606715904 511 0 0 4 eK)&&(f5 ks 402687040 16847360 kf jt 0x21861 6 eL)))&&((f5 iw L8 zw gb gi 0x922924924961 9 eM)&&(f5 zo 2359363 524936 kf 0 0 5 eO)))&&(((((f5 iw L8 zw gb jg 0x9238e38e38e2861 8 eP)&&(f5 ae9 1311043 524420 pe 32 32 4 eQ))&&((f5 3933135 3408195 524940 gb 2080 2209 7 eR)&&(f5 mo 38654705920 8589937152 511 0 0 3 eS)))&&((f5 yj 20810342403 8640860184 fx ok af3 11 eU)&&(f5 ut 268443648 570621952 255 0 0 4 eW)))&&((f5 kn 19730006018 8623489048 kf 32 33 6 eX)&&(f5 jn vb 100745856 ii gj 0x218e18e3 8 eY))))&&(((((f5 ry 40802230528 8590084736 ii gp 0x8648e38e3 8 Oi)&&(f5 ui 6579855362 8691138572 0xffffffffffffff gp 0x862865965 10 Oj))&&((f5 th 3145986 524940 kf 32 33 5 Om)&&(f5 rk 136617987 50860040 gb gi 0x8618e38e38e3 8 On)))&&((f5 tv 38792069120 9202302976 kf 32 33 5 Oo)&&(f5 md uz 67191296 ki 2080 2144 6 Op)))&&((f5 oj 3186944 541312 kf gq 0x8a28a2 7 Oq)&&(f5 oi 41218 17036 kf 2080 2145 6 Ot))))&&(((((f5 7079643 6554691 524952 gb jt 0x228a0 7 Ou)&&(f5 uh 20673986563 50855952 ki gq 0x8a28a0 7 Ow))&&((f5 nh 134258755 50336392 ii gq 0x861861 7 Oz)&&(f5 wp 402694146 100745244 gb 32 32 7 Pb)))&&((f5 rg 273948675 ad9 fj gi 0x8a28a4921864 9 Pc)&&(f5 yu 24970010627 ad9 fp gc 0x208a28a2965 10 Pd)))&&((f5 md uz 67191296 ki 2080 2210 7 Pe)&&(f5 zm 262211 8915104 kf 0 0 3 Pf))))=AC:=by decide +kernel
abbrev xQ:=G k4
abbrev xU:=H k4
abbrev xX:=F k4
abbrev yB:=E k4
lemma k5:((((((((f5 tm xl 8589937208 ii 32 33 5 Pg)&&(f5 tz 37583323203 8598850216 fs gj 0x228228a4 8 Ph))&&((f5 ou 409239553 16846872 gb jt 0x238e3 8 Pk)&&(f5 ko 23896006656 101269504 gb 32 32 6 Pn)))&&((f5 oe 19730046978 8623554584 gb gq 0x8618a2 7 Po)&&(f5 lj St zx pe 0 0 5 Pr)))&&((f5 mb ad0 ae0 fs gc 0x238e58a2965 10 Pu)&&(f5 oi 41218 17036 kf gq 0x8a28a2 7 Pw)))&&(((((f5 li 18656296961 8606781464 ii gq 0x8e2863 8 Pz)&&(f5 s4 409248835 50926232 fp 32 32 11 Qd))&&((f5 rt 53022588928 9152172032 fj gp 0x8628a28a4 9 Qe)&&(f5 ue 37581234176 596250624 gb 32 32 6 Qf)))&&((f5 ty 37717581824 9186185216 fs gq 0x8a28a1 10 Qj)&&(f5 ng ad6 ae1 gb 32 32 8 Qo)))&&((f5 ng ad6 ae1 gb gp 0x8e18e38e1 8 Qp)&&(f5 s8 ad8 100663948 pe 2080 2210 7 Qq))))&&(((((f5 zb 6576668930 8690598540 gb 32 32 8 Qr)&&(f5 ku 134259011 117461644 fj gj 0x218628e1 10 Qs))&&((f5 mn 38657851392 zv kf 0 0 5 Rm)&&(f5 kj 2400259 9048104 ii 32 34 8 Rn)))&&((f5 nm 3145984 8391212 pe 0 0 4 Ro)&&(f5 pl 38654738688 8590084652 ki 32 32 6 Rp)))&&((f5 ju 402695168 570624640 gb 32 33 7 Rq)&&(f5 uo 402695170 570624696 mg gj 0x218a48e1 9 Rr))))&&(((((f5 xv 38657851648 8598325804 gb jt 0x228a1 7 Rs)&&(f5 nx 52619935745 8598523960 fs gc 0x219248e4923 9 Rt))&&((f5 xb 57318572033 9219080252 fp 32 32 10 Ru)&&(f5 py 409207873 562039352 fs jt 0x228e2 8 Rv)))&&((f5 aa8 409207875 596118200 fp gc 0x218e28a5924 10 Rw)&&(f5 mx vb ac6 kx 32 32 8 Ry)))&&((f5 mx vb ac6 kx 32 32 8 Rz)&&(f5 iv ye zr fs gq 0x8638e3 9 Sh))))=AC:=by decide +kernel
abbrev yH:=G k5
abbrev yJ:=H k5
abbrev yM:=F k5
abbrev yO:=E k5
lemma k6:((((((((f5 aa3 3178752 8538624 kf 0 0 4 Sj)&&(f5 nm 3145984 8391212 pe 0 0 3 Sk))&&((f5 na 272891907 596115504 gb jt 0x22860 6 Sl)&&(f5 yc 35567730689 9143717928 gb gj 0x228a2820 6 Sm)))&&((f5 mi 53016035329 9143783480 fj gp 0x8608628a2 8 Sn)&&(f5 ac3 ad8 637536940 0x7ffffff 2080 2145 6 Tl)))&&((f5 vo ob 637749948 nl gc 0x238218e38e2 10 Tm)&&(f5 wm 137363712 612370988 ki 32 33 6 Tn)))&&(((((f5 ja xk zy fj gq 0x8628e2 8 To)&&(f5 mh 56237229312 9193916988 fj jt 0x218e2 8 Tp))&&((f5 ja xk zy fj gp 0x8a29228a2 9 Tu)&&(f5 uq 273940481 629145652 gb jt 0x228a1 6 Tx)))&&((f5 tq xl 202800 ii 32 32 4 Ty)&&(f5 jj 39866073089 9219080236 fs gc 0x218a18a38e3 8 Tz)))&&((f5 xq 40802230530 8590084780 fj jt 0x21862 8 Ua)&&(f5 xm 41875972419 8590088876 fi gi 0x8218629248e3 10 Uf))))&&(((((f5 ph 41879380291 8599001772 ft 32 32 11 Ug)&&(f5 kj 2400259 9048104 ii gq 0x861860 6 Ul))&&((f5 mm 39731855361 zv gb 32 32 5 Um)&&(f5 rz 38657884416 8598473216 ii gj 0x218e38e3 8 Up)))&&((f5 xy 36641439746 9160362664 ki 32 32 7 Vd)&&(f5 nv 55163528259 9177340600 ft jg 0x9228a18a18e7965 12 Ve)))&&((f5 ab9 268444995 654530740 nl jt 0x228a2 9 Vh)&&(f5 wc 3440961 8542764 fj gp 0x8238a3862 7 Vi))))&&(((((f5 nt xf zq fx gj 0x219628a0 9 Vj)&&(f5 ml 52881785921 553650224 gb 32 33 7 Vp))&&((f5 tn 57176753473 620759092 fj 2080 2081 7 Vr)&&(f5 vp uz 612583936 fs gq 0x8a2820 7 Vu)))&&((f5 wg va 562240056 fp jl 0x821861965861924924 9 Vx)&&(f5 aa5 409994498 646449852 fx gq 0x8638e1 10 Vy)))&&((f5 mb ad0 ae0 fs gq 0x8628e2 9 Wb)&&(f5 iv ye zr fs gj 0x238a2962 9 Wj))))=AC:=by decide +kernel
abbrev yQ:=G k6
abbrev yT:=H k6
abbrev yX:=F k6
abbrev zA:=E k6
lemma v9:(((((f5 ad4 136618048 50860672 ii gj 0x238e18e3 8 Ws)&&((f5 oq rf 101270144 fj gi 0x9238618228a2 8 Xa)&&(f5 yd 41877241859 8912932 ki 0 0 5 Xb)))&&((((f5 kl yf zz fs 32 33 8 Xd)&&(f5 pn 36507262978 8590068392 gb 2080 2144 5 Xe))&&(f5 kl yf zz fs gj 0x228a18e3 8 Xf))&&(f5 pk 40802189570 8589937324 gb jt 0x238a2 7 Xu)))&&((f5 xp 40805376258 8598997676 fp jl 0x9a58e69a39a29a59a6 11 Xv)&&((f5 xn 40939593986 9236531884 vl 32 32 12 Xw)&&(f5 yh 24032355584 8691204736 fx pu 0x268e49219a39a69a6 11 Nb))))&&((((f5 tu 39728480577 8590088748 fj gq 0x8e4923 8 Nj)&&(f5 wz 57318573377 9219082812 fo 32 32 11 Ns))&&(f5 nt xf zq fx gj 0x228a08a2 9 Nv))&&(f5 yo 19333645314 8590459544 ii 2080 2080 6 Ny)))=AC:=by decide +kernel
lemma d5:(((((((k9 gn pt rq fo)&&((k9 kr va 16847384 kx)&&(k9 gu sn te fj)))&&(k9 iq wt L0 fp))&&((k9 jd yv zu mg)&&(k9 gg kc ts fs)))&&((((k9 gl pg rp fp)&&((k9 gw s6 tr fj)&&(k9 io vj vk fi)))&&((k9 gv ob ro fj)&&(k9 ip ad7 ae2 gb)))&&((k9 e5 gy iz fa)&&(k9 fw jx ky fi))))&&((((k9 jo xi zt fs)&&((k9 ik tp vm fs)&&(k9 ib sp tf fj)))&&((k9 gm sg tc fj)&&(k9 gx rx td fi)))&&((k9 ga lg ly ft)&&(k9 gf nq np fj))))&&((((k9 fu jr kg fj)&&((k9 fz kk ll fo)&&(k9 fm ia il fi)))&&((k9 ie rf uv fp)&&(k9 ij kc rc fx)))&&((k9 ig rv tb fi)&&(k9 gk ny oo gh))))=AC:=by decide +kernel
abbrev q6n:=N (H (E d5))
abbrev q6y:=E d5
abbrev q6z:=H d5
abbrev tD:=F d5
abbrev tT:=G d5
abbrev tU:=N (E q6z)
abbrev tW:=O (H q6y)
abbrev uA:=O (E tD)
abbrev uS:=G q6y
abbrev vB:=N (E tD)
abbrev vG:=E q6y
abbrev vH:=O (F q6z)
abbrev vL:=H q6z
abbrev vW:=O (E q6z)
abbrev vX:=F q6y
abbrev wE:=N (E tT)
abbrev wP:=F tD
abbrev xC:=N (H tT)
abbrev xG:=H tD
abbrev zM:=G q6z
abbrev qh:=N vG
abbrev ql:=G tT
abbrev qm:=O vL
abbrev qn:=N (F q6z)
abbrev qo:=O (H tT)
abbrev qv:=O (E tT)
lemma g4:((((((((((d4 gn 32 34 12 eN)&&(d4 kr gp 0x965861924 9 eT))&&(d4 gn 32 32 12 eV))&&(d4 gn 32 33 12 Ok))&&((((d4 gn 32 34 12 Ol)&&(d4 gu 32 33 9 Os))&&(d4 gu gi 0x8628a49248a2 9 Ov))&&(d4 gu gj 0x218a2864 9 Ox)))&&((((d4 gu 32 32 9 Oy)&&(d4 gu gc 0x249218638e1 9 Pa))&&(d4 iq gc 0x249a28648a2 10 Pi))&&(d4 iq 32 32 10 Pj)))&&((((d4 iq 32 33 10 Pl)&&(d4 iq gi 0x9238a48a48e2 10 Pm))&&(d4 jd gj 0x208e1861 8 Pp))&&(d4 jd 32 32 8 Pq)))&&(((((((d4 jd jl 0x8e38618628a28a18a2 8 Ps)&&(d4 gn vr vq 12 Pt))&&(d4 gn 32 33 12 Pv))&&(d4 gg gi 0x9668618a38a5 10 Px))&&((((d4 gg gc 0x218a18e5962 10 Py)&&(d4 gg gp 0x8618a28a5 10 Qa))&&(d4 gg gc 0x258618a28a5 10 Qb))&&(d4 gg we wd 10 Qc)))&&((((d4 gl jg 0x9a59229228a19a6 11 Qg)&&(d4 gl 32 33 11 Qh))&&(d4 gl 32 33 11 Qi))&&(d4 gl 32 32 11 Qk)))&&((((d4 gl 32 33 11 Ql)&&(d4 gl ok af4 11 Qm))&&(d4 gw gc 0x258658e28a1 10 Qn))&&(d4 io 32 32 11 Qt))))&&(((((((d4 gv gc 0x229219648a4 10 Qu)&&(d4 io 32 32 11 Qv))&&(d4 io 32 33 11 Qw))&&(d4 io 32 32 11 Qx))&&((((d4 gv 32 32 9 Qy)&&(d4 ip 32 32 8 Qz))&&(d4 ip 32 32 8 Ra))&&(d4 ip 2080 2145 8 Rb)))&&((((d4 gv 32 32 9 Rc)&&(d4 gv 32 32 9 Rd))&&(d4 gv 32 32 9 Re))&&(d4 gv gi 0x8e29248e3921 9 Rf)))&&((((d4 gw 32 33 9 Rg)&&(d4 gw gc 0x249208a28e3 9 Rh))&&(d4 gw 32 32 9 Ri))&&(d4 gw 32 32 9 Rj))))&&(((((((d4 gw gp 0x8a48648e3 9 Rk)&&(d4 io ab6 ab5 11 Rl))&&(d4 e5 gj 0x23923925 14 Rx))&&(d4 fw gq 0x8a3961 10 Sa))&&((((d4 fw 32 32 10 Sb)&&(d4 jo gq 0x8618a4 9 Sc))&&(d4 jo 32 32 9 Sd))&&(d4 fw 2080 2080 10 Se)))&&((((d4 fw 2080 2145 10 Sf)&&(d4 fw 32 33 10 Sg))&&(d4 fw 32 32 10 Si))&&(d4 ik jt 0x218a2 8 So)))&&((((d4 ik 2080 2145 8 Sp)&&(d4 ik 2080 2145 8 Sq))&&(d4 ik jm 0x228a28a4861922 8 Sr))&&(d4 jo gq 0x8a0861 8 Ss))))=AC:=by decide +kernel
abbrev uH:=G g4
abbrev uJ:=H g4
abbrev uN:=F g4
abbrev uO:=E g4
lemma g5:((((((((((d4 fw jl 0x8658e3861924923922 10 Su)&&(d4 ib 32 32 9 Sv))&&(d4 ib 32 32 9 Sw))&&(d4 ib 32 33 9 Sx))&&((((d4 ib 32 33 9 Sy)&&(d4 ib gc 0x218a29248e4 9 Sz))&&(d4 fw 32 32 10 Ta))&&(d4 fw 32 32 10 Tb)))&&((((d4 gm gq 0x8a28a3 9 Tc)&&(d4 gm gp 0x9228a4963 9 Td))&&(d4 gm 32 33 9 Te))&&(d4 gm 32 33 9 Tf)))&&((((d4 gm gc 0x228a49248e3 9 Tg)&&(d4 fw 32 32 10 Th))&&(d4 fw 32 33 10 Ti))&&(d4 fw jm 0x22924924921922 10 Tj)))&&(((((((d4 gv gi 0x8238a48a48e3 9 Tk)&&(d4 gx gc 0x238618a48a3 10 Tq))&&(d4 ga 2080 2146 11 Tr))&&(d4 ga 2080 2210 11 Ts))&&((((d4 ga 2080 2146 11 Tt)&&(d4 ga 2080 2146 11 Tv))&&(d4 ga 32 33 11 Tw))&&(d4 gf gj 0x228a48e2 9 Ub)))&&((((d4 gf gj 0x248a28e3 9 Uc)&&(d4 gf 32 33 9 Ud))&&(d4 gf gc 0x249249228e2 9 Ue))&&(d4 fu 32 32 9 Uh)))&&((((d4 fu 32 32 9 Ui)&&(d4 fu 32 32 9 Uj))&&(d4 fu 32 32 9 Uk))&&(d4 fu gi 0x8e38a48648e4 9 Un))))&&(((((((d4 ga 32 33 11 Uo)&&(d4 fu 32 32 9 Uq))&&(d4 fu 32 33 9 Ur))&&(d4 fu 32 32 9 Us))&&((((d4 fu 32 32 9 Ut)&&(d4 fu gi 0x8a29249248e3 9 Uu))&&(d4 ga 32 33 11 Uv))&&(d4 ga 32 34 11 Uw)))&&((((d4 ga 32 33 11 Ux)&&(d4 fu gj 0x23823862 8 Uy))&&(d4 fu 32 30 8 Uz))&&(d4 fu gi 0x8618a28a28a2 8 Va)))&&((((d4 ga pu 0x229659628e3965965 11 Vb)&&(d4 e5 jm 0x27a249638a38e3 14 Vc))&&(d4 fz 32 33 11 Vf))&&(d4 fz 32 33 11 Vg))))&&(((((((d4 fz gc 0x218629658a4 11 Vk)&&(d4 fz 32 34 11 Vl))&&(d4 fz 32 33 11 Vm))&&(d4 gx 32 32 9 Vn))&&((((d4 gx 32 32 9 Vo)&&(d4 gx 32 33 9 Vq))&&(d4 gx gj 0x238e2861 9 Vs))&&(d4 fz zg ze 11 Vt)))&&((((d4 kr 32 32 8 Vv)&&(d4 kr 32 32 8 Vw))&&(d4 e5 jm 0x229a69649248e2 14 Vz))&&(d4 fm 32 33 10 Wa)))&&((((d4 fm 32 32 10 Wc)&&(d4 fm 32 33 10 Wd))&&(d4 fm 32 34 10 We))&&(d4 fm 32 32 10 Wf))))=AC:=by decide +kernel
abbrev uQ:=G g5
abbrev uR:=H g5
abbrev uT:=F g5
abbrev uU:=E g5
lemma g8:((((((((d4 fm gj 0x248e38e4 10 Wg)&&((d4 fm 32 32 10 Wh)&&(d4 fm 32 32 10 Wi)))&&((d4 fm 32 32 10 Wk)&&((d4 fm 32 33 10 Wl)&&(d4 fm 32 33 10 Wm))))&&((d4 fm 32 32 10 Wn)&&((d4 fm 32 32 10 Wo)&&(d4 fm gq 0x8e3924 10 Wp))))&&((((d4 fm 32 32 10 Wq)&&(d4 fm jg 0x8618e1966924923 10 Wr))&&(d4 gf 32 32 9 Wt))&&(d4 gf 32 32 9 Wu)))&&(((((d4 gf gp 0x8a49248e2 9 Wv)&&((d4 gf 32 33 9 Ww)&&(d4 fm 32 32 10 Wx)))&&((d4 fm 32 32 10 Wy)&&((d4 fm 32 32 10 Wz)&&(d4 fm gi 0x8a48659248a3 10 Xc))))&&((d4 fm gp 0x8659648a4 10 Xg)&&((d4 fm jg 0x925924925864922 10 Xh)&&(d4 ie gp 0x8228a48a1 9 Xi))))&&((((d4 ie 2080 2146 9 Xj)&&(d4 ie 2080 2146 9 Xk))&&(d4 ie 32 32 9 Xl))&&(d4 ie gi 0x8a39649218a2 9 Xm))))&&(((((d4 ij 32 31 10 Xn)&&((d4 ij 32 31 10 Xo)&&(d4 ij 32 31 10 Xp)))&&((d4 ij 32 31 10 Xq)&&((d4 gg ab0 aa9 9 Xr)&&(d4 ij gr sv 10 Xs))))&&((d4 e5 fy nn 14 Xt)&&((d4 ig 32 33 10 Nc)&&(d4 ig 32 33 10 Nd))))&&((((d4 ig 32 33 10 Nf)&&(d4 ig 32 33 10 Ng))&&(d4 ig gc 0x249249658a3 10 Nh))&&(d4 gk 32 34 12 Ni))))&&(((((d4 fz gi 0x8a29269a69e5 11 Nk)&&((d4 fz 32 35 11 Nl)&&(d4 fz 32 34 11 Nm)))&&((d4 fz 32 33 11 Nn)&&((d4 fz gi 0x9628e4925965 11 No)&&(d4 gk 32 32 12 Np))))&&((d4 gk 32 34 12 Nq)&&((d4 gk 32 33 12 Nr)&&(d4 gk 32 32 12 Nt))))&&((((d4 gk 32 35 12 Nu)&&(d4 gk jm 0x269e29678e38e3 12 Nw))&&(d4 e5 ix ul 14 Nx))&&(d4 e5 fv nj 14 Nz))))=AC:=by decide +kernel
abbrev vQ:=G g8
abbrev vR:=H g8
abbrev vS:=F g8
abbrev vT:=E g8
set_option maxHeartbeats 0 in
lemma q7:(((((((b6 kw 136577025 16777224 255 0 0 4 [] fW dg)&&(b6 lj St zx pe 32 34 7 [] fX dx))&&(b6 wy 134250497 16781320 511 0 0 3 [] fY a6))&&(b6 jf 19595788290 33554448 255 0 0 4 [] eJ dk))&&((((b6 ol 1207992320 8606715904 511 0 0 4 [] eK dj)&&(b6 ks 402687040 16847360 kf jt 0x21861 6 [] eL df))&&(b6 gn pt rq fo 32 34 12 [] eN eb))&&(b6 zo 2359363 524936 kf 0 0 5 [] eO dm)))&&((((b6 ae9 1311043 524420 pe 32 32 4 [] eQ a6)&&(b6 3933135 3408195 524940 gb 2080 2209 7 [] eR dm))&&(b6 mo 38654705920 8589937152 511 0 0 3 [] eS dt))&&(b6 yj 20810342403 8640860184 fx ok af3 11 [] eU ed)))&&((((b6 gn pt rq fo 32 32 12 [fd] eV ed)&&(b6 ut 268443648 570621952 255 0 0 4 [] eW dr))&&(b6 kn 19730006018 8623489048 kf 32 33 6 [] eX eu))&&(b6 jn vb 100745856 ii gj 0x218e18e3 8 [] eY ev)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((b6 ry 40802230528 8590084736 ii gp 0x8648e38e3 8 [] Oi dt)&&(b6 ui 6579855362 8691138572 0xffffffffffffff gp 0x862865965 10 [] Oj dx))&&(b6 gn pt rq fo 32 33 12 [fd,fh] Ok dx))&&(b6 gn pt rq fo 32 34 12 [fd,fk,fh] Ol et))&&((((b6 th 3145986 524940 kf 32 33 5 [] Om a6)&&(b6 rk 136617987 50860040 gb gi 0x8618e38e38e3 8 [] On dg))&&(b6 tv 38792069120 9202302976 kf 32 33 5 [] Oo a6))&&(b6 md uz 67191296 ki 2080 2144 6 [] Op a6)))&&((((b6 oj 3186944 541312 kf gq 0x8a28a2 7 [] Oq dy)&&(b6 gu sn te fj 32 33 9 [] Os eg))&&(b6 oi 41218 17036 kf 2080 2145 6 [] Ot di))&&(b6 7079643 6554691 524952 gb jt 0x228a0 7 [] Ou dg)))&&((((b6 gu sn te fj gi 0x8628a49248a2 9 [] Ov dk)&&(b6 uh 20673986563 50855952 ki gq 0x8a28a0 7 [] Ow dr))&&(b6 gu sn te fj gj 0x218a2864 9 [fg,fb] Ox eu))&&(b6 gu sn te fj 32 32 9 [fg,fb,fh] Oy ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((b6 nh 134258755 50336392 ii gq 0x861861 7 [] Oz a6)&&(b6 wp 402694146 100745244 gb 32 32 7 [] Pb dl))&&(b6 rg 273948675 ad9 fj gi 0x8a28a4921864 9 [] Pc dk))&&(b6 yu 24970010627 ad9 fp gc 0x208a28a2965 10 [] Pd dk))&&((((b6 md uz 67191296 ki 2080 2210 7 [] Pe dx)&&(b6 zm 262211 8915104 kf 0 0 3 [] Pf dm))&&(b6 tm xl 8589937208 ii 32 33 5 [] Pg dm))&&(b6 tz 37583323203 8598850216 fs gj 0x228228a4 8 [] Ph dm)))&&((((b6 iq wt L0 fp gc 0x249a28648a2 10 [fb] Pi dx)&&(b6 iq wt L0 fp 32 32 10 [fk,fb] Pj ed))&&(b6 ou 409239553 16846872 gb jt 0x238e3 8 [] Pk eb))&&(b6 iq wt L0 fp 32 33 10 [fk,fb,fh] Pl eb)))&&((((b6 ko 23896006656 101269504 gb 32 32 6 [] Pn a6)&&(b6 oe 19730046978 8623554584 gb gq 0x8618a2 7 [] Po dg))&&(b6 jd yv zu mg gj 0x208e1861 8 [] Pp di))&&(b6 jd yv zu mg 32 32 8 [fk] Pq dk)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((b6 lj St zx pe 0 0 5 [] Pr a6)&&(b6 jd yv zu mg jl 0x8e38618628a28a18a2 8 [fg,fk] Ps a6))&&(b6 mb ad0 ae0 fs gc 0x238e58a2965 10 [] Pu ej))&&(b6 gn pt rq fo 32 33 12 [fd,fk,fb,fh] Pv ej))&&((((b6 oi 41218 17036 kf gq 0x8a28a2 7 [] Pw dt)&&(b6 gg kc ts fs gi 0x9668618a38a5 10 [] Px em))&&(b6 gg kc ts fs gc 0x218a18e5962 10 [fd] Py ek))&&(b6 li 18656296961 8606781464 ii gq 0x8e2863 8 [] Pz ey)))&&((((b6 gg kc ts fs gp 0x8618a28a5 10 [fd,fh] Qa ei)&&(b6 gg kc ts fs gc 0x258618a28a5 10 [fd,fg,fh] Qb es))&&(b6 s4 409248835 50926232 fp 32 32 11 [] Qd dp))&&(b6 rt 53022588928 9152172032 fj gp 0x8628a28a4 9 [] Qe dj)))&&((((b6 ue 37581234176 596250624 gb 32 32 6 [] Qf dj)&&(b6 gl pg rp fp 32 33 11 [fc] Qh el))&&(b6 gl pg rp fp 32 33 11 [fd,fc] Qi en))&&(b6 ty 37717581824 9186185216 fs gq 0x8a28a1 10 [] Qj eg)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((b6 gl pg rp fp 32 32 11 [fd,fg,fc] Qk eg)&&(b6 gl pg rp fp 32 33 11 [fd,fg,fb,fc] Ql eu))&&(b6 gw s6 tr fj gc 0x258658e28a1 10 [] Qn ea))&&(b6 ng ad6 ae1 gb 32 32 8 [] Qo ef))&&((((b6 ng ad6 ae1 gb gp 0x8e18e38e1 8 [fg] Qp dg)&&(b6 s8 ad8 100663948 pe 2080 2210 7 [] Qq ds))&&(b6 zb 6576668930 8690598540 gb 32 32 8 [] Qr ds))&&(b6 ku 134259011 117461644 fj gj 0x218628e1 10 [] Qs ei)))&&((((b6 io vj vk fi 32 32 11 [] Qt er)&&(b6 io vj vk fi 32 32 11 [fb] Qv ds))&&(b6 io vj vk fi 32 33 11 [fk,fb] Qw ea))&&(b6 io vj vk fi 32 32 11 [fd,fk,fb] Qx ef)))&&((((b6 gv ob ro fj 32 32 9 [] Qy ex)&&(b6 ip ad7 ae2 gb 32 32 8 [4032] Qz dz))&&(b6 ip ad7 ae2 gb 32 32 8 [4032,fe] Ra ds))&&(b6 ip ad7 ae2 gb 2080 2145 8 [63,4032,fe] Rb di)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((b6 gv ob ro fj 32 32 9 [fb] Rc dz)&&(b6 gv ob ro fj 32 32 9 [fk,fb] Rd ew))&&(b6 gv ob ro fj 32 32 9 [fg,fk,fb] Re ev))&&(b6 gv ob ro fj gi 0x8e29248e3921 9 [fg,fk,fb,fh] Rf dl))&&((((b6 gw s6 tr fj 32 33 9 [] Rg eb)&&(b6 gw s6 tr fj gc 0x249208a28e3 9 [] Rh dg))&&(b6 gw s6 tr fj 32 32 9 [63,fl] Ri ez))&&(b6 gw s6 tr fj 32 32 9 [63,fq,fl] Rj ep)))&&((((b6 gw s6 tr fj gp 0x8a48648e3 9 [63,fq,fl,fe] Rk dm)&&(b6 mn 38657851392 zv kf 0 0 5 [] Rm ds))&&(b6 nm 3145984 8391212 pe 0 0 4 [] Ro ds))&&(b6 pl 38654738688 8590084652 ki 32 32 6 [] Rp di)))&&((((b6 ju 402695168 570624640 gb 32 33 7 [] Rq dv)&&(b6 xv 38657851648 8598325804 gb jt 0x228a1 7 [] Rs ds))&&(b6 xb 57318572033 9219080252 fp 32 32 10 [] Ru dq))&&(b6 py 409207873 562039352 fs jt 0x228e2 8 [] Rv dq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((b6 mx vb ac6 kx 32 32 8 [] Ry dv)&&(b6 mx vb ac6 kx 32 32 8 [fc] Rz dl))&&(b6 fw jx ky fi gq 0x8a3961 10 [] Sa dv))&&(b6 fw jx ky fi 32 32 10 [fc] Sb dl))&&((((b6 jo xi zt fs gq 0x8618a4 9 [] Sc eo)&&(b6 jo xi zt fs 32 32 9 [fc] Sd dp))&&(b6 fw jx ky fi 2080 2080 10 [fe] Se dp))&&(b6 fw jx ky fi 2080 2145 10 [fq,fe] Sf dj)))&&((((b6 fw jx ky fi 32 33 10 [fq,fe,ff] Sg dr)&&(b6 fw jx ky fi 32 32 10 [fq,fe,ff,fh] Si dw))&&(b6 aa3 3178752 8538624 kf 0 0 4 [] Sj a6))&&(b6 nm 3145984 8391212 pe 0 0 3 [] Sk a6)))&&((((b6 na 272891907 596115504 gb jt 0x22860 6 [] Sl a6)&&(b6 yc 35567730689 9143717928 gb gj 0x228a2820 6 [] Sm a6))&&(b6 mi 53016035329 9143783480 fj gp 0x8608628a2 8 [] Sn a6))&&(b6 ik tp vm fs jt 0x218a2 8 [] So df)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((b6 ik tp vm fs 2080 2145 8 [4032] Sp dp)&&(b6 ik tp vm fs 2080 2145 8 [4032,fq] Sq dj))&&(b6 ik tp vm fs jm 0x228a28a4861922 8 [4032,fq,ff] Sr a6))&&(b6 jo xi zt fs gq 0x8a0861 8 [] Ss dn))&&((((b6 ib sp tf fj 32 32 9 [] Sv ef)&&(b6 ib sp tf fj 32 32 9 [fg] Sw ey))&&(b6 ib sp tf fj 32 33 9 [fg,fh] Sx er))&&(b6 ib sp tf fj 32 33 9 [fg,fb,fh] Sy ea)))&&((((b6 ib sp tf fj gc 0x218a29248e4 9 [fd,fg,fb,fh] Sz dg)&&(b6 fw jx ky fi 32 32 10 [fq,fe,ff,fh,fc] Ta df))&&(b6 fw jx ky fi 32 32 10 [4032,fq,fe,ff,fh,fc] Tb dk))&&(b6 gm sg tc fj gq 0x8a28a3 9 [] Tc dz)))&&((((b6 gm sg tc fj gp 0x9228a4963 9 [fe] Td ec)&&(b6 gm sg tc fj 32 33 9 [fe,ff] Te dy))&&(b6 gm sg tc fj 32 33 9 [fq,fe,ff] Tf dt))&&(b6 gm sg tc fj gc 0x228a49248e3 9 [4032,fq,fe,ff] Tg di)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((b6 fw jx ky fi 32 32 10 [4032,fq,fe,ff,fg,fh,fc] Th di)&&(b6 fw jx ky fi 32 33 10 [4032,fq,fe,ff,fg,fk,fh,fc] Ti du))&&(b6 gv ob ro fj gi 0x8238a48a48e3 9 [] Tk df))&&(b6 ac3 ad8 637536940 0x7ffffff 2080 2145 6 [] Tl df))&&((((b6 wm 137363712 612370988 ki 32 33 6 [] Tn di)&&(b6 ja xk zy fj gq 0x8628e2 8 [] To dw))&&(b6 mh 56237229312 9193916988 fj jt 0x218e2 8 [] Tp dw))&&(b6 ga lg ly ft 2080 2146 11 [] Tr dr)))&&((((b6 ga lg ly ft 2080 2210 11 [fh] Ts dm)&&(b6 ga lg ly ft 2080 2146 11 [fd,fh] Tt dk))&&(b6 ja xk zy fj gp 0x8a29228a2 9 [] Tu dp))&&(b6 ga lg ly ft 2080 2146 11 [fd,fg,fh] Tv du)))&&((((b6 ga lg ly ft 32 33 11 [fd,fg,fb,fh] Tw dp)&&(b6 uq 273940481 629145652 gb jt 0x228a1 6 [] Tx dn))&&(b6 tq xl 202800 ii 32 32 4 [] Ty a6))&&(b6 jj 39866073089 9219080236 fs gc 0x218a18a38e3 8 [] Tz dn)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((b6 xq 40802230530 8590084780 fj jt 0x21862 8 [] Ua df)&&(b6 gf nq np fj gj 0x228a48e2 9 [] Ub en))&&(b6 gf nq np fj gj 0x248a28e3 9 [fl,ff] Uc ew))&&(b6 gf nq np fj 32 33 9 [fl,fe,ff] Ud ef))&&((((b6 ph 41879380291 8599001772 ft 32 32 11 [] Ug df)&&(b6 fu jr kg fj 32 32 9 [] Uh eo))&&(b6 fu jr kg fj 32 32 9 [fq] Ui ee))&&(b6 fu jr kg fj 32 32 9 [63,fq] Uj dq)))&&((((b6 fu jr kg fj 32 32 9 [63,fq,fl] Uk eh)&&(b6 kj 2400259 9048104 ii gq 0x861860 6 [] Ul a6))&&(b6 mm 39731855361 zv gb 32 32 5 [] Um a6))&&(b6 ga lg ly ft 32 33 11 [4032,fq,fd,fg,fb,fh] Uo dn)))&&((((b6 rz 38657884416 8598473216 ii gj 0x218e38e3 8 [] Up dy)&&(b6 fu jr kg fj 32 32 9 [] Uq ej))&&(b6 fu jr kg fj 32 33 9 [fg] Ur eb))&&(b6 fu jr kg fj 32 32 9 [fd,fg] Us et)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((b6 fu jr kg fj 32 32 9 [fd,fg,fb] Ut dq)&&(b6 ga lg ly ft 32 33 11 [4032,fq,fd,fg,fb,fh,fc] Uv dh))&&(b6 ga lg ly ft 32 34 11 [4032,fq,fl,fd,fg,fb,fh,fc] Uw dj))&&(b6 ga lg ly ft 32 33 11 [4032,fq,fl,ff,fd,fg,fb,fh,fc] Ux dg))&&((((b6 fu jr kg fj gj 0x23823862 8 [] Uy dm)&&(b6 fu jr kg fj 32 30 8 [fd] Uz dn))&&(b6 fu jr kg fj gi 0x8618a28a28a2 8 [fd,fc] Va a6))&&(b6 xy 36641439746 9160362664 ki 32 32 7 [] Vd dl)))&&((((b6 fz kk ll fo 32 33 11 [] Vf dv)&&(b6 fz kk ll fo 32 33 11 [fe] Vg eo))&&(b6 ab9 268444995 654530740 nl jt 0x228a2 9 [] Vh dv))&&(b6 wc 3440961 8542764 fj gp 0x8238a3862 7 [] Vi a6)))&&((((b6 fz kk ll fo 32 34 11 [63,fq,fe] Vl eh)&&(b6 fz kk ll fo 32 33 11 [63,fq,fe,ff] Vm dw))&&(b6 gx rx td fi 32 32 9 [] Vn dw))&&(b6 gx rx td fi 32 32 9 [4032] Vo ee)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((b6 gx rx td fi 32 33 9 [63,4032] Vq eh)&&(b6 tn 57176753473 620759092 fj 2080 2081 7 [] Vr dn))&&(b6 gx rx td fi gj 0x238e2861 9 [63,4032,ff] Vs dn))&&(b6 vp uz 612583936 fs gq 0x8a2820 7 [] Vu a6))&&((((b6 kr va 16847384 kx 32 32 8 [] Vv dh)&&(b6 kr va 16847384 kx 32 32 8 [fl] Vw a6))&&(b6 fm ia il fi 32 33 10 [] Wa eh))&&(b6 mb ad0 ae0 fs gq 0x8628e2 9 [] Wb et)))&&((((b6 fm ia il fi 32 32 10 [fc] Wc el)&&(b6 fm ia il fi 32 33 10 [fd,fc] Wd ec))&&(b6 fm ia il fi 32 34 10 [fd,fk,fc] We eg))&&(b6 fm ia il fi 32 32 10 [fd,fk,fb,fc] Wf en)))&&((((b6 fm ia il fi 32 32 10 [] Wh dq)&&(b6 fm ia il fi 32 32 10 [fc] Wi dh))&&(b6 fm ia il fi 32 32 10 [] Wk dv))&&(b6 fm ia il fi 32 33 10 [fc] Wl dz)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((b6 fm ia il fi 32 33 10 [fk,fc] Wm ep)&&(b6 fm ia il fi 32 32 10 [fd,fk,fc] Wn ew))&&(b6 fm ia il fi 32 32 10 [fd,fg,fk,fc] Wo ex))&&(b6 fm ia il fi 32 32 10 [fl,fe,ff] Wq ee))&&((((b6 ad4 136618048 50860672 ii gj 0x238e18e3 8 [] Ws eb)&&(b6 gf nq np fj 32 32 9 [] Wt ea))&&(b6 gf nq np fj 32 32 9 [fd,fg,fb] Wu ds))&&(b6 gf nq np fj 32 33 9 [fd,fb] Ww ef)))&&((((b6 fm ia il fi 32 32 10 [fl,fe,ff,fc] Wx dg)&&(b6 fm ia il fi 32 32 10 [63,fl,fe,ff,fc] Wy du))&&(b6 fm ia il fi 32 32 10 [63,fl,fe,ff,fb,fc] Wz dk))&&(b6 oq rf 101270144 fj gi 0x9238618228a2 8 [] Xa a6)))&&((((b6 yd 41877241859 8912932 ki 0 0 5 [] Xb dm)&&(b6 kl yf zz fs 32 33 8 [] Xd er))&&(b6 pn 36507262978 8590068392 gb 2080 2144 5 [] Xe a6))&&(b6 kl yf zz fs gj 0x228a18e3 8 [fb] Xf dg)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((b6 ie rf uv fp gp 0x8228a48a1 9 [] Xi dh)&&(b6 ie rf uv fp 2080 2146 9 [fl] Xj df))&&(b6 ie rf uv fp 2080 2146 9 [4032,fl] Xk dp))&&(b6 ie rf uv fp 32 32 9 [4032,fq,fl] Xl dl))&&((((b6 ij kc rc fx 32 31 10 [] Xn dg)&&(b6 ij kc rc fx 32 31 10 [63] Xo dl))&&(b6 ij kc rc fx 32 31 10 [63,fe] Xp dp))&&(b6 ij kc rc fx 32 31 10 [63,fq,fe] Xq df)))&&((((b6 gg kc ts fs ab0 aa9 9 [] Xr a6)&&(b6 pk 40802189570 8589937324 gb jt 0x238a2 7 [] Xu dt))&&(b6 xn 40939593986 9236531884 vl 32 32 12 [] Xw dt))&&(b6 ig rv tb fi 32 33 10 [] Nc dz)))&&((((b6 ig rv tb fi 32 33 10 [fe] Nd ec)&&(b6 ig rv tb fi 32 33 10 [fe,ff] Nf dx))&&(b6 ig rv tb fi 32 33 10 [fl,fe,ff] Ng ds))&&(b6 gk ny oo gh 32 34 12 [] Ni dz)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma y8:(((((b6 tu 39728480577 8590088748 fj gq 0x8e4923 8 [] Nj dt)&&((b6 fz kk ll fo 32 35 11 [fk,fc] Nl es)&&(b6 fz kk ll fo 32 34 11 [fk,fb,fc] Nm ek)))&&((b6 fz kk ll fo 32 33 11 [fk,fb,fh,fc] Nn em)&&((b6 gk ny oo gh 32 32 12 [fe] Np dt)&&(b6 gk ny oo gh 32 34 12 [4032,fe] Nq ec))))&&((b6 gk ny oo gh 32 33 12 [4032,fe,ff] Nr dx)&&((b6 wz 57318573377 9219082812 fo 32 32 11 [] Ns ds)&&(b6 gk ny oo gh 32 32 12 [4032,fl,fe,ff] Nt ds))))&&((b6 gk ny oo gh 32 35 12 [63,4032,fl,fe,ff] Nu dy)&&((b6 nt xf zq fx gj 0x228a08a2 9 [] Nv di)&&(b6 yo 19333645314 8590459544 ii 2080 2080 6 [] Ny a6))))=AC:=by decide +kernel
lemma s0:a5 kw dg 4:=f6 (O (G xQ)) a9 (G (G q7))
lemma s1:a5 me dg 4:=Z (O (G zN)) s0
lemma h7:a5 jf dg 4:=Z (N (G zN)) s1
lemma n6:a5 lf dn 4:=Z (O (H zN)) h7
lemma Kg:a5 ms dk 4:=Z (N (H zN)) n6
lemma Co:a5 ss di 4:=Z (O (F zN)) Kg
lemma O6:a5 vd di 4:=Z (N (F zN)) Co
lemma Kh:a5 lj dx 7:=f6 (N (G xQ)) (I (b8 q6w O6) a9) (H (G q7))
lemma fZ:c4 wy 3:=m4 (O (H xQ)) a9 (F (G q7))
lemma W2:c4 vw 3:=c7 (Z (N (E zN)) (b7 fZ))
lemma Jq:c4 vi 3:=c7 (Z (O (G xR)) (b7 W2))
lemma Jr:a5 jf dk 4:=f6 (N (H xQ)) a9 (E (G q7))
lemma eZ:a5 mv dk 4:=Z (N (G xR)) Jr
lemma Js:a5 mv dr 4:=Z (O (H xR)) eZ
lemma Cb:a5 od dr 4:=Z (N (H xR)) Js
lemma fB:a5 od dm 4:=Z (O (F xR)) Cb
lemma U7:a5 kw dm 4:=Z (N (F xR)) fB
lemma Cc:a5 so dm 4:=Z (O (E xR)) U7
lemma F9:a5 lx di 4:=Z (N (E xR)) Cc
lemma G0:a5 si di 4:=Z (O (G xS)) F9
lemma U8:a5 s9 di 4:=Z (N (G xS)) G0
lemma Jt:a5 1235 df 4:=Z (O (H xS)) U8
lemma fC:a5 yq dj 4:=Z (N (H xS)) Jt
lemma G1:a5 ya dg 4:=Z (O (F xS)) fC
lemma I7:a5 pc dg 4:=Z (N (F xS)) G1
lemma fD:a5 ad1 df 4:=Z (N (E xS)) n6
lemma fE:a5 ol dj 4:=f6 (O (F xQ)) a9 (G (H q7))
lemma I8:a5 ov df 4:=Z (O (G xT)) fE
lemma U9:a5 pr dj 4:=Z (N (G xT)) G1
lemma Cd:a5 nd df 4:=Z (O (H xT)) U9
lemma Ce:a5 uy df 4:=Z (N (H xT)) Cd
lemma V0:a5 ks df 6:=f6 (N (F xQ)) (I I8 (I fD (I Ce a9))) (H (H q7))
lemma Ju:a5 wq dm 6:=Z (O (F xT)) V0
lemma V1:a5 lk dk 6:=Z (N (F xT)) Ju
lemma V2:a5 im di 6:=Z (O (E xT)) V1
lemma fF:a5 oj di 6:=Z (N (E xT)) V2
lemma N7:a5 lz di 4:=Z (O (G xM)) Js
set_option maxHeartbeats 0 in
lemma q6j:b6 iw L8 zw gb gi 0x922924924961 9 [] eM dx=AC:=by decide +kernel
lemma Jv:a5 iw dx 9:=f6 (O (E xQ)) (I Kh (I (b5 3831 Jq) (I (b8 q6w N7) (I (b8 q6w O6) (I (b8 tS (Z (O (E xS)) I7)) (I (b8 q6w G0) (I (b8 q6w fF) (I (b8 q6w F9) a9)))))))) q6j
lemma V3:a5 vt dh 4:=Z (N (H xM)) I8
lemma V4:a5 ln di 4:=Z (O (F xM)) U9
lemma Jw:a5 zo dm 5:=f6 (N (E xQ)) a9 (E (H q7))
lemma Cf:a5 sr di 5:=Z (N (F xM)) Jw
lemma q6k:b6 iw L8 zw gb jg 0x9238e38e38e2861 8 [] eP di=AC:=by decide +kernel
lemma Cg:a5 iw di 8:=f6 (O (G xU)) (I V2 (I fF (I Cf (I F9 (I G0 (I V4 (I Co (I O6 (I N7 (I (b5 3839 Jq) a9)))))))))) q6k
lemma Ch:a5 sk dr 8:=Z (O (E xM)) Cg
lemma Ci:a5 je dj 8:=Z (N (E xM)) Ch
lemma Cj:a5 iu dj 8:=Z (O (G wS)) Ci
lemma fG:a5 sh dh 8:=Z (N (G wS)) Cj
lemma fH:a5 7188507 dh 8:=Z (O (H wS)) fG
lemma fI:a5 mt ed 7:=Z (N (H wS)) Kh
lemma fJ:a5 ad5 dm 4:=Z (O (F wS)) U7
lemma fK:c4 ae9 4:=m4 (N (G xU)) (I W2 a9) (G (F q7))
lemma Ck:a5 sc dm 7:=Z (O (E wS)) (f6 (O (H xU)) (I Jw (I (b5 4031 fK) a9)) (H (F q7)))
lemma Jx:a5 ou dh 7:=Z (N (E wS)) Ck
lemma V5:a5 vs dh 7:=Z (O (G zK)) Jx
lemma N8:a5 mo dt 3:=f6 (N (H xU)) a9 (F (F q7))
set_option maxHeartbeats 0 in
lemma q6l:b6 kr va 16847384 kx gp 0x965861924 9 [] eT ed=AC:=by decide +kernel
lemma fL:a5 kr ed 9:=f6 (d6 qo (H (G uH))) (I (b8 vI Cb) (I (b8 vI (Z (N (F wS)) fJ)) (I (b8 tP V5) (I (b8 tP Jx) (I (Z (N (G zK)) N8) (I (Z (O (H zK)) N8) a9)))))) q6l
lemma Cl:a5 L7 df 6:=Z (O (E zK)) Ju
lemma N9:a5 kv dg 6:=Z (N (E zK)) Cl
lemma V6:a5 kp dj 6:=Z (O (G wT)) N9
lemma Jy:a5 ot dl 6:=Z (N (G wT)) V6
lemma O0:a5 mf dh 6:=Z (O (H wT)) Jy
lemma O1:a5 rl dg 6:=Z (O (F wT)) N9
lemma fM:a5 lc dg 6:=Z (N (F wT)) O1
lemma Jz:a5 lc dr 6:=Z (O (E wT)) fM
lemma fN:a5 yp dh 4:=Z (O (G xV)) G1
lemma O2:c4 nz 3:=c7 (Z (N (G xV)) (b7 W2))
lemma Ka:a5 nd dl 4:=Z (N (H xV)) Cd
lemma Kb:a5 ae7 dh 4:=Z (O (F xV)) Ka
lemma O3:a5 lm di 4:=Z (N (F xV)) N7
lemma fP:a5 yz dr 4:=Z (O (E xV)) O3
lemma Kc:a5 ut dr 4:=f6 (N (F xU)) a9 (H (E q7))
lemma Kd:a5 lp dh 4:=Z (N (E xV)) Kc
lemma fQ:a5 ms dj 4:=Z (N (G uX)) Ce
lemma fR:a5 kn eu 6:=f6 (O (E xU)) (I (b8 xB fQ) a9) (F (E q7))
lemma fS:a5 la ev 6:=Z (N (H uX)) fR
lemma fT:a5 re dr 6:=Z (N (F uX)) N9
lemma fU:a5 jn ev 8:=f6 (N (E xU)) (I (b8 (O qp) Ka) (I (b8 (N qp) (Z (O (G uX)) h7)) (I fS (I (b8 (N qp) (Z (O (F uX)) Kc)) (I (b8 (N qp) fT) a9))))) (E (E q7))
lemma Ke:a5 ic dx 8:=Z (O (G xW)) fU
lemma V7:a5 74898 df 4:=Z (N (G xW)) V3
lemma Cm:a5 24966 df 4:=Z (O (H xW)) V7
lemma I9:a5 aa0 di 4:=Z (N (H xW)) Cm
lemma O4:a5 lp dg 4:=Z (O (F xW)) Kd
lemma Kf:a5 uc dl 4:=Z (N (F xW)) O4
lemma fV:a5 ad2 dg 4:=Z (O (E xW)) Kf
lemma V8:a5 aa2 di 4:=Z (N (E xW)) fV
lemma Ak:a5 af0 di 4:=Z (O (G zO)) V8
lemma Fm:a5 ry dt 8:=f6 (O (G xX)) (I (b8 q6m Ak) (I (b8 q6m V4) (I (b8 q6m V8) (I (b8 q6m I9) (I N8 (I (b8 q6m V2) a9)))))) (G (G q8))
lemma Xz:a5 ui dx 10:=f6 (N (G xX)) (I (b8 tS Kd) (I (b8 q6w O3) (I (b8 q6w F9) (I Ke (I Kh (I (Z (O (H zO)) Fm) a9)))))) (H (G q8))
lemma Fn:c4 th 5:=m4 (O (H xX)) (I W2 a9) (G (H q8))
lemma Al:c4 oy 5:=c7 (Z (O (F zO)) (b7 Fn))
lemma R5:c4 ke 5:=c7 (Z (N (F zO)) (b7 Al))
lemma I0:c4 kd 5:=c7 (Z (O (E zO)) (b7 R5))
lemma Ya:a5 vv dg 4:=Z (N (E zO)) s1
lemma Yb:a5 so dg 4:=Z (O (G xY)) h7
lemma R6:a5 rk dg 8:=f6 (N (H xX)) (I s1 (I I7 (I Ya (I Yb (I s0 (I G1 (I N9 (I O1 a9)))))))) (H (H q8))
lemma Yc:c4 tv 5:=m4 (O (F xX)) (I O2 a9) (F (H q8))
lemma Fo:c4 ug 5:=c7 (Z (O (H xY)) (b7 Yc))
lemma Am:c4 lu 5:=c7 (Z (N (H xY)) (b7 Fo))
lemma R7:c4 ld 5:=c7 (Z (O (F xY)) (b7 Am))
lemma R8:c4 pp 5:=c7 (Z (N (F xY)) (b7 R7))
lemma Fp:c4 kp 5:=c7 (Z (O (E xY)) (b7 R8))
lemma An:c4 ka 5:=c7 (Z (N (E xY)) (b7 Fp))
lemma Yd:c4 oj 5:=c7 (Z (O (G xZ)) (b7 An))
lemma Fq:c4 ae6 5:=c7 (Z (N (G xZ)) (b7 Yd))
lemma Fr:c4 mf 5:=c7 (Z (O (H xZ)) (b7 Fq))
lemma Ye:c4 lk 5:=c7 (Z (N (H xZ)) (b7 Fr))
lemma Fs:c4 la 5:=c7 (Z (O (F xZ)) (b7 Ye))
lemma Yf:c4 yx 4:=c7 (Z (N (F xZ)) (b7 fK))
lemma Yg:c4 ym 4:=c7 (Z (O (E xZ)) (b7 Yf))
lemma Yh:c4 7456512 4:=c7 (Z (N (E xZ)) (b7 Yg))
lemma R9:c4 md 6:=m4 (N (F xX)) (I Fs (I Yh a9)) (E (H q8))
lemma Ao:c4 sj 6:=c7 (Z (O (G qi)) (b7 R9))
lemma Yi:a5 oj dy 7:=f6 (O (E xX)) (I (b8 uI O6) (I (b8 zL (Z (N (G qi)) I9)) (I (b8 uI G0) (I (b8 uI I9) a9)))) (G (F q8))
lemma Ap:a5 2470 di 4:=Z (N (F qi)) V8
lemma S2:a5 910 di 4:=Z (O (E qi)) Ap
lemma Ft:a5 oi di 6:=f6 (N (E xX)) (I S2 (I I9 a9)) (F (F q8))
lemma Aq:a5 ji di 6:=Z (N (E qi)) Ft
lemma L5:a5 ji df 6:=Z (O (G yA)) Aq
lemma Fu:a5 oi df 6:=Z (N (G yA)) L5
lemma L6:a5 ow df 6:=Z (O (H yA)) Fu
lemma Ar:a5 oy dg 6:=Z (N (H yA)) L6
lemma Fv:a5 ke dk 6:=Z (O (F yA)) Ar
lemma As:a5 jh dk 6:=Z (N (F yA)) Fv
lemma Yj:a5 lw dk 4:=Z (O (E yA)) Kg
lemma Fw:a5 wr dm 4:=Z (N (E yA)) I9
lemma Yk:a5 ac9 dk 4:=Z (O (G wB)) Fw
lemma Yl:a5 jz dk 6:=Z (N (G wB)) V1
lemma Ym:a5 mw dr 4:=Z (N (H wB)) Cb
lemma Yn:a5 1235 dg 4:=Z (O (F wB)) Ym
lemma Fx:a5 ko dk 7:=Z (N (F wB)) (f6 (O (G yB)) (I Ar (I I7 (I Yn a9))) (E (F q8)))
lemma Yo:a5 mu dk 7:=Z (O (E wB)) Fx
lemma Fy:a5 gu dk 9:=f6 (d6 xC (F (H uH))) (I V1 (I As (I Yj (I Kg (I Yk (I Yl (I (Z (O (H wB)) Yl) (I Yo a9)))))))) (G (E q8))
lemma Yp:a5 uh dr 7:=f6 (N (G yB)) (I Jz (I Ym (I (Z (O (G yC)) Js) (I fP a9)))) (H (E q8))
lemma Yq:a5 xd dj 7:=Z (N (G yC)) Yp
lemma Yr:a5 mr dj 7:=Z (O (H yC)) Yq
lemma Fz:a5 mu dj 7:=Z (O (F yC)) V5
lemma S3:a5 ic ec 8:=Z (N (F yC)) Ke
lemma F6:c4 jv 5:=c7 (Z (O (E yC)) (b7 I0))
lemma L9:c4 rh 5:=c7 (Z (N (E yC)) (b7 F6))
lemma Ga:c4 ww 5:=c7 (Z (O (G yD)) (b7 L9))
lemma M0:c4 rm 5:=c7 (Z (N (G yD)) (b7 Ga))
lemma I1:c4 mq 5:=c7 (Z (O (H yD)) (b7 M0))
lemma Gb:c4 og 5:=c7 (Z (N (H yD)) (b7 I1))
lemma F7:c4 jp 5:=c7 (Z (O (F yD)) (b7 Gb))
lemma M1:c4 jc 5:=c7 (Z (N (F yD)) (b7 F7))
lemma M2:c4 kq 5:=c7 (Z (O (E yD)) (b7 M1))
lemma Gc:c4 uf 5:=c7 (Z (N (E yD)) (b7 Fq))
lemma Gd:c4 45771 5:=c7 (Z (O (G yE)) (b7 Gc))
lemma Ys:c4 kv 5:=c7 (Z (N (G yE)) (b7 Gd))
lemma At:c4 vg 5:=c7 (Z (O (H yE)) (b7 F6))
lemma Ge:c4 ni 5:=c7 (Z (N (H yE)) (b7 At))
lemma Au:c4 nh 7:=m4 (O (H yB)) (I M0 (I Ys (I Ge (I Gd a9)))) (G (G q9))
lemma S4:c4 oc 7:=c7 (Z (O (F yE)) (b7 Au))
lemma Gf:c4 ae8 7:=c7 (Z (N (F yE)) (b7 S4))
lemma Av:c4 sq 7:=c7 (Z (O (E yE)) (b7 Gf))
lemma M3:c4 ic 7:=c7 (Z (N (E yE)) (b7 Av))
lemma Yt:c4 kn 5:=c7 (Z (O (G vY)) (b7 R8))
lemma rD:b6 gu sn te fj gc 0x249218638e1 9 [fg,fk,fb,fh] Pa dj=AC:=by decide +kernel
lemma Gg:a5 gf dh 9:=Z (O (H qj)) (j8 (e9 fb (O uY) (d9 (d6 xC (H (H uH))) (I (Z (O (F qi)) Yi) a9) (H (F q8))) (e8 qq (e9 fg qr (B6 [fb] (b8 zP Fy)) (e8 (N (E vY)) (e9 fh (O (F vY)) (d9 (d6 xC (E (H uH))) (I (b8 xB U9) (I (b8 xB Yr) (I fR (I (Z (N (H yC)) fS) (I (b8 xB Fz) a9))))) (F (E q8))) (e8 (N (F vY)) (e9 fk (O (H vY)) (d9 (d6 xC (G (F uH))) (I S3 a9) (E (E q8))) (e8 (N (H vY)) (d9 (d6 xC (H (F uH))) (I Fz (I (b5 4063 Yt) (I (b5 4063 M2) (I Yr (I (b5 4063 M3) (I U9 (I (Z (N (G vY)) U9) a9))))))) rD))))))))))
lemma Gh:a5 ln df 4:=Z (N (H qj)) n6
lemma Yu:a5 xh dj 5:=Z (N (F qj)) Cf
lemma Yv:a5 xj dj 5:=Z (O (E qj)) Yu
lemma S5:a5 s7 df 5:=Z (N (E qj)) Yv
lemma Gi:a5 wu dh 5:=Z (O (G yF)) S5
lemma S6:c4 kt 7:=c7 (Z (N (G yF)) (b7 S4))
lemma Yw:a5 2928640 dh 4:=Z (O (H yF)) G1
lemma Yx:a5 vu dh 6:=Z (O (F yF)) O0
lemma Yy:a5 kd dk 6:=Z (O (E yF)) As
lemma Yz:a5 wp dl 7:=f6 (N (H yB)) (I Jy a9) (H (G q9))
lemma Za:a5 pw dl 7:=Z (O (G yG)) Yz
lemma Gj:a5 kz dg 7:=Z (N (G yG)) Za
lemma Zb:a5 5767190 dk 4:=Z (N (H yG)) Yk
lemma Zc:a5 yy dk 7:=Z (O (E yG)) Yp
lemma Gk:a5 vf dh 7:=Z (O (H vU)) V5
lemma Zd:a5 ad3 dh 7:=Z (N (H vU)) Gk
lemma Gl:a5 tx di 5:=Z (O (F vU)) Cf
lemma Gm:a5 zm dm 3:=f6 (N (E yB)) a9 (H (H q9))
lemma Ze:a5 tm dm 5:=f6 (O (G yH)) (I (Z (O (E vU)) Gm) a9) (F (H q9))
lemma Zf:a5 tz dm 8:=f6 (N (G yH)) (I Gm (I (Z (N (F vU)) Gl) (I Jw (I Ck (I (Z (N (E vU)) Ze) a9))))) (E (H q9))
lemma Gn:a5 wv dh 5:=Z (N (G uB)) S5
set_option maxHeartbeats 0 in
lemma rE:b6 iq wt L0 fp gi 0x9238a48a48e2 10 [fd,fk,fb,fh] Pm dh=AC:=by decide +kernel
lemma Zg:a5 iq dh 10:=j8 (e9 fb (N qk) (B6 [] (b8 qs (Z (O (G vU)) (f6 (N (F yB)) (I eZ (I Jr (I Zc (I Yo (I Fx (I (Z (N (E yG)) Zc) (I (f6 (O (F yB)) (I (Z (N (E yF)) Kc) (I (Z (O (H yG)) Gj) (I (b5 3967 S6) (I Zb (I (Z (O (F yG)) O4) (I (Z (N (F yG)) Jz) (I Yy (I Fv a9)))))))) (F (G q9))) a9))))))) (E (G q9)))))) (e8 qq (e9 fk (N (H uD)) (d9 (d6 (F tT) (F (F uH))) (I (f6 (O (E yB)) (I (b8 q6w G0) (I (b8 q6w U8) a9)) (G (H q9))) (I (b8 tS Zd) (I (b8 tS Gi) (I (b8 tS (Z (O (G uB)) Zf)) (I (b8 tS Gk) (I (b8 tS (Z (N (H uB)) Gm)) (I (b8 tS (Z (O (H uB)) Gn)) a9))))))) (G (F q9))) (e8 (O qk) (e9 fh (N (G uD)) (d9 (d6 (F tT) (E (F uH))) (I fL a9) (H (F q9))) (e8 (O (H uD)) (e9 fd qt (d9 (d6 (F tT) (G (E uH))) (I (f6 (O (H yH)) (I (b8 wC fB) (I (b8 wC Cc) (I (b8 wC U7) a9))) (F (F q9))) a9) (E (F q9))) (e8 (O (G uD)) (d9 (d6 (F tT) (H (E uH))) (I Gk (I (b5 4087 (c7 (Z (N (F uB)) (b7 R9)))) (I Gi (I Jx (I Gn (I Zd (I (b5 4087 R9) (I (Z (O (E uB)) Ze) a9)))))))) rE)))))))))
lemma Aw:c4 ko 6:=m4 (N (H yH)) (I I0 a9) (G (E q9))
lemma Go:c4 mr 6:=c7 (Z (N (E uD)) (b7 Ao))
lemma Zh:c4 ot 5:=c7 (Z (O (G vK)) (b7 R8))
lemma Zi:a5 oe dg 7:=f6 (O (F yH)) (I h7 (I s1 (I (b5 4094 Zh) (I (b5 4094 Yt) a9)))) (H (E q9))
lemma Ax:a5 je di 7:=Z (N (G vK)) Zi
lemma Zj:c4 lj 5:=m4 (N (F yH)) a9 (G (G r3))
lemma Gp:c4 mt 5:=c7 (Z (O (H vK)) (b7 Zj))
lemma Zk:c4 yn 5:=c7 (Z (N (H vK)) (b7 Gp))
lemma Zl:c4 rd 6:=c7 (Z (O (F vK)) (b7 Aw))
lemma Gq:c4 jd 8:=c7 (j8 (e9 fk qu (d9 (d6 qv (F (E uH))) (I (b5 3839 Aw) (I (b5 3839 Go) (I (b5 3839 Ao) (I O6 (I Ax a9))))) (F (E q9))) (e8 (N (G vE)) (e9 fg zQ (d9 (d6 qv (E (E uH))) (I Fx a9) (E (E q9))) (e8 (N (E vK)) (d9 (d6 qv (G (G uJ))) (I (b7 R8) (I (b7 Zk) (I (b7 Aw) (I (b7 Gp) (I (b7 Zj) (I (b7 An) (I (b7 Fp) (I (b7 Go) (I (b7 Zl) (I (b7 Ao) (I (b7 Yg) (I (b7 (c7 (Z (N (F vK)) (b7 Yf)))) a9)))))))))))) (H (G r3))))))))
lemma Zm:c4 yk 8:=c7 (Z (O (H vE)) (b7 Gq))
set_option maxHeartbeats 0 in
lemma rF:b6 gn pt rq fo vr vq 12 [fd,fg,fk,fb,fh] Pt dh=AC:=by decide +kernel
lemma A3:a5 im dy 7:=Z (N (H vE)) Yi
lemma Zn:a5 mb ej 10:=f6 (O (E yH)) (I (b8 qw (Z (O (E vE)) Cm)) (I (b8 qw Kb) (I (Z (O (F vE)) A3) (I (Z (N (F vE)) A3) (I (b8 qx Zb) (I (b8 qx Yy) (I (b8 qx Fv) a9))))))) (F (G r3))
lemma Ay:a5 gn dh 12:=j8 (e9 fd qt (d9 (d6 ql (G (G uH))) (I (Z (O (H xM)) Jv) a9) (F (H q7))) (e8 zR (e9 fh (N (G uD)) (d9 (d6 ql (F (G uH))) (I (f6 (O (F xU)) (I (b8 tP Kb) (I (b8 vI fP) (I (b8 tP fH) (I fI (I (Z (N (F zK)) fL) (I (b8 tP V3) (I (b8 tP O0) (I (b8 tP (Z (N (H wT)) O0)) (I (b8 vI Jz) (I (b5 3063 (c7 (Z (O (H xV)) (b7 O2)))) (I (b8 tP (Z (N (E wT)) N9)) (I (b8 vI Cb) (I (b8 tP fN) a9))))))))))))) (E (F q7))) a9) (G (E q7))) (e8 (N (F uC)) (e9 fk (N (H uD)) (d9 (d6 ql (E (G uH))) (I Xz a9) (F (G q8))) (e8 (O (F uC)) (e9 fb (N qk) (d9 (d6 ql (G (H uH))) (I (Z (N (H zO)) Jv) a9) (E (G q8))) (e8 (N (H uC)) (e9 fg (N (G uC)) (d9 (d6 ql (F (G uJ))) (I Zn a9) (E (G r3))) (e8 (O (H uC)) (d9 (d6 ql (H (G uJ))) (I (b5 4087 I0) (I (Z (N (G xY)) R6) (I (b5 4087 Ao) (I fG (I Gg (I fH (I V3 (I fN (I (Z (O (F qj)) Gh) (I Gi (I (b5 4087 R5) (I (b5 4087 S6) (I Yw (I Kb (I (Z (N (H yF)) O0) (I O0 (I Yx (I (Z (N (F yF)) V5) (I (Z (O (E uD)) Zg) (I (b5 4087 Gq) (I (b5 4087 Zm) a9))))))))))))))))))))) rF)))))))))))
lemma Az:a5 iy ek 8:=Z (N (G vV)) S3
lemma Zo:a5 iy em 8:=Z (O (H vV)) Az
lemma M4:c4 jn 7:=c7 (Z (O (F vV)) (b7 Av))
lemma Gr:c4 62415 7:=c7 (Z (N (F vV)) (b7 M4))
lemma Gs:c4 li 7:=c7 (Z (O (E vV)) (b7 Gr))
lemma Ba:c4 oa 7:=c7 (Z (N (E vV)) (b7 Gs))
lemma Bb:a5 ox dg 4:=Z (O (G xN)) O4
lemma Zp:a5 rn dg 4:=Z (N (G xN)) Bb
lemma Bc:a5 zp dg 4:=Z (O (H xN)) Zp
lemma Zq:a5 99864 df 4:=Z (N (H xN)) Bc
lemma S7:a5 49932 df 4:=Z (O (F xN)) Zq
lemma Gt:a5 oi dt 7:=f6 (N (E yH)) (I (b8 q6m I9) (I (b8 q6m S2) (I (b8 q6p S7) (I (b8 q6p Cm) a9)))) (G (H r3))
lemma Bd:a5 ji dt 7:=Z (O (E xN)) Gt
lemma Zr:a5 oa ek 8:=Z (O (H vM)) Az
lemma Zs:c4 ac8 7:=c7 (Z (O (E vM)) (b7 S6))
lemma Gu:c4 ae5 7:=c7 (Z (N (E vM)) (b7 Gf))
lemma Gv:c4 nf 7:=c7 (Z (O (G yI)) (b7 Gu))
lemma Gw:a5 ti dp 6:=Z (O (H yI)) L6
lemma Gx:a5 kb dg 6:=Z (N (H yI)) Gw
lemma y9:c4 it 5:=c7 (Z (O (F yI)) (b7 M1))
lemma I2:c4 jk 5:=c7 (Z (N (F yI)) (b7 y9))
lemma S8:c4 lv 5:=c7 (Z (O (E yI)) (b7 I2))
lemma Gy:a5 mw dg 4:=Z (N (E yI)) s0
lemma Gz:a5 li ey 8:=f6 (O (G yJ)) (I (b8 zS Gy) (I (b8 zS Gx) (I (b5 3070 S8) (I (b8 zS fV) a9)))) (E (H r3))
lemma S9:a5 ic ds 8:=Z (N (G vN)) Gz
lemma Ha:a5 kt ep 8:=Z (N (H vN)) Gz
lemma Hb:a5 jn dz 8:=Z (O (F vN)) Ha
lemma Zt:a5 nh ei 8:=Z (N (F vN)) Hb
lemma T0:c4 aa4 7:=c7 (Z (N (G xD)) (b7 Gr))
lemma Zu:a5 ks es 7:=Z (O (H xD)) A3
lemma T1:c4 s5 5:=c7 (Z (O (E xD)) (b7 Al))
lemma Be:c4 ti 5:=c7 (Z (N (E xD)) (b7 S8))
lemma Hc:c4 iy 7:=c7 (Z (O (G wN)) (b7 T0))
lemma Zv:a5 51130368 dh 4:=Z (N (G wN)) Kd
lemma Zw:a5 50344128 df 4:=Z (O (H wN)) Zv
lemma Zx:c4 re 5:=c7 (Z (N (F wN)) (b7 Gc))
set_option maxHeartbeats 0 in
lemma rG:b6 gg kc ts fs we wd 10 [fd,fg,fb,fh] Qc df=AC:=by decide +kernel
lemma z3:a5 gg df 10:=j8 (e9 fd (N (H wD)) (d9 (d6 wE (E (G uJ))) (I (b8 zT Jt) (I (b5 4029 Ba) (I (b8 zT Cl) (I (Z (N (E xN)) Bd) (I Zo (I (Z (N (H vV)) Zo) (I (b5 4029 (c7 (Z (O (G vM)) (b7 O2)))) (I (b8 zT I8) a9)))))))) (H (H r3))) (e8 zR (e9 fh (O (H wD)) (d9 (d6 wE (G (H uJ))) (I (b5 3069 S4) (I (b8 qy V7) (I (b8 qy Ce) (I (b8 (N (F vM)) fT) (I Zr (I (Z (N (H vM)) Gt) (I Az a9))))))) (F (H r3))) (e8 (N (F uC)) (e9 fg (O (G wD)) (d9 (d6 wE (H (H uJ))) (I (b8 qz V7) (I (b5 3965 Zs) (I (b5 3965 Gv) (I (Z (N (G yI)) A3) (I (Z (O (H vN)) S9) (I Zt a9)))))) (G (F r3))) (e8 (N (G wD)) (e9 fb (O (E wN)) (d9 (d6 wE (F (H uJ))) (I (b8 (O (F xD)) I8) (I (b5 3581 T0) (I (b5 3581 Au) (I Zu (I (Z (O (G xD)) S9) (I (Z (N (E vN)) Ha) (I (b8 (N (F xD)) (Z (N (H xD)) I9)) a9))))))) (H (F r3))) (e8 (N (E wN)) (d9 (d6 wE (E (H uJ))) (I (b5 4093 T1) (I (b5 4093 M0) (I (b5 4093 Be) (I (b5 4093 Gd) (I V7 (I (b5 4093 Hc) (I (b5 4093 At) (I Zq (I Ce (I I8 (I fD (I Zw (I (Z (N (H wN)) Gh) (I Jt (I V0 (I Cl (I L6 (I (Z (O (F wN)) L5) (I (b5 4093 Zx) a9))))))))))))))))))) rG)))))))))
lemma Zy:a5 gg dm 10:=Z (N (F wD)) z3
lemma Zz:a5 gg dp 10:=Z (O (G yK)) z3
lemma Bf:a5 s4 dp 11:=f6 (N (G yJ)) (I Zz a9) (F (F r3))
lemma aA:a5 xe dn 4:=Z (N (H yK)) n6
lemma Hd:a5 jy dj 6:=Z (O (F yK)) Cl
lemma aB:a5 lu dj 6:=Z (O (E yK)) V0
lemma He:a5 la df 6:=Z (N (E yK)) V6
lemma aC:a5 ld dj 6:=Z (O (G yL)) He
lemma Hf:a5 rt dj 9:=f6 (O (H yJ)) (I fE (I (Z (N (F yK)) Hd) (I Hd (I aB (I aC (I Yq a9)))))) (E (F r3))
lemma aD:a5 pf dj 8:=Z (N (G yL)) Ci
lemma Hg:a5 gz dj 8:=Z (O (H yL)) aD
lemma Hh:a5 ir dj 6:=Z (N (H yL)) Hd
lemma aE:a5 ue dj 6:=f6 (N (H yJ)) (I (Z (N (F yL)) Gn) a9) (G (E r3))
lemma aG:a5 xg dj 5:=Z (O (E yL)) Yu
set_option maxHeartbeats 0 in
lemma rH:b6 gl pg rp fp jg 0x9a59229228a19a6 11 [] Qg eh=AC:=by decide +kernel
lemma aH:a5 iw ec 9:=Z (O (H wU)) Jv
lemma aI:a5 oh el 9:=Z (N (H wU)) aH
lemma aJ:a5 gz en 9:=Z (O (F wU)) aI
lemma aK:a5 gz el 9:=Z (N (F wU)) aJ
lemma aL:a5 ir eg 7:=Z (O (G wV)) A3
lemma aM:a5 je du 8:=Z (N (G wV)) R6
lemma Bg:a5 gz du 8:=Z (O (H wV)) aM
lemma aO:a5 ty eg 10:=f6 (O (F yJ)) (I (b8 (N (H wV)) Bg) (I (Z (O (E wU)) A3) (I (Z (N (E wU)) A3) (I aL a9)))) (E (E r3))
lemma aP:a5 js dj 6:=Z (O (E wV)) O1
lemma aQ:a5 rd du 7:=Z (O (H wF)) Fz
set_option maxHeartbeats 0 in
lemma rI:b6 gl pg rp fp ok af4 11 [fd,fg,fb,fh,fc] Qm dj=AC:=by decide +kernel
lemma T2:a5 gl dj 11:=j8 (e9 fc (N (G wG)) (d9 (d6 zM (G (F uJ))) (I (b8 (O (G wU)) n6) (I (b8 (O (G wU)) aA) (I (b8 tM Hf) (I (b8 tM Hg) (I (b8 tM Cj) (I (b8 tM Hh) (I (b8 tM (Z (O (F yL)) Zf)) (I (b8 tM aE) (I (b8 tM aG) (I (b8 tM (Z (N (E yL)) I8)) a9)))))))))) rH) (e8 tV (e9 fd (N (E wF)) (d9 (d6 zM (H (F uJ))) (I aK a9) (H (E r3))) (e8 (O (G wG)) (e9 fg qr (d9 (d6 zM (F (F uJ))) (I aJ a9) (F (E r3))) (e8 (O (E wF)) (e9 fb (O uY) (d9 (d6 zM (E (F uJ))) (I aO a9) (G (G r4))) (e8 (N (F wF)) (e9 fh (O (F vY)) (d9 (d6 zM (G (E uJ))) (I (Z (O (F wV)) aK) a9) (H (G r4))) (e8 (O (F wF)) (d9 (d6 zM (H (E uJ))) (I (Z (N (F wV)) I7) (I aE (I aP (I Hg (I (Z (N (E wV)) V6) (I (Z (O (G wF)) Ci) (I Cj (I Hf (I Hh (I fQ (I (Z (N (G wF)) fC) (I aG (I (Z (N (H wF)) aQ) a9))))))))))))) rI)))))))))))
lemma aR:a5 kb ea 7:=Z (O (E wG)) Bd
lemma Hi:a5 oz eb 7:=Z (N (E wG)) fI
lemma aS:a5 gw ea 10:=f6 (d6 qm (F (E uJ))) (I (Z (N (F wG)) S3) (I aR (I (Z (O (G uK)) Hi) (I (b8 zU O1) (I (b8 zU I7) (I (b8 zU R6) (I (b8 (O (H uK)) Fw) a9))))))) (F (G r4))
lemma Hj:a5 jh ef 7:=Z (O (G uL)) Bd
lemma T3:a5 jv dp 6:=Z (N (G uL)) L5
lemma aT:a5 ke dg 6:=Z (O (H uL)) T3
lemma Hk:a5 jh dg 6:=Z (N (H uL)) aT
lemma Hl:a5 ng dg 8:=j8 (e9 fg zV (d9 (N (F yJ)) (I Hj a9) (E (G r4))) (e8 (O (E uL)) (d9 (O (E yJ)) (I (Z (O (F uL)) Ar) (I O4 (I Zp (I Bb (I Hk (I Bc a9)))))) (G (H r4)))))
lemma T4:a5 ip df 8:=Z (N (E uL)) Hl
lemma Hm:a5 s8 ds 7:=f6 (N (E yJ)) (I (b8 (N (G uE)) Bb) (I (b8 (O (H uE)) S2) a9)) (H (H r4))
lemma aU:a5 ku ei 10:=f6 (N (G yM)) (I (b8 qz T4) (I (b8 qz L5) (I (Z (O (G uE)) A3) (I Zt (I (Z (N (H uE)) (f6 (O (G yM)) (I Hm a9) (F (H r4)))) a9))))) (E (H r4))
lemma aV:a5 ku er 10:=Z (O (F uE)) aU
lemma aW:a5 s8 dz 7:=Z (N (F uE)) Hm
lemma aX:a5 rj dl 4:=Z (O (E uE)) Kf
set_option maxHeartbeats 0 in
lemma rJ:b6 gv ob ro fj gc 0x229219648a4 10 [] Qu dz=AC:=by decide +kernel
lemma aY:c4 oi 5:=c7 (Z (N (H uM)) (b7 Fn))
lemma Hn:a5 ip di 8:=j8 (e9 4032 (N (G uZ)) (B6 [] (b8 q6p T4)) (e8 (O (H uZ)) (e9 fe zW (d9 (d6 qn (H (H uN))) (I aW a9) (H (E r4))) (e8 (O (G uZ)) (e9 63 (N (F uM)) (d9 (d6 qn (F (H uN))) (I Hm a9) (F (E r4))) (e8 (O (E uM)) (d9 (d6 qn (E (H uN))) (I Ft (I Aq a9)) (E (E r4)))))))))
lemma Ho:a5 uk dh 4:=Z (O (E uZ)) Ya
lemma aZ:a5 me dl 4:=Z (N (E uZ)) Ho
lemma bA:a5 rn dl 4:=Z (O (G wH)) aX
lemma Hp:a5 gw dg 9:=f6 (d6 qm (H (E uN))) (I (b5 4094 Zh) (I (b5 4094 Fr) (I Gx (I fM (I R6 (I (Z (O (G yN)) Yn) (I (Z (N (G yN)) V3) a9))))))) (H (H r6))
lemma Hq:c4 ri 5:=c7 (Z (N (H yN)) (b7 M0))
lemma bB:a5 ac7 du 6:=Z (O (F yN)) Ft
lemma Hr:a5 vc dg 9:=Z (O (E wO)) (j8 (e9 fl (O (F wO)) (d9 (d6 qm (G (E uN))) (I Hi a9) (G (H r6))) (e8 (N (F wO)) (e9 63 (O (H wO)) (B6 [fl] (b8 zU Hp)) (e8 (N (H wO)) (e9 fq (O (G wO)) (d9 (d6 qm (F (E uN))) (I (Z (O (H yN)) Hb) a9) (F (H r6))) (e8 (N (G wO)) (e9 fe (O (E yN)) (d9 (d6 qm (E (E uN))) (I Ha a9) (E (H r6))) (e8 (N (E yN)) (d9 (d6 qm (G (G uO))) (I (b5 4031 Hq) (I (b5 4031 Ys) (I U7 (I (b5 4031 S6) (I Cc (I (Z (N (F yN)) bB) a9)))))) (G (F r6))))))))))))
set_option maxHeartbeats 0 in
lemma rK:b6 io vj vk fi ab6 ab5 11 [fd,fg,fk,fb] Rl dg=AC:=by decide +kernel
lemma Bh:a5 io dg 11:=j8 (e9 fb zX (d9 (d6 (N vL) (E (E uJ))) (I aV a9) (G (F r4))) (e8 qq (e9 fk (O (H uF)) (d9 (d6 (N vL) (H (G uN))) (I (Z (O (G uM)) (f6 (d6 vH (G (G uN))) (I (b5 3823 F6) (I aW (I (b5 3823 Fs) (I (b8 wI aX) (I Hb (I (b5 3823 L9) (I (b8 wI Yz) a9))))))) rJ)) a9) (H (F r4))) (e8 (O qk) (e9 fd (O (G uF)) (d9 (d6 (N vL) (F (G uN))) (I (Z (N (G uM)) aI) a9) (F (F r4))) (e8 (N (G uF)) (e9 fg zV (d9 (d6 (N vL) (E (G uN))) (I (Z (O (H uM)) aS) a9) (E (F r4))) (e8 (N (E wO)) (d9 (d6 (N vL) (H (G uO))) (I (b5 4094 aY) (I Bb (I Hl (I Hk (I (Z (N (E wH)) (j8 (e9 fb (O (E wH)) (d9 (d6 vH (G (H uN))) (I (Z (O (F uM)) Az) a9) (G (E r4))) (e8 qq (e9 fk (N (F wH)) (d9 (d6 vH (G (F uN))) (I (b8 (N (H uZ)) Hn) a9) (G (G r6))) (e8 (O qk) (e9 fg (N (H wH)) (d9 (d6 vH (H (F uN))) (I (b8 (N (F uZ)) (Z (O (F uZ)) T4)) a9) (H (G r6))) (e8 (O (F wH)) (e9 fh (N (G wH)) (d9 (d6 vH (F (F uN))) (I fU a9) (F (G r6))) (e8 (O (H wH)) (d9 (d6 vH (E (F uN))) (I (b5 4079 M4) (I bA (I (b5 4079 Zx) (I (b5 4079 L9) (I Ka (I aZ (I Jy (I (b5 4079 T1) a9)))))))) (E (G r6))))))))))))) (I Bc (I s0 (I s1 (I Yb (I I7 (I G1 (I O4 (I O1 (I R6 (I Hr a9))))))))))))))) rK)))))))))
lemma T5:a5 po dl 11:=Z (O (F uF)) Bh
lemma bC:a5 gg du 10:=Z (N (E uF)) z3
lemma bE:a5 mn ds 5:=f6 (O (H yM)) a9 (H (F r6))
lemma Hs:a5 nr dv 5:=Z (N (F wW)) bE
lemma Ht:a5 rb dq 5:=Z (O (E wW)) Hs
lemma Hu:a5 ma dq 5:=Z (N (E wW)) Ht
lemma bF:a5 rr dq 5:=Z (O (G xO)) Hu
lemma rL:b6 kj 2400259 9048104 ii 32 34 8 [] Rn dq=AC:=by decide +kernel
lemma T6:a5 kj dq 8:=f6 (N (H yM)) (I bF a9) rL
lemma Hv:a5 nm ds 4:=f6 (O (F yM)) a9 (F (F r6))
lemma Hw:a5 ns dv 4:=Z (N (G xO)) Hv
lemma M5:c4 lh 5:=c7 (Z (O (H xO)) (b7 F7))
lemma Bi:a5 pl di 6:=f6 (N (F yM)) (I (b5 3839 M5) a9) (E (F r6))
lemma Hx:a5 wf dl 6:=Z (N (H xO)) Bi
lemma Hy:a5 ju dv 7:=f6 (O (E yM)) (I Hs a9) (G (E r6))
lemma rM:b6 uo 402695170 570624696 mg gj 0x218a48e1 9 [] Rr dv=AC:=by decide +kernel
lemma Hz:a5 uo dv 9:=f6 (N (E yM)) (I (b8 tQ Za) (I Hs (I Hw (I (b8 tQ Hx) (I Hy a9))))) rM
lemma bG:a5 ac2 dw 9:=Z (N (F xO)) Hz
lemma bH:a5 sy dq 9:=Z (O (E xO)) bG
lemma bI:a5 xw ds 4:=Z (O (G wX)) Hv
lemma bJ:a5 mz dw 7:=Z (N (G wX)) (f6 (O (G yO)) (I bE (I bI (I Hv a9))) (H (E r6)))
lemma I3:c4 ir 5:=c7 (Z (N (H wX)) (b7 Fs))
lemma M6:c4 jy 5:=c7 (Z (O (F wX)) (b7 I3))
lemma Ia:a5 wj dq 4:=Z (N (F wX)) bI
set_option maxHeartbeats 0 in
lemma rN:b6 nx 52619935745 8598523960 fs gc 0x219248e4923 9 [] Rt dq=AC:=by decide +kernel
lemma bK:a5 nx dq 9:=f6 (N (G yO)) (I (b5 2039 M6) (I (b8 (O (G xE)) aA) (I (b8 (N (G xE)) (Z (N (E xO)) Kf)) (I bF (I (Z (O (E wX)) Ia) (I (Z (N (E wX)) Ia) (I (Z (O (H wX)) bJ) a9))))))) rN
lemma bM:a5 jj dq 9:=Z (O (H xE)) bK
lemma bN:a5 14683704 dq 4:=Z (N (H xE)) Hw
lemma bO:a5 kz dq 7:=Z (O (F xE)) Hy
lemma bP:a5 na dq 7:=Z (N (F xE)) bO
set_option maxHeartbeats 0 in
lemma rO:b6 aa8 409207875 596118200 fp gc 0x218e28a5924 10 [] Rw dq=AC:=by decide +kernel
abbrev Oe:=m3 e5 gy Rx dq
abbrev qW:=F1 e5 gy iz fa gj
abbrev sV:List i2:=[⟨0,Nat.sub 0x23923925 (g7 Oe),Oe⟩]
lemma rP:sV.all (qW 14)=AC:=by decide +kernel
lemma bQ:a5 mx dl 8:=j8 (e9 fc (O (G vO)) (d9 (N (F yO)) (I Hy a9) (G (G r7))) (e8 tV (d9 (O (E yO)) (I (b5 4079 M4) a9) (H (G r7)))))
lemma Ib:a5 jq dh 6:=Z (N (G vO)) L6
lemma M7:a5 jc dl 6:=Z (O (H vO)) Ib
lemma bS:a5 jp dl 6:=Z (N (H vO)) M7
lemma M8:a5 iu dn 7:=Z (O (F vO)) Ax
lemma bT:a5 lr dk 9:=Z (O (E vO)) Hr
lemma Bj:a5 jb dp 6:=Z (N (G wJ)) Ib
lemma bU:a5 vn df 7:=Z (O (H wJ)) Gj
lemma Ic:a5 ju dp 7:=Z (N (H wJ)) bU
lemma bV:a5 ps dr 8:=Z (N (G wK)) Ch
lemma I4:c4 jq 5:=c7 (Z (O (H wK)) (b7 M1))
set_option maxHeartbeats 0 in
lemma rQ:b6 iv ye zr fs gq 0x8638e3 9 [] Sh ee=AC:=by decide +kernel
lemma Id:a5 iv ee 9:=f6 (N (E yO)) (I (b5 2046 y9) (I (b5 2046 M1) (I (b5 2046 I4) (I (b8 zY Gj) a9)))) rQ
lemma bW:a5 jw dw 9:=Z (O (F wK)) Id
lemma T7:c4 km 5:=c7 (Z (N (F wK)) (b7 M5))
lemma F8:c4 jb 5:=c7 (Z (O (E wK)) (b7 T7))
lemma bX:c4 yw 6:=c7 (Z (N (E wK)) (b7 Aw))
lemma Ie:c4 pv 5:=c7 (Z (O (G yP)) (b7 Fr))
lemma If:c4 lc 5:=c7 (Z (N (G yP)) (b7 Ie))
lemma bY:c4 aa3 4:=m4 (O (G yQ)) a9 (F (F r7))
lemma T8:c4 s2 4:=c7 (Z (O (H yP)) (b7 bY))
lemma T9:c4 s3 4:=c7 (Z (N (H yP)) (b7 T8))
lemma Bk:c4 af1 4:=c7 (Z (O (F yP)) (b7 T9))
lemma Ig:c4 wk 4:=c7 (Z (N (F yP)) (b7 Bk))
lemma U0:c4 ma 4:=c7 (Z (O (E yP)) (b7 Ig))
lemma Ih:c4 nm 3:=m4 (N (G yQ)) a9 (E (F r7))
lemma bZ:c4 sx 3:=c7 (Z (N (E yP)) (b7 Ih))
lemma U1:c4 sw 3:=c7 (Z (O (G yR)) (b7 bZ))
lemma M9:c4 ra 3:=c7 (Z (N (G yR)) (b7 U1))
lemma Ii:c4 wo 3:=c7 (Z (O (H yR)) (b7 M9))
lemma Ij:c4 wn 3:=c7 (Z (N (H yR)) (b7 Ii))
lemma Bl:c4 na 6:=m4 (O (H yQ)) (I If (I U0 (I Ij a9))) (G (E r7))
lemma N0:c4 my 6:=c7 (Z (O (F yR)) (b7 Bl))
lemma N1:c4 wx 6:=c7 (Z (N (F yR)) (b7 N0))
lemma Ik:c4 vn 6:=c7 (Z (O (E yR)) (b7 N1))
lemma Il:c4 aa6 6:=c7 (Z (N (E yR)) (b7 Ik))
lemma cA:c4 xu 6:=c7 (Z (O (G yS)) (b7 Il))
lemma Bm:c4 ru 6:=c7 (Z (N (G yS)) (b7 cA))
lemma N2:c4 mi 8:=m4 (O (F yQ)) (I y9 (I I2 (I R7 (I Bm (I Gs (I (m4 (N (H yQ)) (I I2 (I y9 (I (c7 (Z (O (H yS)) (b7 W2))) (I (c7 (Z (N (H yS)) (b7 O2))) (I fZ a9))))) (H (E r7))) a9)))))) (F (E r7))
lemma Bn:c4 gm 8:=c7 (Z (O (F yS)) (b7 N2))
lemma Im:a5 km dp 6:=Z (N (F yS)) Bj
lemma In:c4 tk 6:=c7 (Z (O (E yS)) (b7 bX))
lemma Io:c4 kz 6:=c7 (Z (N (E yS)) (b7 Bl))
lemma Bo:c4 uu 6:=c7 (Z (O (G vA)) (b7 Io))
lemma Ip:c4 wh 6:=c7 (Z (N (G vA)) (b7 Bo))
lemma Bp:c4 ik 8:=c7 (j8 (e9 4032 xF (d9 (d6 (O xG) (E (F uO))) (I (b5 4093 I1) (I (b5 4093 F8) (I V0 a9))) (E (E r7))) (e8 (O (H uZ)) (e9 fq xH (d9 (d6 (O xG) (G (E uO))) (I Im (I Bj a9)) (G (G r8))) (e8 (N (E vA)) (e9 ff zZ (d9 (d6 (O xG) (H (E uO))) (I aB (I aC a9)) (H (G r8))) (e8 (N (F vA)) (d9 (d6 (O xG) (F (E uO))) (I (b7 R7) (I (b7 (c7 (Z (O (H vA)) (b7 Jq)))) (I (b7 In) (I (b7 Ip) (I (b7 M9) (I (b7 I1) (I (b7 (c7 (Z (N (H vA)) (b7 Am)))) (I (b7 F8) (I (b7 Am) a9))))))))) (F (G r8))))))))))
lemma I5:c4 jw 8:=c7 (Z (N (G uG)) (b7 Bp))
lemma Bq:c4 vz 6:=c7 (Z (O (H uG)) (b7 N1))
lemma Br:c4 vx 6:=c7 (Z (N (H uG)) (b7 Bq))
lemma Bs:c4 ju 6:=c7 (Z (O (F uG)) (b7 Br))
lemma I6:c4 kh 6:=c7 (Z (N (F uG)) (b7 Ip))
set_option maxHeartbeats 0 in
lemma rR:b6 fw jx ky fi jl 0x8658e3861924923922 10 [4032,fq,fe,ff,fh] Su dn=AC:=by decide +kernel
lemma cB:a5 ib dg 9:=j8 (e9 fg zV (d9 (d6 (N xG) (H (G uQ))) (I (b8 (O (H wY)) (Z (N (G wY)) bV)) a9) (G (H r8))) (e8 (O (E uL)) (e9 fh (O (E wY)) (d9 (d6 (N xG) (F (G uQ))) (I Gz a9) (H (H r8))) (e8 (N (E wY)) (e9 fb zX (d9 (d6 (N xG) (E (G uQ))) (I (Z (N (H wY)) A3) a9) (F (H r8))) (e8 (N (F wY)) (e9 fd (O (G uF)) (d9 (d6 (N xG) (G (H uQ))) (I aR a9) (E (H r8))) (e8 (O (F wY)) (d9 (d6 (N xG) (H (H uQ))) (I Gy (I (b5 4094 Fo) (I G1 (I s1 (I Gx (I N9 (I Zi a9))))))) (G (F r8)))))))))))
lemma cC:a5 zd dl 4:=Z (O (H vF)) Fw
lemma cD:a5 gm di 9:=j8 (e9 fe zW (d9 (d6 (O wP) (G (F uQ))) (I (b5 3823 Fp) (I (b8 (N (H uZ)) Aq) (I (b8 wI bS) (I (b8 wI (Z (N (G vF)) M7)) a9)))) (E (F r8))) (e8 xI (e9 ff (N (G tX)) (d9 (d6 (O wP) (H (F uQ))) (I (b5 3807 F7) (I (b5 3807 O2) (I (b8 (O (F vF)) V4) (I (b8 (O (F vF)) V2) (I (b8 (N (F vF)) V6) (I (b8 (N (F vF)) (Z (N (H vF)) cC)) a9)))))) (G (E r8))) (e8 (O (H tX)) (e9 fq (N (E vF)) (d9 (d6 (O wP) (F (F uQ))) (I A3 a9) (H (E r8))) (e8 (O (G tX)) (e9 4032 (N (G uZ)) (d9 (d6 (O wP) (E (F uQ))) (I Bd a9) (F (E r8))) (e8 (O (E vF)) (d9 (d6 (O wP) (G (E uQ))) (I (b5 3839 Gb) (I (b5 3839 F7) (I V4 (I Co (I Ak (I Aq (I V2 a9))))))) (E (E r8)))))))))))
set_option maxHeartbeats 0 in
lemma rS:b6 fw jx ky fi jm 0x22924924921922 10 [4032,fq,fe,ff,fg,fk,fb,fh,fc] Tj a6=AC:=by decide +kernel
lemma Bt:c4 fw 10:=c7 (j8 (e9 fe qb (e9 fc (O (G vO)) (d9 (d6 tU (E (G uO))) (I (b8 tQ bQ) (I (b8 qc n6) (I (b8 tQ bS) (I (b8 qc M8) a9)))) (F (G r7))) (e8 tV (d9 (d6 tU (G (H uO))) (I (Z (N (E vO)) bT) a9) (E (G r7))))) (e8 xI (e9 fq xH (d9 (d6 tU (E (H uO))) (I (j8 (e9 fc (N (E wJ)) (d9 (d6 (G tD) (H (H uO))) (I (b8 qd (Z (O (G wJ)) Bc)) (I (b8 qd Bj) (I (b8 qd Ic) (I (b8 (N (F wJ)) M8) a9)))) (G (H r7))) (e8 tV (d9 (d6 (G tD) (F (H uO))) (I (Z (O (E wJ)) Bg) a9) (H (H r7)))))) (I (Z (O (G wK)) Hp) a9)) (F (H r7))) (e8 (O (E tZ)) (e9 ff zZ (d9 (d6 tU (G (F uO))) (I Ci (I Cj a9)) (E (H r7))) (e8 (N (F tZ)) (e9 fh (N (H tZ)) (d9 (d6 tU (H (F uO))) (I bV a9) (G (F r7))) (e8 (O (F tZ)) (e9 fc qe (e9 4032 (N (E uG)) (d9 (d6 tU (F (F uO))) (I bW a9) (H (F r7))) (e8 (O (G wY)) (d9 (d6 tU (G (G uQ))) (I M8 (I (b5 2047 F6) (I (b5 2047 bX) (I (b5 2047 F8) (I (b5 2047 F7) (I (b5 2047 R7) (I (b5 2047 Bn) (I (b5 2047 I5) (I (b5 2047 Bs) (I (b5 2047 I6) (I n6 (I (f6 (d6 (G tD) (E (E uO))) (I (b5 2047 Bs) (I (b5 2047 (c7 (Z (O (E uG)) (b7 Bm)))) (I M8 (I (b5 2047 F8) a9)))) (E (G r8))) a9)))))))))))) rR))) (e8 (O (H tZ)) (e9 4032 xF (d9 (d6 tU (F (H uQ))) (I (Z (O (G vF)) cB) a9) (H (F r8))) (e8 (O (G tZ)) (e9 fg zQ (d9 (d6 tU (E (H uQ))) (I bT a9) (F (F r8))) (e8 (N (E tX)) (e9 fk qu (d9 (d6 tU (H (E uQ))) (I cD a9) (G (G r9))) (e8 (O (E tX)) (e9 fb (O (F tX)) (d9 (d6 tU (F (E uQ))) (I aM a9) (H (G r9))) (e8 (N (F tX)) (d9 (d6 tU (E (E uQ))) (I (b7 Av) (I (b7 Gb) (I (b7 I5) (I (b7 R7) (I (b7 Zk) (I (b7 F8) (I (b7 F6) (I (b7 Gc) (I (b7 M4) a9))))))))) rS))))))))))))))))))))
lemma Iq:a5 kh df 7:=Z (O (G wZ)) Ic
lemma cE:a5 ac0 df 6:=Z (N (G wZ)) Hx
lemma Ir:a5 wi df 6:=Z (O (H wZ)) cE
lemma cG:a5 rj df 4:=Z (O (F wZ)) S7
set_option maxHeartbeats 0 in
lemma rT:b6 vo ob 637749948 nl gc 0x238218e38e2 10 [] Tm df=AC:=by decide +kernel
lemma cH:a5 vo df 10:=f6 (O (E yQ)) (I Iq (I L6 (I Ir (I cE (I T4 (I (f6 (d6 vH (G (G uR))) (I (b5 4093 T1) (I (b5 4093 F6) (I V7 (I L6 (I Cd (I He (I (b5 4093 L9) (I T4 a9)))))))) (F (G r9))) (I (f6 (N (F yQ)) (I (Z (N (H wZ)) Zw) (I cG a9)) (E (G r9))) a9))))))) rT
lemma cI:a5 wm di 6:=f6 (N (E yQ)) (I U8 a9) (G (H r9))
lemma cJ:a5 aa7 df 6:=Z (N (F wZ)) cI
lemma cK:a5 ja dw 8:=f6 (O (G yT)) (I (b5 2045 F8) (I (Z (N (E wZ)) Ia) (I (b5 2045 T7) (I (b8 tY (Z (O (G xP)) Ir)) a9)))) (H (H r9))
lemma Is:a5 tw di 6:=Z (N (H xP)) Bi
lemma cL:a5 ac4 df 6:=Z (O (F xP)) Is
lemma cM:a5 mh dw 8:=f6 (N (G yT)) (I (b5 2045 F7) (I (Z (N (F xP)) Hw) (I (b8 tY cJ) a9))) (F (H r9))
set_option maxHeartbeats 0 in
lemma rU:b6 gx rx td fi gc 0x238618a48a3 10 [] Tq dw=AC:=by decide +kernel
lemma cN:a5 gx dw 10:=f6 (d6 (N wP) (H (G uR))) (I (b8 tY cJ) (I (Z (O (E wZ)) bP) (I (b5 2045 I1) (I bJ (I (Z (O (H xP)) cK) (I cM (I (b8 tY cL) a9))))))) rU
lemma cO:a5 oh dm 8:=Z (N (G xA)) Cg
lemma cP:a5 yr dp 4:=Z (N (F xA)) I8
lemma U2:a5 ja dp 9:=f6 (O (H yT)) (I Gw (I Bj (I (Z (O (E xA)) Im) (I cP (I (Z (N (E xA)) Gw) (I Im a9)))))) (F (F r9))
lemma It:a5 ub dn 4:=Z (N (G yU)) Gy
lemma cQ:c4 ac1 3:=c7 (Z (O (H yU)) (b7 U1))
lemma Iu:c4 ae4 3:=c7 (Z (N (H yU)) (b7 U1))
lemma Iv:a5 uq dn 6:=f6 (N (H yT)) (I (b5 2047 U0) (I (b5 2047 (c7 (Z (O (F yU)) (b7 Iu)))) (I (b5 2047 cQ) a9))) (H (E r9))
lemma Iw:a5 wl dn 6:=Z (N (F yU)) Iv
lemma cR:c4 xt 6:=c7 (Z (O (E yU)) (b7 cA))
lemma cS:c4 aa1 3:=c7 (Z (N (E yU)) (b7 M9))
lemma cT:c4 tq 4:=m4 (O (F yT)) (I cS a9) (F (E r9))
lemma Ix:c4 ud 4:=c7 (Z (O (G yV)) (b7 cT))
lemma Iy:a5 jj dn 8:=f6 (N (F yT)) (I (b5 2047 Ix) (I (b5 2047 (c7 (Z (N (G yV)) (b7 U0)))) (I It (I (b5 2047 y9) (I (b5 2047 cR) (I (b5 2047 I3) (I Iw a9))))))) (E (E r9))
lemma Iz:a5 mj dg 8:=Z (O (H yV)) Iy
lemma cU:a5 lm dk 4:=Z (O (E yV)) Jr
lemma cV:a5 ka dj 6:=Z (N (E yV)) V6
lemma U3:c4 js 5:=c7 (Z (N (G vJ)) (b7 An))
lemma cW:a5 kq dl 6:=Z (O (H vJ)) M7
lemma rV:b6 gf nq np fj gc 0x249249228e2 9 [63,fl,fe,ff] Ue dk=AC:=by decide +kernel
lemma Bu:a5 gf dk 9:=j8 (e9 ff (O (F wL)) (d9 (d6 vB (E (H uR))) (I (b8 zP V1) (I (b5 3935 M2) (I (b8 zP cU) (I (b8 (O (G vJ)) cV) (I (b8 (O (G vJ)) aP) a9))))) (H (G t1))) (e8 (N (F wL)) (e9 fl (O (H wL)) (B6 [ff] (b8 qw Gg)) (e8 (N (H wL)) (e9 fe (O (G wL)) (d9 (d6 vB (G (F uR))) (I (b5 3951 An) (I (b5 3951 U3) (I (b8 (N (F uZ)) As) (I (b8 (N (H vJ)) cW) (I (b8 (N (H vJ)) cC) a9))))) (F (G t1))) (e8 (N (G wL)) (e9 63 (O (E vJ)) (d9 (d6 vB (H (F uR))) (I Hj a9) (E (G t1))) (e8 (N (E vJ)) (d9 (d6 vB (F (F uR))) (I V1 (I (b5 3967 U3) (I As (I (Z (O (F vJ)) bA) (I Yj (I (Z (N (F vJ)) n6) (I cU a9))))))) rV)))))))))
set_option maxHeartbeats 0 in
lemma rW:b6 xm 41875972419 8590088876 fi gi 0x8218629248e3 10 [] Uf df=AC:=by decide +kernel
lemma cX:a5 kj ee 8:=Z (N (G yW)) T6
lemma cY:a5 gz dn 7:=Z (N (H yW)) Ax
lemma cZ:c4 9318435 4:=c7 (Z (O (F yW)) (b7 Bk))
lemma Ja:c4 nr 4:=c7 (Z (N (F yW)) (b7 T9))
lemma Bv:c4 vy 4:=c7 (Z (O (E yW)) (b7 Ja))
lemma Jb:c4 rr 4:=c7 (Z (N (E yW)) (b7 Bv))
lemma Jc:c4 uj 5:=c7 (Z (O (G wQ)) (b7 Gp))
lemma dB:c4 oz 5:=c7 (Z (N (G wQ)) (b7 Jc))
lemma Bw:c4 kj 6:=m4 (N (G yX)) (I dB (I cZ (I Jb (I (c7 (Z (O (H wQ)) (b7 T9))) a9)))) (H (F t1))
lemma dC:c4 xz 4:=c7 (Z (N (H wQ)) (b7 Ja))
lemma dD:c4 mn 4:=c7 (Z (O (F wQ)) (b7 dC))
lemma Jd:c4 mm 5:=m4 (O (H yX)) (I dD a9) (F (F t1))
set_option maxHeartbeats 0 in
lemma rX:b6 fu jr kg fj gi 0x8e38a48648e4 9 [63,fq,fl,ff] Un dn=AC:=by decide +kernel
lemma Je:a5 fu dn 9:=j8 (e9 fq (O (F vZ)) (d9 (d6 uS (E (F uR))) (I (Z (O (G yW)) T6) a9) (H (H t1))) (e8 (N (F vZ)) (e9 63 qf (d9 (d6 uS (G (E uR))) (I cX a9) (F (H t1))) (e8 (N (H vZ)) (e9 fl (O (G vZ)) (d9 (d6 uS (H (E uR))) (I T6 a9) (E (H t1))) (e8 (N (G vZ)) (e9 ff (O (E wQ)) (d9 (d6 uS (F (E uR))) (I (b8 tM Hg) a9) (G (F t1))) (e8 (N (E wQ)) (d9 (d6 uS (E (E uR))) (I It (I (b5 2047 I2) (I (Z (O (H yW)) h7) (I cY (I (b5 2047 cZ) (I (b5 2047 Bw) (I (b5 2047 I4) (I (b5 2047 (c7 (Z (N (F wQ)) (b7 Jd)))) a9)))))))) rX)))))))))
lemma Jf:a5 rz dy 8:=f6 (N (H yX)) (I (b8 uI F9) (I (b8 uI G0) (I (b8 uI Ak) (I (b8 zL (Z (O (E vZ)) cP)) (I (b8 zL (Z (N (E vZ)) L5)) a9))))) (G (E t1))
lemma Jg:c4 ua 5:=c7 (Z (N (G xJ)) (b7 M6))
set_option maxHeartbeats 0 in
lemma rY:b6 fu jr kg fj gi 0x8a29249248e3 9 [fd,fg,fb,fc] Uu dh=AC:=by decide +kernel
lemma dE:c4 xx 6:=c7 (Z (O (H wA)) (b7 In))
lemma dF:c4 yl 8:=c7 (Z (O (E wA)) (b7 Zm))
set_option maxHeartbeats 0 in
lemma rZ:b6 ga lg ly ft pu 0x229659628e3965965 11 [63,4032,fq,fl,ff,fd,fg,fb,fh,fc] Vb a6=AC:=by decide +kernel
lemma q3p:a7 ga a6 11 [fd,fg,fh]:=e9 fb (O (F tX)) (d9 (d6 uA (H (H uR))) (I Bg (I (Z (O (G yU)) U2) a9)) (E (F r9))) (e8 (N (E wN)) (e9 fq xH (d9 (d6 uA (F (H uR))) (I U2 a9) (G (E r9))) (e8 (O (E wM)) (e9 4032 xF (B6 [fq,fd,fg,fb,fh] (Z (N (E wL)) (f6 (O (G yX)) (I (f6 (N (E yT)) (I Fu (I (b5 4093 N1) (I (b5 4093 T7) (I (b5 4093 M5) (I bU (I (Z (N (H yV)) Iz) (I (f6 (O (E yT)) (I (b5 4093 M5) (I Fu (I (Z (N (F yV)) (Z (O (F yV)) Iw)) a9))) (G (G t1))) (I (Z (O (E wL)) Bu) a9)))))))) rW) a9) (G (H t1))))) (e8 (N (F wM)) (e9 fc qe (d9 (d6 uA (G (G uT))) (I Je a9) (E (F t1))) (e8 (O (F wM)) (e9 fl qg (d9 (d6 uA (F (H uT))) (I (j8 (e9 fg (N (G uC)) (d9 (d6 uS (H (G uT))) (I (Z (O (G xJ)) Jf) a9) (H (E t1))) (e8 (O (E uL)) (e9 fd qt (d9 (d6 uS (F (G uT))) (I Hi a9) (F (E t1))) (e8 (O (G wA)) (e9 fb (N qk) (d9 (d6 uS (E (G uT))) (I (b8 qs Bg) a9) (E (E t1))) (e8 (N (E xJ)) (e9 fc (N (F xJ)) (d9 (d6 uS (G (H uT))) (I T6 a9) (G (G q2))) (e8 (O (E xJ)) (d9 (d6 uS (H (H uT))) (I (b5 4087 Jg) (I (b5 4087 M6) (I (Z (O (H xJ)) Ho) (I Ho (I (Z (N (H xJ)) V3) (I (Z (O (F xJ)) aZ) (I Ib (I (b5 4087 Bw) a9)))))))) rY)))))))))) a9) (H (G q2))) (e8 (N (H wM)) (e9 ff zZ (d9 (d6 uA (E (H uT))) (I aD a9) (F (G q2))) (e8 (N (G wM)) (e9 63 (N (E wA)) (d9 (d6 uA (G (F uT))) (I (Z (N (G wA)) Hr) a9) (E (G q2))) (e8 (O (G wM)) (d9 (d6 uA (G (E uT))) (I (b7 Jc) (I (b7 M6) (I (b7 S8) (I (b7 I4) (I (b7 Gu) (I (b7 T0) (I (b7 (c7 (j8 (e9 fd (N (F wA)) (d9 (d6 uS (H (F uT))) (I (b5 4031 M6) (I (b5 4031 dE) (I Cc (I Ck (I (Z (N (H wA)) N7) a9))))) (G (H q2))) (e8 zR (e9 fc qe (d9 (d6 uS (F (F uT))) (I Je a9) (H (H q2))) (e8 (O (F wA)) (d9 (d6 uS (E (F uT))) (I (b7 Jc) (I (b7 I4) (I (b7 dB) (I (b7 M6) (I (b7 I2) (I (b7 Jg) (I (b7 dE) (I (b7 Bw) a9)))))))) (F (H q2)))))))))) (I (b7 T7) (I (b7 Al) (I (b7 Ie) (I (b7 dF) a9))))))))))) rZ))))))))))))))
lemma Bx:c4 ga 11:=c7 (j8 (e9 fh (N (H tZ)) (d9 (d6 uA (F (G uR))) (I Ch (I (Z (O (G xA)) cB) a9)) (E (H r9))) (e8 (O (G yY)) (e9 fd (N (F wA)) (d9 (d6 uA (E (G uR))) (I (Z (O (H xA)) cO) (I cO a9)) (G (F r9))) (e8 (N (E wM)) (e9 fg zQ (d9 (d6 uA (G (H uR))) (I (Z (N (H xA)) Ch) (I (Z (O (F xA)) Hp) a9)) (H (F r9))) (e8 (N (G wD)) q3p)))))))
abbrev Of:=m3 e5 gy Vc dw
abbrev qX:=F1 e5 gy iz fa jm
abbrev sW:List i2:=[⟨0,Nat.sub 0x27a249638a38e3 (g7 Of),Of⟩]
set_option maxHeartbeats 0 in
lemma sA:sW.all (qX 14)=AC:=by decide +kernel
lemma By:c4 ur 6:=c7 (Z (N (G yY)) (b7 Bl))
lemma Bz:c4 rs 10:=c7 (Z (N (H yY)) (b7 Bt))
lemma dG:c4 yg 10:=c7 (Z (O (F yY)) (b7 Bz))
lemma dH:c4 xc 10:=c7 (Z (N (F yY)) (b7 dG))
set_option maxHeartbeats 0 in
lemma sB:b6 nv 55163528259 9177340600 ft jg 0x9228a18a18e7965 12 [] Ve dv=AC:=by decide +kernel
lemma dI:a5 nv dv 12:=f6 (N (F yX)) (I (b5 2031 Bo) (I (b5 2031 By) (I (b8 qc n6) (I (b5 2031 N2) (I (b5 2031 Bz) (I (b8 tQ (Z (O (H yY)) U2)) (I (b5 2031 dH) (I Hz (I (Z (O (E yY)) Hz) (I (b8 tQ (f6 (O (F yX)) (I M7 a9) (E (H q2)))) a9)))))))))) sB
lemma dJ:a5 lq dl 9:=Z (N (H yZ)) U2
lemma U4:a5 mz dn 6:=Z (O (F yZ)) Iv
lemma dK:c4 ac7 5:=c7 (Z (N (E yZ)) (b7 Fn))
lemma Jh:c4 wc 7:=m4 (N (E yX)) (I Jb (I dK (I Iu (I bY (I Ih (I (c7 (Z (O (G wR)) (b7 In))) a9)))))) (E (F q2))
lemma dL:c4 mh 7:=c7 (Z (N (G wR)) (b7 Jh))
set_option maxHeartbeats 0 in
lemma sC:b6 nt xf zq fx gj 0x219628a0 9 [] Vj dn=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sD:b6 fz kk ll fo gc 0x218629658a4 11 [fq,fe] Vk ee=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sE:b6 ml 52881785921 553650224 gb 32 33 7 [] Vp dj=AC:=by decide +kernel
lemma dM:a5 ml dj 7:=f6 (N (G zA)) (I Yv a9) sE
lemma dN:c4 ml 5:=c7 (Z (O (F wR)) (b7 Jd))
lemma dO:a5 tn dn 7:=f6 (O (H zA)) (I (b5 2047 dN) (I U4 a9)) (H (G q3))
lemma dP:c4 pm 4:=c7 (Z (N (E wR)) (b7 Ix))
set_option maxHeartbeats 0 in
lemma sF:b6 fz kk ll fo zg ze 11 [63,4032,fq,fe,ff] Vt dn=AC:=by decide +kernel
lemma Ji:a5 fz dn 11:=j8 (e9 fe (O (E zB)) (d9 (d6 tW (F (E uT))) (I (b8 tQ dJ) a9) (G (F q2))) (e8 xI (e9 fq (O (F vZ)) (d9 (d6 tW (E (E uT))) (I (b8 qd U2) a9) (H (F q2))) (e8 (O (E tZ)) (e9 63 qf (d9 (d6 tW (G (G uU))) (I (b8 (O (H wR)) U4) (I (b5 2046 N2) (I (b5 2046 y9) (I (b5 2046 I2) (I (b8 zY Iz) (I (Z (O (E yZ)) (f6 (O (E yX)) (I (b5 2031 By) (I (b8 qc U4) (I (b8 tQ (Z (N (F yZ)) T3)) a9))) (F (F q2)))) (I (b8 (O (H wR)) (f6 (O (G zA)) (I (b5 2047 I5) (I (b5 2047 Bm) (I (b5 2047 I6) (I (b5 2047 bZ) (I (b5 2047 dL) a9))))) sC)) a9))))))) sD) (e8 (N (F zB)) (e9 ff (O (E wQ)) (d9 (d6 tW (H (G uU))) (I (Z (N (H wR)) Fm) a9) (G (E q2))) (e8 (O (F zB)) (e9 4032 (N (E uG)) (d9 (d6 tW (F (G uU))) (I bW a9) (H (E q2))) (e8 (N (H zB)) (d9 (d6 tW (E (H uU))) (I (b5 2047 Ig) (I (b5 2047 N2) (I U4 (I (b5 2047 N0) (I (b5 2047 F7) (I (b5 2047 I5) (I (b5 2047 T7) (I (b5 2047 F8) (I (b5 2047 y9) (I (j8 (e9 4032 (N (E uG)) (d9 (d6 (N wP) (E (G uU))) (I cM a9) (F (E q2))) (e8 (O (H uZ)) (e9 63 qf (d9 (d6 (N wP) (G (H uU))) (I (b8 zY Iz) a9) (E (E q2))) (e8 (O (E wR)) (e9 ff (O (E wQ)) (d9 (d6 (N wP) (H (H uU))) (I (b8 tM dM) a9) (G (G q3))) (e8 (N (F wR)) (d9 (d6 (N wP) (F (H uU))) (I dO (I (b5 2047 dL) (I (b5 2047 N0) (I (b5 2047 y9) (I (b5 2047 I1) a9))))) (F (G q3)))))))))) (I (b5 2047 Bp) (I (b5 2047 I6) (I dO (I (b5 2047 M9) (I (b5 2047 (c7 (Z (O (G zB)) (b7 dP)))) (I (b5 2047 (c7 (Z (N (G zB)) (b7 dP)))) (I (b5 2047 (c7 (Z (O (H zB)) (b7 Ix)))) (I (b5 2047 cT) a9)))))))))))))))))) sF)))))))))))
lemma dQ:c4 15179385 7:=c7 (Z (N (E zB)) (b7 Jh))
lemma dR:c4 ab8 7:=c7 (Z (O (G zC)) (b7 dQ))
lemma dS:c4 vp 7:=m4 (N (H zA)) (I I6 (I R9 (I Bv (I T8 a9)))) (E (G q3))
lemma dT:c4 ab7 7:=c7 (Z (N (H zC)) (b7 dS))
lemma dU:c4 py 7:=c7 (Z (O (F zC)) (b7 dT))
lemma Jj:c4 ns 3:=c7 (Z (N (F zC)) (b7 Ih))
set_option maxHeartbeats 0 in
lemma sG:b6 wg va 562240056 fp jl 0x821861965861924924 9 [] Vx a6=AC:=by decide +kernel
lemma dV:c4 wg 9:=m4 (O (F zA)) (I Jb (I (c7 (Z (O (H zC)) (b7 T8))) (I U0 (I Bv (I dU (I Ba (I M9 (I Jj (I dT (I dR (I dQ (I (c7 (j8 (e9 fl qg (d9 (d6 qo (G (F uU))) (I V5 a9) (G (H q3))) (e8 (N (F wO)) (d9 (d6 qo (H (F uU))) (I (b7 Ba) a9) (H (H q3))))))) a9)))))))))))) sG
set_option maxHeartbeats 0 in
lemma sH:b6 aa5 409994498 646449852 fx gq 0x8638e1 10 [] Vy dg=AC:=by decide +kernel
abbrev Og:=m3 e5 gy Vz ee
abbrev qY:=F1 e5 gy iz fa jm
abbrev sX:List i2:=[⟨0,Nat.sub 0x229a69649248e2 (g7 Og),Og⟩]
lemma sI:sX.all (qY 14)=AC:=by decide +kernel
lemma U5:c4 jh 5:=c7 (Z (O (H zD)) (b7 I0))
lemma dW:c4 za 6:=c7 (Z (O (F zD)) (b7 Go))
lemma sJ:b6 fm ia il fi gj 0x248e38e4 10 [fd,fg,fk,fb,fc] Wg dj=AC:=by decide +kernel
lemma dX:a5 it dl 6:=Z (N (G zE)) M7
set_option maxHeartbeats 0 in
lemma sK:b6 iv ye zr fs gj 0x238a2962 9 [] Wj dv=AC:=by decide +kernel
lemma dY:a5 ic dz 8:=Z (O (H zE)) S9
lemma Jk:a5 gf du 9:=Z (O (F zE)) Fy
set_option maxHeartbeats 0 in
lemma sL:b6 fm ia il fi gq 0x8e3924 10 [fd,fg,fk,fb,fc] Wp dl=AC:=by decide +kernel
lemma U6:c4 iv 8:=c7 (Z (N (H xK)) (b7 Bp))
lemma dZ:c4 xo 8:=c7 (Z (O (F xK)) (b7 Bn))
set_option maxHeartbeats 0 in
lemma sM:b6 fm ia il fi jg 0x8618e1966924923 10 [63,fl,fe,ff] Wr dn=AC:=by decide +kernel
lemma sN:b6 gf nq np fj gp 0x8a49248e2 9 [fd,fg,fk,fb] Wv dg=AC:=by decide +kernel
lemma Jl:c4 oq 8:=m4 (O (N (G v9))) (I I0 (I Yd (I Fq (I M4 (I Zl (I R9 (I Yh (I (c7 (Z (O (F xL)) (b7 O2))) a9)))))))) (E (F q4))
set_option maxHeartbeats 0 in
lemma sO:b6 fm ia il fi gi 0x8a48659248a3 10 [63,fl,fe,ff,fg,fb,fc] Xc dm=AC:=by decide +kernel
lemma eA:c4 ac5 3:=c7 (Z (O (G zF)) (b7 U1))
lemma eB:c4 174762 3:=c7 (Z (N (G zF)) (b7 eA))
lemma eC:a5 mj df 8:=Z (O (H zF)) (j8 (e9 fb zX (d9 (G (H v9)) (I (b8 (O (G xL)) (Z (N (E xL)) bB)) a9) (H (E q4))) (e8 qq (d9 (F (H v9)) (I G1 (I (b5 4094 Bk) (I (b5 4094 N1) (I (b5 4094 I2) (I (b5 4094 (m4 (H (H v9)) (I dC (I eB a9)) (F (E q4)))) a9))))) (E (E q4))))))
lemma Jm:a5 jj di 8:=Z (N (H zF)) eC
lemma Ca:a5 su di 4:=Z (O (F zF)) U8
set_option maxHeartbeats 0 in
lemma sP:b6 fm ia il fi gp 0x8659648a4 10 [63,fl,fe,ff,fd,fg,fb,fc] Xg di=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sQ:b6 fm ia il fi jg 0x925924925864922 10 [63,fl,fe,ff,fd,fg,fk,fb,fc] Xh a6=AC:=by decide +kernel
lemma Jn:c4 fm 10:=c7 (j8 (e9 ff zZ (e9 fc (N (G wG)) (d9 (d6 q6n (E (F uU))) (I (Z (N (G zD)) Fm) a9) (F (H q3))) (e8 tV (e9 fd (N (E wF)) (d9 (d6 q6n (G (E uU))) (I (Z (N (H zD)) (f6 (O (E zA)) (I (b8 (O (E uK)) Yx) (I (b5 3575 U5) (I (b8 (O (E uK)) O0) (I (b8 qs aQ) a9)))) (E (H q3)))) a9) (G (F q3))) (e8 (O (G wG)) (e9 fk (O (H vY)) (d9 (d6 q6n (H (E uU))) (I S3 a9) (H (F q3))) (e8 (O (G zE)) (e9 fb (O uY) (d9 (d6 q6n (F (E uU))) (I aL a9) (F (F q3))) (e8 (N (E zD)) (e9 fg qr (d9 (d6 q6n (E (E uU))) (I (b8 zP Bu) a9) (E (F q3))) (e8 (O (E zD)) (d9 (d6 q6n (O (G vQ))) (I (b5 4063 M1) (I (b5 4063 dW) (I cV (I Hh (I (Z (N (F zD)) S5) a9))))) sJ))))))))))) (e8 (N (F wL)) (e9 fl qg (B6 [ff] (j8 (e9 fc (N (F xJ)) (d9 (d6 q6n (O (N (G vQ)))) (I bM a9) (G (E q3))) (e8 tV (d9 (d6 q6n (N (N (G vQ)))) (I Gg a9) (H (E q3))))))) (e8 (N (H wL)) (e9 fe qb (B6 [fl,ff] (j8 (e9 fc (O (G vO)) (d9 (d6 q6n (O (H vQ))) (I (f6 (N (E zA)) (I (b8 tQ M7) (I (b5 2031 Ij) (I (b8 tQ dX) (I (b5 2031 Io) (I (b5 2031 I3) a9))))) sK) a9) (F (E q3))) (e8 tV (e9 fk (N (F wH)) (d9 (d6 q6n (O (N (H vQ)))) (I dY a9) (E (E q3))) (e8 (O (H xK)) (e9 fd (O (G xK)) (d9 (d6 q6n (N (N (H vQ)))) (I (Z (N (H zE)) Jf) a9) (G (G q4))) (e8 (N (G xK)) (e9 fg (N (H wH)) (d9 (d6 q6n (O (F vQ))) (I (b8 (N (F uZ)) Bu) a9) (H (G q4))) (e8 (N (E zE)) (e9 fb (O (E wH)) (d9 (d6 q6n (O (N (F vQ)))) (I (b8 (N (F zE)) Jk) a9) (F (G q4))) (e8 (O (E zE)) (d9 (d6 q6n (N (N (F vQ)))) (I (b5 4079 U5) (I (b5 4079 U3) (I dX (I cW a9)))) sL))))))))))))) (e8 (N (G wL)) (e9 fc qe (e9 63 qf (d9 (d6 q6n (G (E vQ))) (I Id a9) (E (G q4))) (e8 (N (E vJ)) (d9 (d6 q6n (H (E vQ))) (I (b5 2047 Io) (I (b5 2047 y9) (I (b5 2047 I4) (I (b5 2047 I3) (I (b5 2047 Ij) (I It (I (b5 2047 dZ) (I Iw (I Iy (I (b5 2047 U6) a9)))))))))) sM))) (e8 (O (F zG)) (e9 63 (N (E wA)) (d9 (d6 q6n (N (N (G vR)))) (I (j8 (e9 fd (O (G uF)) (d9 (d6 vB (F (E vQ))) (I (Z (N (E xK)) (f6 (O (G v9)) (I (b8 (O (G vV)) Zv) (I (b8 wC fJ) (I (b8 wC (Z (N (F xK)) Ju)) (I (b8 wC (Z (O (E xK)) U8)) (I (b8 (O (G vV)) Yw) a9))))) (G (H q4)))) a9) (H (H q4))) (e8 zR (e9 fb zX (B6 [fd] (b8 (O (G xL)) Jk)) (e8 (N (H xL)) (e9 fg zV (d9 (d6 vB (O (N (G vR)))) (I Hj a9) (E (H q4))) (e8 (O (H xL)) (e9 fk (O (H uF)) (d9 (d6 vB (E (E vQ))) (I S9 a9) (F (H q4))) (e8 (N (G xL)) (d9 (d6 vB (O (G vR))) (I Hk (I (b5 4094 M2) (I I7 (I O4 (I s0 (I O1 a9)))))) sN)))))))))) a9) (G (F q4))) (e8 (N (H zG)) (e9 fb (O (F tX)) (d9 (d6 q6n (O (H vR))) (I Jk a9) (H (F q4))) (e8 (O (H zG)) (e9 fg zQ (d9 (d6 q6n (O (N (H vR)))) (I Bu a9) (F (F q4))) (e8 (N (G zG)) (e9 fd (N (F wA)) (d9 (d6 q6n (N (N (H vR)))) (I (b5 4031 dW) (I Ck (I (b5 4031 I3) (I (b5 4031 y9) (I U7 (I (b5 4031 (c7 (Z (N (F xL)) (b7 Jl)))) (I (f6 (N (N (G v9))) a9 (G (E q4))) (I (Z (O (E xL)) dM) a9)))))))) sO) (e8 (O (G zG)) (e9 fk qu (d9 (d6 q6n (O (F vR))) (I (b5 3839 U5) (I (b5 3839 M3) (I (b5 3839 M2) (I Ca (I O3 (I Jm a9)))))) sP) (e8 (N (E zF)) (d9 (d6 q6n (O (N (F vR)))) (I (b7 M3) (I (b7 U5) (I (b7 U3) (I (b7 U6) (I (b7 (c7 (Z (O (E zF)) (b7 T9)))) (I (b7 I3) (I (b7 (c7 (Z (N (F zF)) (b7 y9)))) (I (b7 Ye) (I (b7 dD) (I (b7 I4) a9)))))))))) sQ))))))))))))))))))))
lemma eD:c4 pw 6:=c7 (Z (N (F zG)) (b7 N0))
set_option maxHeartbeats 0 in
lemma sR:b6 ie rf uv fp gi 0x8a39649218a2 9 [4032,fq,fl,fe] Xm a6=AC:=by decide +kernel
lemma eE:a5 gg dg 10:=Z (O (G zH)) z3
lemma eF:c4 kb 5:=c7 (Z (O (H zH)) (b7 S8))
lemma eG:c4 ow 5:=c7 (Z (N (H zH)) (b7 aY))
lemma eH:c4 gg 9:=m4 (d6 wE (O (N (H vS)))) (I Hc (I Au (I Ba (I S4 (I eF (I Hq (I Ge (I M0 (I Be (I At (I T1 (I eG (I T0 (I Zs (I Gv (I (c7 (Z (O (F zH)) (b7 T0))) a9)))))))))))))))) (G (F q5))
lemma eI:c4 yi 6:=c7 (Z (N (E zH)) (b7 Bm))
abbrev qV:=m3 ij kc Xs a6
abbrev qZ:=F1 ij kc rc fx gr
abbrev Fj:=y4 fx gr sv 10 [63,4032,fq,fe] ij qV
abbrev Fi:=Fj.flatMap (fun s=>v5 ij fx gr 9 (AC,s))
abbrev Fe:=K8 ij kc rc fx gr 9
set_option maxHeartbeats 0 in
lemma mS:(Fi.take 56).all (Fe)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mT:(Fi.drop 56).all (Fe)=AC:=by decide +kernel
lemma nX:Fi.all (Fe)=AC:=O5 mS mT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sS:Fj.all (qZ 10)=AC:=W4 ij kc rc fx gr 7 Fj (by decide +kernel) nX
abbrev Oh:=m3 e5 gy Xt dn
abbrev rA:=F1 e5 gy iz fa fy
abbrev Fk:List i2:=[⟨0,Nat.sub nn (g7 Oh),Oh⟩]
abbrev q1:=Fk.flatMap (fun s=>v5 e5 fa fy 13 (AC,s))
abbrev v8:=K8 e5 gy iz fa fy 13
abbrev Eq:=K8 e5 gy iz fa fy 12
set_option maxHeartbeats 0 in
lemma mU:(q1.take 2).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mV:((q1.drop 2).take 2).all (v8)=AC:=by decide +kernel
abbrev Em:=((q1.drop 4).take 1).flatMap (v5 e5 fa fy 12)
set_option maxHeartbeats 0 in
lemma kG:(Em.take 14).all (Eq)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kH:(Em.drop 14).all (Eq)=AC:=by decide +kernel
lemma kU:Em.all (Eq)=AC:=O5 kG kH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:((q1.drop 4).take 1).all (v8)=AC:=Ct e5 gy iz fa fy 10 ((q1.drop 4).take 1) (by decide +kernel) kU
set_option maxHeartbeats 0 in
lemma mX:((q1.drop 5).take 2).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mY:((q1.drop 7).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mZ:((q1.drop 8).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nA:((q1.drop 9).take 2).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nB:((q1.drop 11).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nC:((q1.drop 12).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nE:((q1.drop 13).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mL:((q1.drop 14).take 1).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mM:((q1.drop 15).take 7).all (v8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mN:(q1.drop 22).all (v8)=AC:=by decide +kernel
lemma nY:q1.all (v8)=AC:=O5 mU (l4 mV (l4 mW (l4 mX (l4 mY (l4 mZ (l4 nA (l4 nB (l4 nC (l4 nE (l4 mL (l4 mM mN)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sT:Fk.all (rA 14)=AC:=W4 e5 gy iz fa fy 11 Fk (by decide +kernel) nY
set_option maxHeartbeats 0 in
lemma sU:b6 xp 40805376258 8598997676 fp jl 0x9a58e69a39a29a59a6 11 [] Xv dt=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nQ:b6 yh 24032355584 8691204736 fx pu 0x268e49219a39a69a6 11 [] Nb dy=AC:=by decide +kernel
lemma Af:c4 os 8:=c7 (Z (O (N (G uV))) (b7 Bn))
lemma Oa:c4 rg 8:=c7 (Z (N (N (G uV))) (b7 Af))
lemma Ob:a5 xr di 8:=Z (F (H uV)) Jm
set_option maxHeartbeats 0 in
lemma nR:b6 ig rv tb fi gc 0x249249658a3 10 [63,fl,fe,ff] Nh di=AC:=by decide +kernel
lemma Oc:a5 20805 dt 3:=Z (F (F uV)) N8
lemma Od:a5 tu dt 8:=f6 (G (E v9)) (I (b8 q6m Ak) (I Oc (I N8 (I (b8 q6p S7) a9)))) (O (G y8))
set_option maxHeartbeats 0 in
lemma nS:b6 fz kk ll fo gi 0x8a29269a69e5 11 [fc] Nk dt=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nT:b6 fz kk ll fo gi 0x9628e4925965 11 [fd,fk,fb,fh,fc] No df=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nU:b6 gk ny oo gh jm 0x269e29678e38e3 12 [63,4032,fq,fl,fe,ff] Nw di=AC:=by decide +kernel
abbrev Mz:=m3 e5 gy Nx di
abbrev nL:=F1 e5 gy iz fa ix
abbrev Ff:List i2:=[⟨0,Nat.sub ul (g7 Mz),Mz⟩]
abbrev D6:=Ff.flatMap (fun s=>v5 e5 fa ix 13 (AC,s))
abbrev D4:=K8 e5 gy iz fa ix 13
set_option maxHeartbeats 0 in
lemma lT:(D6.take 5).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lU:((D6.drop 5).take 5).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lV:((D6.drop 10).take 2).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lW:((D6.drop 12).take 3).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lX:((D6.drop 15).take 1).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lY:((D6.drop 16).take 1).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lZ:((D6.drop 17).take 8).all (D4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mA:(D6.drop 25).all (D4)=AC:=by decide +kernel
lemma nG:D6.all (D4)=AC:=O5 lT (l4 lU (l4 lV (l4 lW (l4 lX (l4 lY (l4 lZ mA))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:Ff.all (nL 14)=AC:=W4 e5 gy iz fa ix 11 Ff (by decide +kernel) nG
lemma pZ:a7 e5 di 14 di:=J1 (d6 vW (F (E vT))) (I (b5 3839 M2) (I (b5 3839 F6) (I (b5 3839 dK) (I (b5 3839 M3) (I (b5 3839 Ga) (I (b5 3839 Oa) (I (b5 3839 Jn) (I V8 (I Ap (I O3 (I G0 (I N7 (I F9 (I Ca (I cI (I (b5 3839 L9) (I (b5 3839 (c7 (Z (G (H uV)) (b7 Ik)))) (I (b5 3839 Af) (I (b5 3839 (c7 (Z (H (H uV)) (b7 Oa)))) (I Ob (I Cg (I Hn (I (j8 (e9 fe zW (d9 (d6 (O vG) (O (N (F vS)))) (I dY a9) (E (F q5))) (e8 xI (e9 ff (N (G tX)) (d9 (d6 (O vG) (N (N (F vS)))) (I S3 a9) (G (E q5))) (e8 (O (H tX)) (e9 fl (E (H uV)) (d9 (d6 (O vG) (G (E vS))) (I Ke a9) (H (E q5))) (e8 (G (F uV)) (e9 63 (N (F uM)) (d9 (d6 (O vG) (H (E vS))) (I S9 a9) (F (E q5))) (e8 (N (E vJ)) (d9 (d6 (O vG) (F (E vS))) (I (b5 3839 cR) (I (b5 3839 M3) (I O3 (I Ca (I (b5 3839 R5) (I (b5 3839 M2) (I (b5 3839 U5) a9))))))) nR)))))))))) (I (j8 (e9 fe zW (d9 (d6 qh (E (E vS))) (I (b8 wI dJ) a9) (E (E q5))) (e8 xI (e9 4032 (N (G uZ)) (d9 (d6 qh (N (N (H vT)))) (I (b8 q6p (j8 (e9 fc (N (N (G vC))) (B6 [] (b8 (H (F uV)) Ji)) (e8 tV (e9 fk (O (N (G vC))) (d9 (d6 tW (O (G vT))) (I (b8 q6p S5) (I Oc (I (b8 q6p Cd) (I (b8 q6p cG) (I (b8 q6p S7) (I (b8 q6p He) (I (Z (E (F uV)) Od) (I Od a9)))))))) nS) (e8 (O (H xK)) (e9 fb (O (E wN)) (d9 (d6 tW (O (N (G vT)))) (I Zu a9) (O (N (G y8)))) (e8 (O (G vC)) (e9 fh (O (H wD)) (d9 (d6 tW (N (N (G vT)))) (I Zr a9) (N (N (G y8)))) (e8 (E (E uV)) (e9 fd (N (H wD)) (d9 (d6 tW (O (H vT))) (I (b8 (H (E uV)) (Z (G (E uV)) cD)) a9) (O (H y8))) (e8 (F (E uV)) (d9 (d6 tW (O (N (H vT)))) (I (b5 4093 Be) (I S5 (I (b5 4093 M5) (I cL (I V0 (I Iq (I eC (I (b5 4093 Ga) a9)))))))) nT))))))))))))) a9) (O (N (H y8)))) (e8 (E (F vC)) (e9 ff (N (G tX)) (d9 (d6 qh (O (F vT))) (I (b8 (N (F vF)) (Z (G (H vC)) Hf)) a9) (N (N (H y8)))) (e8 (F (F vC)) (e9 fl (E (H uV)) (d9 (d6 qh (O (N (F vT)))) (I (b8 tS Zg) a9) (O (F y8))) (e8 (H (F vC)) (e9 63 (N (F uM)) (d9 (d6 qh (N (N (F vT)))) (I (f6 (H (E v9)) (I (Z (H (H vC)) cN) a9) (O (N (F y8)))) a9) (N (N (F y8)))) (e8 (G (F vC)) (e9 fq (N (E vF)) (d9 (d6 qh (G (E vT))) (I Jf a9) (O (E y8))) (e8 (E (H vC)) (d9 (d6 qh (H (E vT))) (I (b5 3839 I5) (I Jm (I Ob (I (b5 3839 Af) (I Ca (I Bi (I (f6 (F (E v9)) (I (b5 3839 eI) (I (b5 3839 (c7 (Z (F (H vC)) (b7 I6)))) (I (b5 3839 I5) (I Bi (I Is a9))))) (O (N (E y8)))) (I F9 (I Gl a9))))))))) nU)))))))))))))) a9)))))))))))))))))))))))) nV
abbrev Na:=m3 e5 gy Nz (B 4095)
abbrev nM:=F1 e5 gy iz fa fv
abbrev Fg:List i2:=[⟨0,Nat.sub nj (g7 Na),Na⟩]
abbrev p3:=Fg.flatMap (fun s=>v5 e5 fa fv 13 (AC,s))
abbrev t6:=K8 e5 gy iz fa fv 13
abbrev Ej:=K8 e5 gy iz fa fv 12
set_option maxHeartbeats 0 in
lemma mB:(p3.take 2).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mC:((p3.drop 2).take 6).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mD:((p3.drop 8).take 1).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mE:((p3.drop 9).take 2).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mF:((p3.drop 11).take 5).all (t6)=AC:=by decide +kernel
abbrev Ea:=((p3.drop 16).take 1).flatMap (v5 e5 fa fv 12)
set_option maxHeartbeats 0 in
lemma jS:(Ea.take 9).all (Ej)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jT:(Ea.drop 9).all (Ej)=AC:=by decide +kernel
lemma kF:Ea.all (Ej)=AC:=O5 jS jT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mG:((p3.drop 16).take 1).all (t6)=AC:=Ct e5 gy iz fa fv 10 ((p3.drop 16).take 1) (by decide +kernel) kF
set_option maxHeartbeats 0 in
lemma mH:((p3.drop 17).take 3).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mI:((p3.drop 20).take 5).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mJ:((p3.drop 25).take 1).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mK:((p3.drop 26).take 6).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lF:((p3.drop 32).take 1).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lG:((p3.drop 33).take 2).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lH:((p3.drop 35).take 13).all (t6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lI:(p3.drop 48).all (t6)=AC:=by decide +kernel
lemma nH:p3.all (t6)=AC:=O5 mB (l4 mC (l4 mD (l4 mE (l4 mF (l4 mG (l4 mH (l4 mI (l4 mJ (l4 mK (l4 lF (l4 lG (l4 lH lI))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:Fg.all (nM 14)=AC:=W4 e5 gy iz fa fv 11 Fg (by decide +kernel) nH
abbrev kX:List ℕ:=[4023,4029,4015,4027,3999,4030,4031,3575,3581,3567,3579,3551,3582,3583,2039,2045,2031,2043,2015,2046,2047,3959,3965,3951,3963,3935,3966,3967,3831,3837,3823,3835,3807,3838,3839,3063,3069,3055,3067,3039,3070,3071,4087,4093,4079,4091,4063,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lB:f5 e5 i8 iz fa 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:(y4 fa 0 0 14 [] e5 (m3 e5 i8 [] a6)).all (fun s=>kX.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jW:c4 e5 14:=jR lB i5 jP (I (i6 i5 i7 (N (E uC)) (b8 (O (G vV)) Ay)) (I (i6 i5 i7 (O (F wD)) (b8 zT z3)) (I (i6 i5 i7 (O (E wD)) (b8 (N (E wD)) Zy)) (I (i6 i5 i7 (N (G yK)) (b8 (O (H yK)) Bf)) (I (i6 i5 i7 (N (H wG)) (b8 (O (F wG)) T2)) (I (i6 i5 i7 (N (H uK)) aS) (I (i6 i5 i7 (O (F uK)) Zy) (I (i6 i5 i7 (N (F uK)) (b8 (O (E uK)) Ay)) (I (i6 i5 i7 (N (E uK)) (b8 (O (F xD)) z3)) (I (i6 i5 i7 (N (F uF)) (b8 (O (E uF)) T5)) (I (i6 i5 i7 (O (G wW)) (b8 (N (G wW)) bC)) (I (i6 i5 i7 (O (H wW)) aO) (I (i6 i5 i7 (N (H wW)) aV) (I (i6 i5 i7 (O (F wW)) bC) (I (J1 (d6 vW (F (G uO))) (I T6 (I bH (I (f6 (O (H yO)) (I bM a9) (F (E r6))) (I bK (I (Z (N (E xE)) (f6 (O (F yO)) (I Hu (I Ht (I bN (I bO (I bP (I (b8 (N (G xE)) (Z (O (E xE)) Hx)) (I (f6 (N (H yO)) (I Ht (I bN (I Hu a9))) (E (E r6))) a9))))))) rO)) a9))))) rP) (I (J1 (d6 vW (H (E uT))) (I (b5 2045 Bt) (I (b8 tY cH) (I cN (I (b5 2045 Bx) (I (b8 tY (Z (O (E xP)) cH)) (I cK (I bG (I (b5 2045 F8) (I (b8 tY (Z (N (E xP)) Is)) a9))))))))) sA) (I (i6 i5 i7 (N (E yY)) dI) (I (i6 i5 i7 (N (G yZ)) (Z (O (G yZ)) dI)) (I (i6 i5 i7 (O (H yZ)) (b8 tM T2)) (I (J1 (d6 vW (F (F uU))) (I (b8 (O (H wR)) Ji) (I (b8 zY (f6 (N (F zA)) (I (Z (N (E zC)) Hn) (I aT (I Ar (I Hl a9)))) sH)) (I Id (I (b5 2046 dV) (I (Z (O (E zC)) bH) (I cX (I (b5 2046 (c7 (Z (N (G zC)) (b7 dR)))) (I (b5 2046 dU) (I (b5 2046 Bx) a9))))))))) sI) (I (J1 (d6 vW (O (F vS))) (I (b5 2047 Jn) (I (b5 2047 dZ) (I (b5 2047 N1) (I (b5 2047 By) (I (b5 2047 Bw) (I (b5 2047 F6) (I (b5 2047 Bt) (I (b5 2047 I4) (I (b5 2047 (c7 (Z (O (E zG)) (b7 eD)))) (I (b5 2047 Bz) (I (b5 2047 I1) (I (b5 2047 N0) (I (b5 2047 Br) (I (b5 2047 (c7 (Z (N (E zG)) (b7 Il)))) (I (b5 2047 (c7 (Z (O (G zI)) (b7 L9)))) (I (b5 2047 R5) (I (b5 2047 Bs) (I (b5 2047 Bl) (I (b5 2047 I6) (I (b5 2047 U6) (I (Z (N (G zI)) M8) (I (Z (O (G zD)) M8) (I cY (I (b5 2047 Il) (I (b5 2047 Ik) (I (b5 2047 Bq) (I Iv (I (Z (N (H zI)) Iy) (I (b5 2047 dV) (I (b5 2047 (c7 (j8 (e9 fl qg (d9 (d6 (O vX) (N (N (F vR)))) (I (b5 4087 dS) (I (b5 4087 Bq) (I (b5 4087 T8) (I (Z (O (F zI)) Ir) (I (b5 4087 Br) (I (b5 4087 Jl) a9)))))) (G (G q5))) (e8 (N (F wO)) (e9 4032 xF (d9 (d6 (O vX) (G (E vR))) (I L5 (I Iq a9)) (H (G q5))) (e8 (N (E zI)) (e9 fq xH (d9 (d6 (O vX) (H (E vR))) (I T3 (I Ic a9)) (F (G q5))) (e8 (O (E zI)) (e9 fe qb (d9 (d6 (O vX) (F (E vR))) (I bQ a9) (E (G q5))) (e8 (N (F zI)) (d9 (d6 (O vX) (E (E vR))) (I (b7 I6) (I (b7 Br) (I (b7 M4) (I (b7 T8) (I (b7 Bv) (I (b7 U1) (I (b7 I0) (I (b7 Bq) a9)))))))) sR)))))))))))) (I Je (I (b5 2047 (c7 (j8 (e9 63 (N (E wA)) (d9 (d6 (N vX) (O (G vS))) (I eE a9) (G (H q5))) (e8 (O (F zJ)) (e9 fe qb (d9 (d6 (N vX) (O (N (G vS)))) (I (Z (N (G zH)) z3) a9) (H (H q5))) (e8 (N (H zJ)) (e9 fq xH (d9 (d6 (N vX) (N (N (G vS)))) (I Zz a9) (F (H q5))) (e8 (O (H zJ)) (e9 4032 xF (d9 (d6 (N vX) (O (H vS))) (I z3 a9) (E (H q5))) (e8 (N (G zJ)) (d9 (d6 (N vX) (N (N (H vS)))) (I (b7 At) (I (b7 N0) (I (b7 eF) (I (b7 Jj) (I (b7 M9) (I (b7 eH) (I (b7 M0) (I (b7 T1) (I (b7 Be) (I (b7 eG) (I (b7 Ge) (I (b7 Hq) (I (b7 (c7 (Z (N (F zH)) (b7 Jj)))) (I (b7 eB) (I (b7 Ig) (I (b7 eA) (I (b7 Ii) (I (b7 (c7 (Z (O (E zH)) (b7 Ii)))) (I (b7 T9) (I (b7 Ja) (I (b7 Bk) (I (b7 cS) (I (b7 N1) (I (b7 By) (I (b7 (c7 (Z (O (G zJ)) (b7 eI)))) (I (b7 Bs) (I (b7 Bo) (I (b7 eD) (I (b7 Ip) a9))))))))))))))))))))))))))))) sS)))))))))))) (I Ji (I (b5 2047 Iu) (I (b5 2047 U0) (I (b5 2047 cQ) (I (b5 2047 (c7 (Z (O (H zI)) (b7 R8)))) (I (b5 2047 N2) (I (b5 2047 Jh) (I (b5 2047 Bo) (I U4 (I (b5 2047 M1) (I (b5 2047 y9) a9))))))))))))))))))))))))))))))))))))))))))) sT) (I (i6 i5 i7 (N (F zJ)) Zn) (I (i6 i5 i7 (O (E zJ)) aU) (I (i6 i5 i7 (N (E zJ)) (b8 (N (H vJ)) T5)) (I (i6 i5 i7 (O (G vD)) (b8 (O (N (G vD))) Bf)) (I (i6 i5 i7 (N (N (G vD))) (b8 (O (G vJ)) T2)) (I (i6 i5 i7 (G (H vD)) (b8 (H (H vD)) Bh)) (I (i6 i5 i7 (E (H vD)) (Z (F (H vD)) z3)) (I (i6 i5 i7 (G (F vD)) Xz) (I (i6 i5 i7 (F (F vD)) (f6 (O (N (F v9))) (I (f6 (O (F v9)) (I (b8 q6p S7) (I (b8 q6m V8) (I (b8 q6m Gl) (I (b8 q6p Gh) (I (b8 q6m Cg) (I (b8 q6p Cm) (I Gt (I (b8 q6m Ap) (I (b8 q6m (Z (H (F vD)) O3)) (I (f6 (E (H v9)) (I (b8 q6m Ap) (I (b8 q6m S2) (I N8 a9))) (H (F q5))) (I (b8 q6m Cf) (I (b8 q6m S2) a9)))))))))))) sU) a9) (F (F q5)))) (I (i6 i5 i7 (E (F vD)) (b8 wI T5)) (I (i6 i5 i7 (F (E vD)) (f6 (N (N (F v9))) (I (b8 uI O6) (I (b8 uI Co) (I (b8 uI N7) (I (b8 uI V4) (I A3 (I (b8 uI F9) (I (b8 zL (Z (H (E vD)) Fy)) (I (b8 zL (Z (G (E vD)) T3)) (I (b8 zL T3) (I (b8 uI Ax) (I (b8 uI G0) a9))))))))))) nQ)) (I (i6 i5 i7 (E (E vD)) aH) (I (i6 i5 i7 (O (G uV)) (b8 (N (G uE)) Bh)) (I pZ (I (i6 i5 i7 (G (E vC)) (b8 tP Ay)) (I (i6 i5 i7 (H (E vC)) (b8 qy z3)) (I (i6 i5 i7 (F (E vC)) (b8 (O qp) T5)) (I (i6 i5 i7 (E (E vC)) (b8 (G (G uW)) Bf)) (I (i6 i5 i7 (H (G uW)) (b8 xB T2)) (I (i6 i5 i7 (F (G uW)) (b8 zS eE)) (I (i6 i5 i7 (G (H uW)) (Z (E (G uW)) z3)) (I (i6 i5 i7 (H (H uW)) Ay) (I (i6 i5 i7 (F (H uW)) z3) (I (i6 i5 i7 (E (H uW)) T5) (I (i6 i5 i7 (G (F uW)) Bf) (I (i6 i5 i7 (H (F uW)) T2) (I (i6 i5 i7 (F (F uW)) Bh) (I (J1 (d6 vW (E (E vT))) (I (b5 4095 (c7 (Z (G (E uW)) (b7 U6)))) (I (b5 4095 Jl) (I (b5 4095 I5) (I (b5 4095 U6) (I (b5 4095 M3) (I (b5 4095 Gs) (I (b5 4095 S6) (I (b5 4095 Af) (I (b5 4095 Bt) (I (b5 4095 N2) (I (b5 4095 Bp) (I (b5 4095 Gf) (I (b5 4095 S4) (I (b5 4095 Gv) (I (b5 4095 Gr) (I (b5 4095 (c7 (Z (E (F uW)) (b7 Av)))) (I (b5 4095 Gu) (I (b5 4095 Au) (I (b5 4095 Hc) (I (b5 4095 Bz) (I (b5 4095 dH) (I (b5 4095 dG) (I (b5 4095 Gq) (I (b5 4095 eH) (I (b5 4095 Jn) (I (b5 4095 (c7 (Z (H (E uW)) (b7 Bx)))) (I (b5 4095 S8) (I (b5 4095 I0) (I (b5 4095 F7) (I (b5 4095 I1) (I (b5 4095 M5) (I (b5 4095 If) (I (b5 4095 (m4 (E (E v9)) (I Al (I (c7 (Z (F (E uW)) (b7 If))) a9)) (N (N (E y8))))) (I (b5 4095 Ie) (I (b5 4095 R5) (I (b5 4095 Fo) (I (b5 4095 Am) (I (b5 4095 I3) (I (b5 4095 dN) (I (b5 4095 U3) (I (b5 4095 (c7 (Z (E (E uW)) (b7 Jd)))) (I (b5 4095 Yc) (I (b5 4095 Jg) (I (b5 4095 Bx) (I (b5 4095 Bn) (I (b5 4095 dF) a9)))))))))))))))))))))))))))))))))))))))))))))) nW) a9)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Z1:List (Nat×Nat):=[(5,35),(17,29),(29,4),(4,34),(17,22),(16,28),(23,3),(22,15),(5,33),(5,21),(4,27),(11,9),(17,1),(16,13),(15,31),(4,19),(13,25),(10,7),(11,0),(10,12),(9,30),(0,18),(7,24),(5,2),(4,14),(3,32),(2,20),(1,26),(0,8)]
abbrev E2:Nat:=8847592269
lemma Lw:E2≠0/\E2≠e5:=by decide +kernel
lemma iX:A4 (Mt.map (fun p=>(E2:ℕ).testBit (6*p.1.val+p.2.val)))=E2:=by decide +kernel
lemma kJ:m2 Z1 e5=e5:=by decide +kernel
lemma jN:m2 Z1 E2=i8&&&e5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM:(N3 e5).image (m2 Z1)=N3 e5:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Et g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8847592269:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j7 e5 (N3 e5) (i1 D2 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp lC i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:i1 D2 i=0
      . exact Or.inl hx0
      . by_cases hx1:i1 D2 i=e5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (kC Mw (Nat.le_of_not_lt h))
 have hfin:i1 (R1 C.gates D2) C.output=E2:=by
  rw [← iX,i1,kL,List.map_map]
  congr 1;unfold D2;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=Y1 (nu2:=1) (kM E2 C.gates hF Lw.1 Lw.2 12 D2 (N3 e5) Mw mR hinv C.output hfin) hs (by rw [gH];exact hN)
 have moved:=Kx Z1 e5 E2 14 1 (N3 e5) hb
 rw [kJ,jN,jM] at moved
 exact jW moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem nN (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (8847592269:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125145__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ev:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,10]⟩,⟨.or,[3,11]⟩,⟨.or,[7,12]⟩,⟨.or,[2,8]⟩,⟨.or,[10,13]⟩,⟨.or,[14,15]⟩,⟨.or,[4,9]⟩,⟨.or,[0,12]⟩,⟨.not,[16]⟩,⟨.and,[13,17]⟩,⟨.and,[18,20]⟩,⟨.or,[6,15]⟩,⟨.and,[19,23]⟩,⟨.or,[22,24]⟩,⟨.or,[21,25]⟩],26⟩
theorem nJ:PEqualNP.MetaComplexity.FanInTwo Ev:=by
 intro g hg
 simp only [Ev,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125145__k15_aux
open PEqualNP.Outside.V_meta_125145__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125145__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8847592269 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8847592269 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ev, nJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => nN C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
