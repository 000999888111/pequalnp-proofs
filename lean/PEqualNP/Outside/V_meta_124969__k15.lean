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
namespace PEqualNP.Outside.V_meta_124969__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, false_and → BC, or_eq_false_iff → BK, toNat_true → BL, or_false → BV, and_true → BW, and_self → BX
open Nat renaming rec → AD, zero_lt_succ → AG, testBit_mod_two_pow → AO, testBit_div_two_pow → AP, succ_lt_succ → AX, testBit_shiftRight → BB, le_succ_of_le → BS, xor_assoc → BU, mul → BY, beq_refl → BZ, pow → CA, sub → CB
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
def l4:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l4 k (nu - 1) (insert z av))
def n7:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n7 u (un - 1) (insert z d) av)
def Lr (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t9 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,Lr bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j4:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t9 bop uop AB s z s'/\j4 nu zs s') \/
   (0 < nu/\t9 bop uop AC s z s'/\j4 (nu - 1) zs s')
variable {bop uop goal}
lemma F6 {k e d:ℕ} {o:ab α} (h:l4 bop uop goal k e o) (g:e<=d):l4 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma V1 {k n c nu2:ℕ} {f:ab α} (h:l4 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l4 bop uop goal n nu2 f:=by
 have i:l4 bop uop goal k nu2 f:=F6 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I7 {k nu:ℕ} {f e:ab α} (h:l4 bop uop goal k nu f) (c:f ⊆ e):l4 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bx z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bx z c)⟩)
lemma Bu {u un:ℕ} {d j i:ab α} (h:n7 bop uop u un d j) (f:i ⊆ j):n7 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Kn {u un m f:ℕ} {d r:ab α} (p:n7 bop uop u un d r) (s:l4 bop uop goal m f r):l4 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using F6 (I7 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Jz {u un:ℕ} {c d:ab α} (h:n7 bop uop u un c d):n7 bop uop (u+1) un c d:=inl h
lemma Kc {u un:ℕ} {d g:ab α} (h:n7 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n7 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bx z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Kd {u un:ℕ} {d m:ab α} (h:n7 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n7 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bx z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Jv {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:n7 bop uop u un h s) (p:t9 bop uop e s z m):n7 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ ci;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using Bu (Kc o l q j i) (bx z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using Bu (Kd o l i) (bx z d)
lemma Jw {d c:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal d g s) (i:d<=c):j4 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Kl {k nu:ℕ} {l:ab α} (h:l4 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j4 bop uop goal nu m s:=by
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
    . exact ⟨m,BS d,t,sub,Jw g (by omega)⟩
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
lemma Jq {nu:ℕ} {j:W α} {s:ab α} (h:j4 bop uop goal nu j s):l4 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact ct goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,I7 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,I7 m e⟩)
lemma q1 {nu:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bz ({a,b}:ab α) c;have o:=cl a {b};simp only[bw] at o;simp only[aN];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bz ({a}:ab α) c;simp only[bw,aN] at m ⊢;omega
lemma dY (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:j4 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma dZ (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:j4 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Cb (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:j4 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=q1 f;rw[bm e] at l;have o:=bz ({a,b}:ab α) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aN] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases ba.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=q1 f;rw[bm e] at l;have o:=bz ({a}:ab α) c;simp only[bw,aN] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def N5 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,Lr bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n1:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (N5 bop uop AB ls s z s'/\n1 nu z zs s') \/
   (0 < nu/\N5 bop uop AC ls s z s'/\n1 (nu - 1) z zs s')
variable {bop uop goal}
lemma o8 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:n1 bop uop goal nu p j s):j4 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma eE {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:n1 bop uop goal nu m i s) (l:s.card=i.length+1):n1 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=q1 (o8 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bz ({a,b}:ab ℕ) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aN] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=q1 (o8 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bz ({a}:ab ℕ) c;rw[j] at l;simp only[bw,aN] at t l;omega
lemma fI {o m:aa} {s0 s1 h5:ab ℕ} {c j:ℕ} (h1:t9 bop uop o s0 c s1) (h2:t9 bop uop m s1 j h5) (b2:¬ N5 bop uop m c s1 j h5):(∃ d2 ⊆ s0,t9 bop uop o d2 c h5)\/(j < c/\∃ sm,t9 bop uop m s0 j sm/\t9 bop uop o sm c h5):=by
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
def J6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J6 xs ys)
 | _,_=>False
lemma eD (c:W ℕ) {e d:W ℕ} (h:J6 e d):J6 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma fX:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ J6 m h:=by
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
def v5 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t9 bop uop AB s0 z sm/\v5 bop uop un zs sm s) \/
   (0 < un/\t9 bop uop AC s0 z sm/\v5 bop uop (un - 1) zs sm s)
lemma eQ {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:v5 bop uop d p f l) (s:v5 bop uop e q l j):v5 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma fJ {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:v5 bop uop un p f e) (g:t9 bop uop c e z d):v5 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply eQ h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma dQ {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:v5 bop uop d p f j) (r:j4 bop uop goal e q j):j4 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma eA {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:v5 bop uop un p r s):n7 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   n7 bop uop u d f o->v5 bop uop c p o l ->
   n7 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Jv q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Jv q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aN,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma dU:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),v5 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\v5 bop uop c L e d/\t9 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ch] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BL];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma eO {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j4 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j4 bop uop goal o ys l3)->¬ J6 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->v5 bop uop h m s0 s->j4 bop uop goal f l s->n1 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    t9 bop uop p s z2 c ->
    j4 bop uop goal i l c ->
    N5 bop uop p (m.getLastD 0) s z2 c /\
    n1 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:N5 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,h5,hz,hs,s1⟩;exact ⟨A,m0,h5,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      dU d.reverse h z1 s0 s (hp ▸ b0)
     rcases fI o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n7 bop uop d.reverse.length e1 d3 l3 :=
        Bu (eA p0 a0) e4
       have a2:j4 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BL];omega,q,by simpa using e⟩⟩
       have l1:l4 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Jq a2
       have h0:l4 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        F6 (Kn k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Kl h0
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
        Jw (dQ a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aN,length_nil] at a1 ⊢;omega
       have r0:J6 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact eD d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':v5 bop uop (h+p.toNat) (m++[z2]) s0 c:=fJ b0 r;have heq':(m++[z2])++l=g:=by simpa[ay] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma fL {k nu:ℕ} {g:ab ℕ} (h:l4 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n1 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Kl h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j4 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j4 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j4 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  fX t (fun xs=>∃ s ⊆ g,j4 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=eO y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma jE {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma jX {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma p9 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 jE L f c e d
lemma h7 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 jX L f s c e d
lemma a9 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma jG {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(ax.mp h).elim (fun e=>e ▸ d) (c _)
lemma T5 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bs g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma jV {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma w3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma n9 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def f3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma V6 (x l:ℕ):f3 x l=(x/64^l) % 64:=by
 unfold f3;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma q4 (x:ℕ):f3 x 0=x % 64:=by rw[V6];simp
lemma q3 (x l:ℕ):f3 x (l+1)=f3 (x/64) l:=by rw[V6,V6,Nat.div_div_eq_div_mul,ce,cf]
lemma A6 (x y l:ℕ):f3 (x&&&y) l=f3 x l&&&f3 y l:=by unfold f3;apply ao;intro r;simp only[al,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma z5 (x y l:ℕ):f3 (x|||y) l=f3 x l|||f3 y l:=by unfold f3;apply ao;intro r;simp only[al,an,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Bx:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f3 x l+f3 y l < 64)->x+y < 64^L/\∀ l < L,f3 (x+y) l=f3 x l+f3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using o);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using j);have h0:x % 64+y % 64 < 64:=by simpa[q4] using c 0 (AG L)
  have d:∀ l < L,f3 (x/64) l+f3 (y/64) l < 64:=fun l h=>by
   simpa[q3] using c (l+1) (AX h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ce,cf]
    omega
  . cases l with
    | zero=>rw[q4,q4,q4,f]
    | succ l=>rw[q3,q3,q3,g];exact e l (cs h)
lemma o7:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f3 y l<=f3 x l)->x - y < 64^L/\∀ l < L,f3 (x - y) l=f3 x l - f3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using m);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using q);have h0:y % 64<=x % 64:=by simpa[q4] using g 0 (AG L)
  have c:∀ l < L,f3 (y/64) l<=f3 (x/64) l:=fun l e=>by
   simpa[q3] using g (l+1) (AX e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,f3 b l<=f3 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cc (by simpa[ce,cf] using v);have hb':b/64 < 64^k:=cc (by simpa[ce,cf] using t);have hhd:b % 64<=a % 64:=by simpa[q4] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q3] using h (l+1) (AX e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q4,q4,q4,f]
  | succ l=>rw[q3,q3,q3,j];exact d l (cs e)
def j6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j6 L
def l6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l6 K rest
lemma B5:∀ (L x:ℕ),x < 64^L->(x&&&j6 L=j6 L<->∀ l < L,32<=f3 x l):=by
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
    | zero=>rw[q4];exact z
    | succ l=>rw[q3];exact m l (cs p)
  . intro h;exact ⟨by simpa[q4] using h 0 (AG L),
     fun l p=>by simpa[q3] using h (l+1) (AX p)⟩
lemma T8 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):l6 K c < 64^c.length/\∀ l < c.length,f3 (l6 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[l6],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (bR _ m));have i:32+K - p.2 < 64:=by omega
  unfold l6;refine ⟨?_,fun l h=>?_⟩
  . simp only[aN,ce,cf];omega
  . cases l with
    | zero=>rw[q4];simp only[AY];omega
    | succ l =>
     rw[q3];have f:((32+K - p.2)+64*l6 K d)/64=l6 K d:=by omega
     rw[f];simpa[AZ] using e l (cs h)
lemma x7 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Dm {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma V7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma gD {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eX {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma fK {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma gE {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma gH {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma w5 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def t8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*t8 n
lemma Jp (L l:ℕ) (e:l < L):f3 (t8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold t8;cases l with
  | zero=>rw[q4];omega
  | succ l =>
   rw[q3];have c:(1+64*t8 L)/64=t8 L:=by omega
   rw[c];exact d l (cs e)
lemma dT (L:ℕ):j6 L=32*t8 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold j6 t8;rw[c];omega
lemma fD (L:ℕ):shiftRight (j6 L) 5=t8 L:=by
 change (j6 L)>>>5=t8 L;rw[Nat.shiftRight_eq_div_pow,dT];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Le (x y l:ℕ):f3 (x^^^y) l=f3 x l^^^f3 y l:=by unfold f3;apply ao;intro r;simp only[al,ar,BB];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma eY:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,f3 x l=f3 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using e);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using d);have h0:x % 64=y % 64:=by simpa[q4] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q3] using c (l+1) (AX h))
  omega
lemma gI {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma gP {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma U2 (a b:ℕ):a<=a|||b:=by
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
lemma I3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact U2 (a&&&b) a
lemma Cc (a b:ℕ):a&&&b<=b:=by rw[bg];exact I3 b a
lemma Da {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact U2 a b
end BitPacked
section MaskOps
def g3 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def j7 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma jI (M a b:ℕ):g3 M a b=g3 M b a:=by simp[g3,bg,be,Finset.pair_comm]
lemma D8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N9 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,ar] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma N6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ke {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:j7 c o (a&&&c)) (p:j7 c o (b&&&c)) (q:z ∈ g3 M a b):j7 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ g3 c t s):=by
 simp only[g3,bb,ba,bc] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D8] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bg,D8];simpa[cd] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bf,cd];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cd];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
     . rw[G0] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,be,N6 (by rw[bf,cd])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,ck];exact inr (inr e)
         . rw[g,N6 (by rw[bf,cd])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
lemma Kf {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:j7 c h (a&&&c)) (i:z ∈ g7 M a):j7 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g7 c o):=by
 simp only[g7,bb,bc] at i;rcases i with ⟨rfl,_⟩;rw[N9 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,bb.mpr ⟨ct _,l,j⟩⟩
def h8 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma B9 (c w:ℕ):h8 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h8;simp
lemma Ct {d x y:ℕ} {c:ab ℕ} (h:j7 d c y):j7 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma T6 {c a b z:ℕ} {h:ab ℕ} (d:h8 c a=AC) (e:j7 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j7 c h (z&&&c):=by
 rcases (B9 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D8,g];exact inl (by simp)
 . rw[G0,g,Nat.zero_or];exact e
 . rw[D8,f,bg,bf,cd];exact e
 . rw[G0,f,be,N6 (by rw[bf,cd])];exact inr (inl rfl)
lemma Jj {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),j4 (g3 M) (g7 M) f nu zs s->(∀ w ∈ s,j7 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h8 d w=AC)).card<=zs.length/\l4 (g3 d) (g7 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h8 d f=AB:=by cases h:h8 d f;rfl;exact ((B9 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>h8 d w=AC)=∅:=by ext x;simp only[bb,bc,BN,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (ct _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,j7 d t (w&&&d))->∀ w ∈ insert z c,j7 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (ba.mp hw).elim (fun he=>he ▸ inr (inr (bL _ _))) (fun k1=>Ct (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,j7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>h8 d w=AC)).card <= (c.filter (fun w=>h8 d w=AC)).card+(if h8 d a=AC then 1 else 0)+(if h8 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bz (({a,b}:ab ℕ).filter (fun w=>h8 d w=AC)) (c.filter (fun w=>h8 d w=AC))
     have k2:(({a,b}:ab ℕ).filter (fun w=>h8 d w=AC)).card <= (if h8 d a=AC then 1 else 0)+(if h8 d b=AC then 1 else 0):=by
      rw[AU,Finset.filter_singleton];split_ifs;exact le_trans (cl _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h8 d w=AC)).card=(c.filter (fun w=>h8 d w=AC)).card+(if h8 d z=AC then 1 else 0):=by
     rw[AU];split_ifs with hf;exact bm (fun hm=>d2 (bb.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[g3] using (bb.mp hz).1
    have v:h8 d a=AC->h8 d b=AC->h8 d z=AC:=fun j l=>by
     rw[B9] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[G0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h8 d a=AC\/h8 d b=AC\/h8 d z=AC
    . have i:j7 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact T6 j a1 d3
       . exact T6 l o (d3.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be])))
       . exact ((B9 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aN];cases j:h8 d a<;>cases l:h8 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cv.mpr j,cv.mpr l,cv.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ke t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aN];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,j7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bc.mp (bb.mp hz).1
    have q:h8 d z=h8 d a:=by
     rw[e3,Bool.eq_iff_iff,B9,B9,N9 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BU] using congrArg (d^^^·) h0;left;simpa[<- BU] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h8 d w=AC)).card <= (c.filter (fun w=>h8 d w=AC)).card+(if h8 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bz (if h8 d a=AC then {a} else ∅) (c.filter (fun w=>h8 d w=AC));split_ifs at hu ⊢<;>simp only[bw,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h8 d w=AC)).card=(c.filter (fun w=>h8 d w=AC)).card+(if h8 d a=AC then 1 else 0):=by
     rw[AU,q];split_ifs with hf;exact bm (fun hm=>d2 (bb.mp hm).1);simp
    by_cases j:h8 d a=AC
    . have i:j7 d t (z&&&d):=((B9 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,F6 r (by omega)⟩
    . rcases Kf c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aN];omega,F6 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aN];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def z9:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*z9 l
lemma Cy (l:W aa) (i:ℕ):(z9 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[z9]
 | cons b l c =>
  cases i with
  | zero=>simp only[z9,Nat.testBit_zero,AY];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AZ,<- c i];congr 1;simp only[z9];cases b
   . simp
   . simp;omega
lemma X8 (w p:ℕ):beq (land w (CA 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CA 2 pq.1)) 0)) d
def u5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CA 2 pq.2)) 0)) d
lemma nO (c:W (ℕ×ℕ)) (w:ℕ):u6 c w=z9 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (u6 e w))) (BY 2 (u6 e w)) (beq (land w (CA 2 d.1)) 0)=_;rw[X8,f,br,z9];cases w.testBit d.1<;>simp
lemma nN (c:W (ℕ×ℕ)) (w:ℕ):u5 c w=z9 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (u5 e w))) (BY 2 (u5 e w)) (beq (land w (CA 2 d.2)) 0)=_;rw[X8,f,br,z9];cases w.testBit d.2<;>simp
lemma Kt {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cm,BT];by_cases h:r < l.length<;>simp[h]
lemma w7 (c:W (ℕ×ℕ)) (w r:ℕ):(u6 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[nO,Cy,Kt]
lemma w6 (c:W (ℕ×ℕ)) (w r:ℕ):(u5 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[nN,Cy,Kt]
lemma kF (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a&&&b)=u6 c a&&&u6 c b:=by apply ao;intro r;rw[al,w7,w7,w7];split_ifs<;>simp
lemma lT (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a|||b)=u6 c a|||u6 c b:=by apply ao;intro r;rw[an,w7,w7,w7];split_ifs<;>simp
lemma kD (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a&&&b)=u5 c a&&&u5 c b:=by apply ao;intro r;rw[al,w6,w6,w6];split_ifs<;>simp
lemma kO (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a|||b)=u5 c a|||u5 c b:=by apply ao;intro r;rw[an,w6,w6,w6];split_ifs<;>simp
lemma kG {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):u6 c (M^^^a)=(2^c.length - 1)^^^u6 c a:=by
 apply ao;intro r;rw[ar,ap,w7,w7];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
lemma kE {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):u5 c (M^^^a)=(2^c.length - 1)^^^u5 c a:=by
 apply ao;intro r;rw[ar,ap,w6,w6];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
def O3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dc (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def x5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dc (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dc (p,q)).map fun q=>(p,q))
lemma Cg (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ x5 M c d<->g ∈ O3 M c d:=by
 simp only[x5,O3,bh,BG,au,bt];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Dc (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Cr (M c:ℕ) (e:W ℕ):∀ f ∈ x5 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Cg] at d;simp only[O3,BG,au,bt,af,cb] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure i1 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive b6 where
 | nil:b6
 | cons:J->ℕ->ℕ->ℕ->ℕ->b6->b6
section FastEval
def T1 {α:Type} (b:ℕ) (a:ℕ->α):α:=a b
lemma Ek {α:Type} (n:ℕ) (f:ℕ->α):T1 n f=f n:=rfl
lemma h6 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma kN (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma Cs {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma gJ {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def m7 (a b c d:ℕ):aa:=AA (AA (AA (AA AC AB (ble d a)) AC (beq c a)) AC (beq b a)) AC (beq a 0)
def D2 (a b c:ℕ):aa:=AA (AA (AA AC AB (ble c a)) AC (beq b a)) AC (beq a 0)
lemma kH (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):m7 c a b s=AC:=by
 unfold m7;simp only[n9];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma jU (c a s:ℕ) (h:c=0\/c=a\/c < s):D2 c a s=AC:=by
 unfold D2;simp only[n9];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma W0 (c a b s:ℕ):m7 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold m7;simp only[n9];by_cases i:beq c 0=AC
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
def d5 (c:aa) (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun d _ a=>lor (f9 c d) a) b
lemma E1 (d:aa):d5 d []=0:=rfl
lemma v7 (d:aa) (w:J) (c:W J):d5 d (w::c)=(f9 d w)|||d5 d c:=rfl
lemma A7 (d:aa) (c e:W J):d5 d (c++e)=d5 d c|||d5 d e:=by
 induction c with
 | nil=>simp[E1]
 | cons x xs f=>simp[v7,f,bd]
lemma N3 (d:aa) (l:W J):d5 d l.reverse=d5 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[az,A7,c,v7,v7,E1,ck,be]
lemma m9 (d:aa) (c:W J) (r:ℕ):(d5 d c).testBit r=c.any (fun w=>(f9 d w).testBit r):=by
 induction c with
 | nil=>simp[E1]
 | cons w c e=>simp[v7,e]
def b8 (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun c _ a=>lor c.s0 a) b
def e9 (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun c _ a=>lor c.s1 a) b
def J8 (a:aa):W J->W ℕ | []=>[] | _::tl=>let d:=J8 a tl;match tl,d with | [],_=>[0] | w2::_,h5::_=>lor (f9 a w2) h5::d | _,[]=>[0]
lemma hJ (d:aa):∀ c:W J,J8 d c=match c with | []=>[] | _::e=>d5 d e::J8 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J8
   simp only[f];rfl
lemma m2 (c:W J):b8 c=d5 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (b8 c)=lor w.s0 (d5 AB c);rw[d]
lemma J3 (c:W J):e9 c=d5 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e9 c)=lor w.s1 (d5 AC c);rw[d]
def j1:W J->ℕ | []=>0 | w::tl=>lor w.tt (j1 tl)
lemma M6 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(j1 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[j1,i9,an,ad];rcases ax.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Kp {w:J} {ws:W J} (d:w ∈ ws):w.tt<=j1 ws :=
 Da (fun _ c=>M6 d c)
lemma fM {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (j1 ws) :=
 Da fun r h=>by
  simp only[i9,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (M6 e d)
lemma fN {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=j1 ws :=
 Da fun r h=>by
  simp only[i9,an,ad] at h
  rcases h with f | e
  . exact M6 d f
  . exact M6 c e
def g2:W J->ℕ | []=>0 | w::tl=>w.s1|||g2 tl
def e8:W J->ℕ | []=>0 | w::tl=>(w.s1&&&g2 tl)|||e8 tl
lemma J0 (c d:W J):g2 (c++d)=g2 c|||g2 d:=by
 induction c with
 | nil=>simp[g2]
 | cons w tl e=>simp[g2,e,bd]
lemma Cx (d c:W J):e8 (d++c)=(g2 d&&&g2 c)|||e8 d|||e8 c:=by
 induction d with
 | nil=>simp[g2,e8]
 | cons w e f=>simp only[ca,e8,g2,J0,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (g2 e).testBit r<;>cases (g2 c).testBit r<;>cases (e8 e).testBit r<;>cases (e8 c).testBit r<;>rfl
lemma N4 (l:W J):g2 l.reverse=g2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[az,J0,c];simp[g2,be]
lemma A4 (c:W J):g2 c=e9 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||g2 d=lor w.s1 (e9 d);rw[e];rfl
lemma Kz (l:W J):e8 l.reverse=e8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[az,Cx,N4,c];simp only[g2,e8,ck,Nat.and_zero];rw[bg,be]
lemma Cw (c:W J) (r:ℕ):(g2 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[g2]
 | cons w tl d=>simp[g2,d]
lemma I2 (i:W J) (r:ℕ):(e8 i).testBit r=AB->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AC->t.s1.testBit r=AC->e=t:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l t j p o;simp only[e8,an,al,BK,Bool.and_eq_false_iff] at h;rcases ax.mp l with rfl | d<;>rcases ax.mp j with rfl | c
  . rfl
  . exfalso
    have m:(g2 q).testBit r=AC:=by
     rw[Cw,bp];exact ⟨t,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(g2 q).testBit r=AC:=by
     rw[Cw,bp];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d t c p o
def y4 (d:W J) (a b:ℕ) (f:ℕ->ℕ->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->aa) (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma C2 (c:W J):∀ s d k,y4 c s d k=k (s|||g2 c) (d|||(s&&&g2 c)|||e8 c):=by
 induction c with
 | nil=>intro s d k;simp[y4,g2,e8]
 | cons w e f =>
  intro s d k;change y4 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[g2,i9,bd]
  . simp only[g2,e8,i9,j3];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g2 e).testBit r<;>cases (e8 e).testBit r<;>rfl
def l5 (a:ℕ) (b:J):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def A8 (a:ℕ) (b:J):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def n8 (d:ℕ):W J->ℕ | []=>0 | w::tl=>A8 d w|||n8 d tl
lemma Cj (c:ℕ) (d e:W J):n8 c (d++e)=n8 c d|||n8 c e:=by
 induction d with
 | nil=>simp[n8]
 | cons w tl f=>simp[n8,f,bd]
lemma Kk (c:ℕ) (l:W J):n8 c l.reverse=n8 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[az,Cj,d];simp[n8,be]
lemma fR (c:ℕ) (d:W J) (r:ℕ):(n8 c d).testBit r=d.any (fun w=>(A8 c w).testBit r):=by
 induction d with
 | nil=>simp[n8]
 | cons w tl e=>simp[n8,e]
def m6 (b:ℕ) (e:W J) (a:ℕ) (f:ℕ->aa):aa:=AF (motive:=fun _=>ℕ->aa) f (fun d _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma V2 (c:ℕ) (e:W J):∀ d k,m6 c e d k=(e.all (l5 c)&&k (d|||n8 c e)):=by
 induction e with
 | nil=>intro d k;simp[m6,n8]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (m6 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (m6 c f (lor d w.a0) k) (m6 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[n9,g,all_cons,l5,A8,n8,i9,bd];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def j8 (a:ℕ) (c:W J):aa:=y4 c 0 0 fun _ e=>let b:=xor a e;m6 b c 0 fun d=>beq d a
lemma F7 (c:ℕ) (d:W J):j8 c d=(d.all (l5 (c^^^e8 d))&&beq (n8 (c^^^e8 d) d) c):=by unfold j8;rw[C2,V2];simp
def y7 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) AC (beq (lor f d) b)) AC (beq (lor e c) b)) AC (beq (lor e d) b)
def e5 (c b a:W J):W J:=c.reverse++(b.reverse++a)
def H0 (d:ℕ) (b:W J):aa:=AF (motive:=fun _=>aa) AB (fun c _ a=>AA a AC (beq d c.tt)) b
lemma W5 (z:ℕ) (c:W J):H0 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (H0 z d) AC (beq z x.tt)=_;rw[n9,e,br,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w8 (a b:ℕ) (c:W J):aa:=AA (AA (AA AC AB (H0 b c)) AB (beq b a)) AB (beq b 0)
def G1 (b:ℕ) (a:W J):aa:=AA (AA AC AB (H0 b a)) AB (beq b 0)
def G5 (a c:ℕ) (b:W J):aa:=AA (AA AC AB (H0 c b)) AB (beq c a)
lemma Ku {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w8 c z d=AC:=by
 unfold w8;simp only[n9,W5]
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
lemma eB {c z:ℕ} {d:W J} (h:w8 c z d=AC):G1 z d=AC:=by unfold w8 at h;unfold G1;simp only[n9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
lemma eK {c z:ℕ} {d:W J} (h:w8 c z d=AC):G5 c z d=AC:=by unfold w8 at h;unfold G5;simp only[n9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
def Eu (c a:W J) (d:W J->aa):aa:=AF (motive:=fun _=>W J->aa) (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma lU (d:W J):∀ c k,Eu d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Eu d (x::c) k=_;rw[e];simp
def n4 (a:ℕ) (b:W J):aa:=AF (motive:=fun _=>aa) AB (fun c d _=>AF (motive:=fun _=>aa) (beq c.tt a) (fun _ _ _=>AB) d) b
lemma G3 (c:ℕ) (d:W J):n4 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[n4];rfl
  | cons _ _=>simp[n4]
def z7 (d:aa) (a b:ℕ) (f:W J):aa:=AF (motive:=fun _=>aa) AB (fun c h _=>AF (motive:=fun _=>aa) (AA (AA AB (beq c.tt b) d) AC (beq c.tt a)) (fun g e _=>AF (motive:=fun _=>aa) (AA (beq (lor c.tt g.tt) a) AC (beq (land c.tt g.tt) a)) (fun _ _ _=>AB) e) h) f
def x6 (k:aa) (g a b:ℕ) (n:W J):aa:=AF (motive:=fun _=>aa) AB (fun d o _=>AF (motive:=fun _=>aa) (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e l _=>AF (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h m _=>AF (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _=>AB) m) l) o) n
def X9 (b:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun _ _ a=>succ a) b
lemma B0 (c:W J):X9 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change X9 _+1=_+1;rw[d]
def p7 (a g d c e f b:ℕ) (j k:J) (n:J->aa):aa:=AD (motive:=fun _=>aa) AB (fun g _=>AD (motive:=fun _=>aa) AB (fun d _=>AD (motive:=fun _=>aa) AB (fun c _=>AD (motive:=fun _=>aa) AB (fun e _=>AD (motive:=fun _=>aa) AB (fun f _=>AD (motive:=fun _=>aa) AB (fun b _=>AD (motive:=fun _=>aa) AB (fun l _=>AD (motive:=fun _=>aa) AB (fun m _=>AD (motive:=fun _=>aa) AB (fun h _=>AD (motive:=fun _=>aa) AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def p8 (a g d c e f b:ℕ) (j k:J) (n:J->aa):aa:=AD (motive:=fun _=>aa) AB (fun g _=>AD (motive:=fun _=>aa) AB (fun d _=>AD (motive:=fun _=>aa) AB (fun c _=>AD (motive:=fun _=>aa) AB (fun e _=>AD (motive:=fun _=>aa) AB (fun f _=>AD (motive:=fun _=>aa) AB (fun b _=>AD (motive:=fun _=>aa) AB (fun l _=>AD (motive:=fun _=>aa) AB (fun m _=>AD (motive:=fun _=>aa) AB (fun h _=>AD (motive:=fun _=>aa) AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def a8:W J->b6 | []=>.nil | w::tl=>.cons w (e9 tl) (b8 tl) (e8 tl) (lor w.tt (j1 tl)) (a8 tl)
def Dl (b:b6):W J:=b6.rec (motive:=fun _=>W J) [] (fun c _ _ _ _ _ a=>c::a) b
lemma Ch (c:W J):Dl (a8 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::Dl (a8 d)=w::d;rw[e]
def W3 (h:W J) (b c a f:ℕ) (d:b6) (i:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->b6->aa) i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Ef (b:W J) (c:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=Eu b [] fun a=>W3 a 0 0 0 0 .nil c
def C3 (j:ℕ) (h:W J) (b c a f:ℕ) (e:b6) (i:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=AF (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->b6->aa) i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) AB (beq j d.tt)) h b c a f e
def P3 (a:ℕ) (c:b6):aa:=b6.rec (motive:=fun _=>aa) AB (fun e _ _ _ d _ b=>AA AB (AA b AC (beq a e.tt)) (beq (land a d) a)) c
def M9 (k:ℕ) (f e:W J) (c:b6) (m:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=b6.rec (motive:=fun _=>aa) (C3 k e 0 0 0 0 .nil fun h g a j b=>C3 k f h g a j b m) (fun l d i a j _ _=>C3 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>C3 k f h g a' j' b m) c
def u8 (b:ℕ) (e f:J) (d c:W J) (a:b6) (g:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=AA (AA (AA (AA (M9 b d c a g) AB (P3 b a)) AB (beq b f.tt)) AB (beq b e.tt)) AB (beq b 0)
def u9 (b c:ℕ) (f g:J) (e d:W J) (a:b6) (h:ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=AA (AA (AA (AA (M9 c e d a h) AB (P3 c a)) AB (beq c g.tt)) AB (beq c f.tt)) AB (beq c b)
lemma hV (d:W J):∀ c k,W3 d (e9 c) (b8 c) (e8 c) (j1 c) (a8 c) k=k (e9 (d.reverse++c)) (b8 (d.reverse++c)) (e8 (d.reverse++c)) (j1 (d.reverse++c)) (a8 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (e8 c) (land w.s1 (e9 c))=e8 (w::c):=by
   rw[<- A4];change e8 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||e8 c;exact be _ _
  change W3 e (e9 (w::c)) (b8 (w::c)) (lor (e8 c) (land w.s1 (e9 c))) (j1 (w::c)) (a8 (w::c)) k=_;rw[g,f];simp only[az,ay,List.singleton_append]
lemma G4 (c:W J) (k:ℕ->ℕ->ℕ->ℕ->b6->aa):Ef c k=k (e9 c) (b8 c) (e8 c) (j1 c) (a8 c):=by unfold Ef;rw[lU];simp only[AE];change W3 c.reverse (e9 []) (b8 []) (e8 []) (j1 []) (a8 []) k=_;rw[hV];simp only[List.reverse_reverse,AE]
lemma Kq (z:ℕ) (d:W J):∀ c k,C3 z d (e9 c) (b8 c) (e8 c) (j1 c) (a8 c) k=(!(d.map J.tt).contains z&&k (e9 (d.reverse++c)) (b8 (d.reverse++c)) (e8 (d.reverse++c)) (j1 (d.reverse++c)) (a8 (d.reverse++c))):=by
 induction d with
 | nil=>intro _ _;simp[C3]
 | cons w e f =>
  intro c k
  have g:lor (e8 c) (land w.s1 (e9 c))=e8 (w::c):=by
   rw[<- A4];change e8 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||e8 c;exact be _ _
  change AA (motive:=fun _=>aa)
   (C3 z e (e9 (w::c)) (b8 (w::c)) (lor (e8 c) (land w.s1 (e9 c))) (j1 (w::c)) (a8 (w::c)) k)
   AB (beq z w.tt)=_
  rw[g,f];simp only[az,ay,List.singleton_append,br,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp
lemma Di (z:ℕ) (c:W J):P3 z (a8 c)=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d j =>
  change AA (motive:=fun _=>aa) AB (AA (P3 z (a8 d)) AC (beq z x.tt)) (beq (land z (lor x.tt (j1 d))) z)=_;rw[j,br,AK];cases h:beq (land z (lor x.tt (j1 d))) z
  . dsimp only;cases f:(List.map J.tt (x::d)).contains z
    . simp only[br,AK] at f;exact f.symm
    . exfalso;obtain ⟨w,l,rfl⟩:=au.mp (bl.mp f)
      have m:land w.tt (lor x.tt (j1 d))=w.tt:=ao fun r=>by
       rw[j3,al];cases e:w.tt.testBit r
       . simp
       . have i:=M6 (c:=x::d) l e;simp only[j1,i9] at i ⊢;rw[ai];exact i
      rw[beq_eq.mpr m] at h;cases h
  . have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp
lemma Bv (z:ℕ) (e f c:W J) (k:ℕ->ℕ->ℕ->ℕ->b6->aa):M9 z e f (a8 c) k=(!((e.map J.tt).contains z||(f.map J.tt).contains z)&&k (e9 (e5 e f c)) (b8 (e5 e f c)) (e8 (e5 e f c)) (j1 (e5 e f c)) (a8 (e5 e f c))):=by
 have p:∀ m o d q l,
   m=e9 c->o=b8 c->d=e8 c->q=j1 c->l=a8 c ->
   (C3 z f m o d q l fun i j t r h=>C3 z e i j t r h k) =
   (!((e.map J.tt).contains z||(f.map J.tt).contains z) &&
    k (e9 (e5 e f c)) (b8 (e5 e f c)) (e8 (e5 e f c)) (j1 (e5 e f c)) (a8 (e5 e f c))):=by
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Kq];simp only[Kq,e5];cases (e.map J.tt).contains z<;>cases (f.map J.tt).contains z<;>simp
 unfold M9;cases c with
 | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl
 | cons w g =>
  dsimp only[a8]
  have s:lor (e8 g) (land w.s1 (e9 g))=e8 (w::g):=by
   rw[<- A4];change e8 g|||(w.s1&&&g2 g)=(w.s1&&&g2 g)|||e8 g;exact be _ _
  exact p (lor w.s1 (e9 g)) (lor w.s0 (b8 g)) (lor (e8 g) (land w.s1 (e9 g))) (lor w.tt (j1 g)) (a8 (w::g)) rfl rfl s rfl rfl
lemma Ju (z:ℕ) {g d e c:W J} {a b:J} (h:g=d.reverse++a::(e.reverse++b::c)):(g.map J.tt).contains z=(beq z a.tt||beq z b.tt||(d.map J.tt).contains z||(e.map J.tt).contains z||(c.map J.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>rfl
lemma M7 (z:ℕ) {f d e c:W J} {a b:J} (h:f=d.reverse++a::(e.reverse++b::c)) (k:ℕ->ℕ->ℕ->ℕ->b6->aa):u8 z a b d e (a8 c) k=(G1 z f&&k (e9 (e5 d e c)) (b8 (e5 d e c)) (e8 (e5 d e c)) (j1 (e5 d e c)) (a8 (e5 d e c))):=by unfold u8 G1;rw[Di,Bv,W5,Ju z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>simp
lemma M8 (f z:ℕ) {g d e c:W J} {a b:J} (h:g=d.reverse++a::(e.reverse++b::c)) (k:ℕ->ℕ->ℕ->ℕ->b6->aa):u9 f z a b d e (a8 c) k=(G5 f z g&&k (e9 (e5 d e c)) (b8 (e5 d e c)) (e8 (e5 d e c)) (j1 (e5 d e c)) (a8 (e5 d e c))):=by unfold u9 G5;rw[Di,Bv,W5,Ju z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map J.tt).contains z<;>cases (e.map J.tt).contains z<;>cases (c.map J.tt).contains z<;>simp
def v6 (b:ℕ) (e:b6) (a:ℕ) (f:ℕ->aa):aa:=b6.rec (motive:=fun _=>ℕ->aa) f (fun d _ _ _ _ _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Co (c:ℕ) (e:b6):∀ d k,v6 c e d k=m6 c (Dl e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (v6 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (v6 c f (lor d w.a0) k) (v6 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def O0 (a:ℕ) (c:b6):aa:=b6.rec (motive:=fun _=>aa) (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (v6 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Bw (c:ℕ) (d:W J) (h:e8 d=c):j8 c d=beq (e9 d) c:=by
 rw[F7,h,Nat.xor_self];have g:d.all (l5 0)=AC:=bk.mpr fun w _=>by simp[l5]
 have f:∀ l:W J,n8 0 l=e9 l:=fun l=>by
  induction l with
  | nil=>rfl
  | cons w tl e=>simp only[n8,A8,j3,Nat.zero_and,BZ,↓reduceIte,e];rfl
 rw[g,f d];simp
lemma fW (c:ℕ) (e:W J):O0 c (a8 e)=j8 c e:=by
 cases e with
 | nil=>unfold O0 a8;rw[F7];simp[n8]
 | cons w d =>
  unfold O0;dsimp only[a8]
  have h:lor (e8 d) (land w.s1 (e9 d))=e8 (w::d):=by
   rw[<- A4];change e8 d|||(w.s1&&&g2 d)=(w.s1&&&g2 d)|||e8 d;exact be _ _
  rw[h];cases g:beq (e8 (w::d)) c
  . change v6 (xor c (e8 (w::d))) (a8 (w::d)) 0 (fun f=>beq f c)=_;rw[Co,Ch,V2,F7];simp
  . exact (Bw c (w::d) (beq_eq.mp g)).symm
def I1 (d j e h:ℕ) (g f:W J) (i:b6):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=m6 a g p fun t=>m6 a f t fun u=>v6 a i u fun v=>beq v d;AA (AA AB (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);b6.rec (motive:=fun _=>aa) (y4 g e 0 fun n k=>y4 f n k fun o l=>b o l) (fun s c _ q _ _ _=>y4 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>y4 f n k fun o l=>b o l) i
lemma Lj (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by
 by_cases c:h&&&x=0
 . simp[c]
 . simp only[c,decide_false,j3];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c
lemma Cp (w:J) (c:W J):lor (e8 c) (land w.s1 (e9 c))=e8 (w::c):=by rw[<- A4];change e8 c|||(w.s1&&&g2 c)=(w.s1&&&g2 c)|||e8 c;exact be _ _
lemma Jl (g:ℕ) (f:J) (d e c:W J):I1 g f.s0 f.s1 f.a0 d e (a8 c)=j8 g (f::e5 d e c):=by
 have j:∀ (o:ℕ),o=g2 c->(((f.s1|||o)|||g2 d)|||g2 e)=e9 (f::e5 d e c):=by
  rintro _ rfl;rw[<- A4];simp only[e5,g2,J0,N4];apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (g2 d).testBit r<;>cases (g2 e).testBit r<;>cases (g2 c).testBit r<;>rfl
 have l:∀ (o pd:ℕ),o=g2 c->pd=e8 c ->
   (((pd|||(f.s1&&&o))|||((f.s1|||o)&&&g2 d)|||e8 d) |||
    (((f.s1|||o)|||g2 d)&&&g2 e)|||e8 e)=e8 (f::e5 d e c):=by
  rintro _ _ rfl rfl;simp only[e5,e8,Cx,J0,Kz,N4];apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (g2 d).testBit r<;>cases (e8 d).testBit r <;>
  cases (g2 e).testBit r<;>cases (e8 e).testBit r<;>cases (g2 c).testBit r<;>cases (e8 c).testBit r<;>rfl
 have m:∀ z y,z=e9 (f::e5 d e c)->y=e8 (f::e5 d e c) ->
   AA (motive:=fun _=>aa)
    (let i:=xor g y
     let v k:=m6 i d k fun c1=>m6 i e c1 fun c2=>v6 i (a8 c) c2 fun c3=>beq c3 g
     AA (AA AB (v f.s0) (beq (land i f.a0) 0)) (AA (v f.a0) (v f.s1) (beq (land i f.a0) 0)) (beq (land i f.s0) 0))
    (beq z g) (beq y g)=j8 g (f::e5 d e c):=by
  rintro _ _ rfl rfl;cases hq:beq (e8 (f::e5 d e c)) g
  . rw[F7];simp only[e5,w3]
    generalize g^^^e8 (f::(d.reverse++(e.reverse++c)))=h
    simp only[Lj,l5,A8,all_cons,all_append,all_reverse,n8,Cj,Kk,Co,Ch,V2];by_cases s:h&&&f.s0=0<;>by_cases t:h&&&f.a0=0<;>simp[s,t,bd,Bool.and_assoc]
  . exact (Bw g _ (beq_eq.mp hq)).symm
 unfold I1;cases c with
 | nil=>dsimp only[a8];rw[C2,C2];exact m _ _ (by simpa using j 0 rfl) (by simpa using l 0 0 rfl rfl)
 | cons w q =>
  dsimp only[a8];rw[C2,C2];have p:lor w.s1 (e9 q)=g2 (w::q):=by rw[<- A4];rfl
  exact m _ _ (j _ p) (l _ _ p (Cp w q))
def T4 (c o d n:ℕ) (b:J) (g f:W J) (e:b6):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA AB (m6 a g (lor i b.s0) fun k=>m6 a f k fun l=>v6 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (m6 a g (lor i b.a0) fun k=>m6 a f k fun l=>v6 a e l fun m=>beq m c) (m6 a g (lor i b.s1) fun k=>m6 a f k fun l=>v6 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA AB (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);b6.rec (motive:=fun _=>aa) (y4 g (lor d b.s1) (land d b.s1) fun s p=>y4 f s p fun t q=>h t q) (fun w j _ u _ _ _=>y4 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>y4 f s p fun t q=>h t q) e
lemma Jm (j:ℕ) (f c:J) (g i d:W J):T4 j f.s0 f.s1 f.a0 c g i (a8 d)=j8 j (f::c::e5 g i d):=by
 have l:∀ (p:ℕ),p=g2 d->((((f.s1|||c.s1)|||p)|||g2 g)|||g2 i)=e9 (f::c::e5 g i d):=by
  rintro _ rfl;rw[<- A4];simp only[e5,g2,J0,N4];apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g2 g).testBit r<;>cases (g2 i).testBit r<;>cases (g2 d).testBit r<;>rfl
 have m:∀ (p pd:ℕ),p=g2 d->pd=e8 d ->
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&p))|||(((f.s1|||c.s1)|||p)&&&g2 g)|||e8 g) |||
    ((((f.s1|||c.s1)|||p)|||g2 g)&&&g2 i)|||e8 i)=e8 (f::c::e5 g i d):=by
  rintro _ _ rfl rfl;simp only[e5,e8,g2,Cx,J0,Kz,N4];apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g2 g).testBit r<;>cases (e8 g).testBit r <;>
  cases (g2 i).testBit r<;>cases (e8 i).testBit r<;>cases (g2 d).testBit r<;>cases (e8 d).testBit r<;>rfl
 have o:∀ t6 d3,t6=e9 (f::c::e5 g i d)->d3=e8 (f::c::e5 g i d) ->
   AA (motive:=fun _=>aa)
    (let e:=xor j d3
     let go k:=AA
      (AA AB (m6 e g (lor k c.s0) fun v=>m6 e i v fun t=>v6 e (a8 d) t fun s=>beq s j) (beq (land e c.a0) 0))
      (AA (m6 e g (lor k c.a0) fun v=>m6 e i v fun t=>v6 e (a8 d) t fun s=>beq s j)
       (m6 e g (lor k c.s1) fun v=>m6 e i v fun t=>v6 e (a8 d) t fun s=>beq s j) (beq (land e c.a0) 0))
      (beq (land e c.s0) 0)
     AA (AA AB (go f.s0) (beq (land e f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (land e f.a0) 0)) (beq (land e f.s0) 0))
    (beq t6 j) (beq d3 j)=j8 j (f::c::e5 g i d):=by
  rintro _ _ rfl rfl;cases hq:beq (e8 (f::c::e5 g i d)) j
  . rw[F7];simp only[e5,w3]
    generalize j^^^e8 (f::c::(g.reverse++(i.reverse++d)))=h
    simp only[Lj,l5,A8,all_cons,all_append,all_reverse,n8,Cj,Kk,Co,Ch,V2];by_cases z:h&&&f.s0=0<;>by_cases a0:h&&&f.a0=0<;>by_cases a1:h&&&c.s0=0<;>by_cases a2:h&&&c.a0=0 <;>
    simp[z,a0,a1,a2,bd,Bool.and_assoc]
  . exact (Bw j _ (beq_eq.mp hq)).symm
 unfold T4;cases d with
 | nil=>dsimp only[a8];rw[C2,C2];exact o _ _ (by simpa[i9] using l 0 rfl) (by simpa[i9,j3] using m 0 0 rfl rfl)
 | cons w y =>
  dsimp only[a8];rw[C2,C2];have q:lor w.s1 (e9 y)=g2 (w::y):=by rw[<- A4];rfl
  exact o _ _ (l _ q) (m _ _ q (Cp w y))
def T3 (a:ℕ) (c:ℕ->ℕ->aa) (d:aa) (f g:ℕ) (e:b6):aa:=b6.rec (motive:=fun _=>aa) (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def T2 (a:ℕ) (e:ℕ->aa) (f:ℕ->ℕ->aa) (g:aa) (c:ℕ) (h:b6):aa:=b6.rec (motive:=fun _=>aa) (e c) (fun d _ _ _ _ i b=>AA (AA (T3 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Bo (a:ℕ) (d:aa) (e:ℕ->aa) (f:ℕ->ℕ->aa) (g:aa) (h:b6):aa:=b6.rec (motive:=fun _=>aa) d (fun c _ _ _ _ i b=>AA (AA (T2 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma kJ (c:ℕ) (g:ℕ->ℕ->aa) (d:aa) (f e:ℕ) (h:W J):T3 c g d f e (a8 h)=match h.filter (fun w=>!l5 c w) with | []=>g f e | _::_=>d:=by
 induction h with
 | nil=>rfl
 | cons w i j=>change AA (motive:=fun _=>aa) (AA d (T3 c g d f e (a8 i)) (beq (land c w.a0) 0)) (T3 c g d f e (a8 i)) (beq (land c w.s0) 0)=_;have l:(!l5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma kI (c:ℕ) (i:ℕ->aa) (g:ℕ->ℕ->aa) (f:aa) (e:ℕ) (j:W J):T2 c i g f e (a8 j)=match j.filter (fun w=>!l5 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by
 induction j with
 | nil=>rfl
 | cons w h l =>
  change AA (motive:=fun _=>aa) (AA (T3 c g f e w.tt (a8 h)) (T2 c i g f e (a8 h)) (beq (land c w.a0) 0)) (T2 c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have m:(!l5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,l,kJ,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
  cases h.filter (fun w=>!l5 c w)<;>rfl
lemma Lo (c:ℕ) (i:aa) (g:ℕ->aa) (f:ℕ->ℕ->aa) (e:aa) (l:W J):Bo c i g f e (a8 l)=match l.filter (fun w=>!l5 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by
 induction l with
 | nil=>rfl
 | cons w h o =>
  change AA (motive:=fun _=>aa) (AA (T2 c g f e w.tt (a8 h)) (Bo c i g f e (a8 h)) (beq (land c w.a0) 0)) (Bo c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have p:(!l5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AQ,o,kI,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
  cases h.filter (fun w=>!l5 c w) with
  | nil=>rfl
  | cons a m=>cases m<;>rfl
def G2 (a:ℕ) (b:b6):aa:=b6.rec (motive:=fun _=>aa) AB (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma I8 (c:ℕ) {d:W J} (h:d.length=1):G2 c (a8 d)=n4 c d:=by
 cases d with
 | nil=>simp at h
 | cons a e=>cases e with | nil=>rfl | cons _ _=>simp at h
def E2 (k:aa) (g a b:ℕ) (l:b6):aa:=b6.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ o _=>b6.rec (motive:=fun _=>aa) (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e _ _ _ _ m _=>b6.rec (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h _ _ _ _ n _=>b6.rec (motive:=fun _=>aa) (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _ _ _ _ _=>AB) n) m) o) l
lemma N8 (h:aa) (f d e:ℕ) (g:W J):E2 h f d e (a8 g)=x6 h f d e g:=by
 cases g with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>rfl
  | cons b j =>
   cases j with
   | nil=>rfl
   | cons c i=>cases i<;>rfl
lemma gN (f d e:ℕ) {g:W J} (h:g.length=3):x6 AB f d e g=x6 AC f d e g:=by
 cases g with
 | nil=>simp at h
 | cons a t =>
  cases t with
  | nil=>simp at h
  | cons b j =>
   cases j with
   | nil=>simp at h
   | cons c i=>cases i with | nil=>rfl | cons _ _=>simp at h
def V3 (m i c x y:ℕ) (f:aa) (g:ℕ->ℕ->ℕ->b6->aa) (h:ℕ->ℕ->ℕ->b6->aa) (b:J) (t:W J) (q r:ℕ) (n:b6):aa:=let a:=xor m b.tt;AA AB (let d:=sub y b.c;AA AB (AA AB (AA AB (AA AB (AA AB (M9 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD (motive:=fun _=>aa) AB (fun a _=>AD (motive:=fun _=>aa) AB (fun v _=>AD (motive:=fun _=>aa) AB (fun u _=>let s:J:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA AB (let j:=sub d b.c;AA AB (AA AB (AD (motive:=fun _=>aa) AB (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) AC (AA AB (AD (motive:=fun _=>aa) AB (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA AC AB (P3 a n))) (AA AC AB (beq a b.tt))) (AA AC AB (beq a m))) (AA AC AB (beq a 0))) (beq (land d c) c)) (D2 x b.tt a)
def J1 (i h g f n p:ℕ) (b:aa) (c d:ℕ->ℕ->ℕ->b6->aa) (q:b6) (a:W J) (o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) AC (V3 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def w9 (f g e d h i:ℕ) (a:aa) (b c:ℕ->ℕ->ℕ->b6->aa) (j:b6):aa:=J1 f g e d h i a b c j [] 0
abbrev g9:=J->J->ℕ->ℕ->W J->W J->b6->ℕ->aa
abbrev q5:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->b6->ℕ->aa
abbrev E6:=J->J->W J->W J->b6->ℕ->aa
def B4 (i:ℕ) (m n:g9) (q:J) (h g f:ℕ) (j:W J) (l:b6) (o:W J) (p:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) AC (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) AC (AA AB (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def K1 (k h:ℕ) (n:g9) (q:J) (d j i:ℕ) (l:W J) (m:b6) (o:W J) (p:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) AC (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) AB (ble (lor d r) h)) m o p
def W4 (j:ℕ) (m:g9) (p:J) (i h g:ℕ) (k:W J) (l:b6) (n:W J) (o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) AC (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def K0 (i l:ℕ) (p k:g9) (m:J) (f h g:ℕ) (j:W J) (o:b6) (q:W J) (r:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) AC (AA (AA (AA AB (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) AB (ble (land f e.tt) l)) AB (ble e.tt l))) (AA (W4 i k m f h g j d (e::c) (lor a e.s1)) (AA (W4 i k m f h g j d (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q4N (i l:ℕ) (o k:g9) (n:J) (e h g:ℕ) (j:W J) (m:b6) (q:W J) (r:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) AC (AA (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AB (ble (lor e c.tt) l)) (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AC (AA AB (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q4M (i k:ℕ) (l o:g9) (n:J) (e h g:ℕ) (j:W J) (m:b6) (q:W J) (r:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) AC (AA AB (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) AC (AA (AA (AA (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) AB (ble (land e c.tt) k)) AB (ble c.tt k)) (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Ep (f:ℕ) (g h:g9) (k:b6) (c:W J) (j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) AC (B4 f g h e e.tt e.lo e.hi b d [] a)) k c j
def X6 (e f:ℕ) (g h:g9) (l:b6) (i:W J) (k:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) AC (AA (AA (q4M e f g h b b.tt b.lo b.hi d c [] a) (q4N e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (B4 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def X7 (f e:ℕ) (i h:g9) (l:b6) (g:W J) (k:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) AC (AA (K0 f e i h a a.tt a.lo a.hi d c [] b) (K1 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble m e)) l g k
def W9 (a e:ℕ) (c d:g9) (g:b6):aa:=AA (b6.rec (motive:=fun _=>aa) AB (fun f _ _ _ _ b _=>AA (X6 a e c d g [] 0) (AA (X7 a e c d b [f] f.s1) AC (B4 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Ep a c d g [] 0) (beq e 0)
def m8 (e g:g9) (i:J) (f:W J) (m:b6) (k:W J) (l:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) AC (g i h b d f a c (lor i.tt h.tt))) AC (e i h b d f a c (land i.tt h.tt))) m k l
def Ig (j:ℕ) (h f:g9) (i:J) (e:W J) (n:b6) (l:W J) (m:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) AC (AA (AA (f i g d b e c a (lor i.tt g.tt)) AB (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) AC (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def If (i:ℕ) (e j:g9) (h:J) (g:W J) (n:b6) (l:W J) (m:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) AC (j h f d b g c a (lor h.tt f.tt))) AC (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) AB (ble (land h.tt f.tt) i)) AB (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def r3 (g:ℕ) (c:g9) (i:J) (h:W J) (m:b6) (k:W J) (l:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) AC (AA (c i f b e h a d (lor i.tt f.tt)) AB (ble (lor i.tt f.tt) g))) AB (ble (lor i.tt n) g)) m k l
def E4 (c:g9) (k:J) (f:W J) (l:b6) (i:W J) (j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) AC (c k g b e f a d (lor k.tt g.tt))) l i j
def p4 (j:ℕ) (h d:g9) (i:J) (f:W J) (n:b6) (l:W J) (m:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) AC (AA (AA (h i g c e f b a (land i.tt g.tt)) AB (ble (land i.tt g.tt) j)) AB (ble g.tt j))) (AA (E4 d i f a (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def D3 (b d:g9) (j:b6) (e:W J) (i:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) AC (m8 b d g c f [] a)) j e i
def H1 (f:ℕ) (b c:g9) (k:b6) (h:W J) (j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) AC (AA (AA (If f b c g e d [] a) (Ig f b c g e d [] a) (ble g.tt f)) (m8 b c g e d [] a) (beq g.tt f))) k h j
def z8 (f:ℕ) (g e:g9) (k:b6) (h:W J) (j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) AC (AA (p4 f g e c d b [] a) (r3 f e c d b [] a) (ble c.tt f))) AB (ble l f)) k h j
def o4 (d:ℕ) (a b:g9) (f:b6):aa:=AA (b6.rec (motive:=fun _=>aa) AB (fun e _ _ _ _ c _=>AA (H1 d a b f [] 0) (AA (z8 d a b c [e] e.s1) AC (m8 a b e [] c [] 0)) (beq e.tt d)) f) (D3 a b f [] 0) (beq d 0)
def A3 (g j:q5) (k:J) (h:W J) (p:b6) (m:W J) (o n:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) AC (j k i c f b e h a d (lor k.tt i.tt))) AC (g k i c f b e h a d (land k.tt i.tt))) p m o n
def L5 (l:ℕ) (j i:q5) (k:J) (h:W J) (q:b6) (n:W J) (p o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) AC (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) AB (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) AC (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def L4 (k:ℕ) (g l:q5) (j:J) (i:W J) (q:b6) (n:W J) (p o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) AC (l j h f c e b i d a (lor j.tt h.tt))) AC (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) AB (ble (land j.tt h.tt) k)) AB (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def E8 (i:ℕ) (d:q5) (k:J) (j:W J) (p:b6) (m:W J) (o n:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) AC (AA (d k h c g b f j a e (lor k.tt h.tt)) AB (ble (lor k.tt h.tt) i))) AB (ble (lor k.tt q) i)) p m o n
def E5 (d:q5) (n:J) (i:W J) (o:b6) (k:W J) (m l:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) AC (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def E7 (l:ℕ) (j e:q5) (k:J) (i:W J) (q:b6) (n:W J) (p o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) AC (AA (AA (j k h d g c f i b a (land k.tt h.tt)) AB (ble (land k.tt h.tt) l)) AB (ble h.tt l))) (AA (E5 e k i a (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def E9 (c e:q5) (i:b6) (a:W J) (k j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) AC (A3 c e g d f [] b a)) i a k j
def H2 (g:ℕ) (c d:q5) (j:b6) (a:W J) (l k:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) AC (AA (AA (L4 g c d h f e [] b a) (L5 g c d h f e [] b a) (ble h.tt g)) (A3 c d h f e [] b a) (beq h.tt g))) j a l k
def D4 (g:ℕ) (h f:q5) (j:b6) (a:W J) (l k:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) AC (AA (E7 g h f d e c [] b a) (E8 g f d e c [] b a) (ble d.tt g))) AB (ble m g)) j a l k
def v8 (d:ℕ) (a b:q5) (e:b6):aa:=AA (b6.rec (motive:=fun _=>aa) AB (fun f _ _ _ _ c _=>AA (H2 d a b e [] 0 0) (AA (D4 d a b c [f] f.s1 f.s0) AC (A3 a b f [] c [] 0 0)) (beq f.tt d)) e) (E9 a b e [] 0 0) (beq d 0)
def y8 (j t:ℕ) (m n p q:g9) (l:J) (f i h:ℕ) (g:W J) (k:b6) (r:W J) (s:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) AC (AA (AA (AA AB (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA AB (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) AC (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def G9 (k h r:ℕ) (m o:g9) (s:J) (b j i:ℕ) (g:W J) (l:b6) (p:W J) (q:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) AC (AA (AA (AA AB (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) AB (ble (lor b f.tt) h))) AB (ble (lor b t) h)) l p q
def jJ (j q:ℕ) (l n:g9) (r:J) (f i h:ℕ) (g:W J) (k:b6) (o:W J) (p:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) AC (AA (AA AB (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def D0 (j k o:ℕ) (q m s n:g9) (l:J) (d i h:ℕ) (g:W J) (p:b6) (t:W J) (u:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) AC (AA (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA (AA (AA AB (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) AC (AA (AA (s l e b a g f c (land d e.tt)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (beq e.tt o))) (AA (jJ j o m n l d i h g c (e::f) (lor b e.s1)) AC (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def X1 (f e j k:ℕ) (i g m h:g9) (p:b6) (l:W J) (o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) AC (AA (AA (AA (K0 f e i g a a.tt a.lo a.hi d b [] c) (K1 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (D0 f e j i g m h a a.tt a.lo a.hi d b [] c) (G9 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (D0 f e k i g m h a a.tt a.lo a.hi d b [] c) (G9 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) AB (ble q e)) p l o
def Ei (e k l:ℕ) (f g i j:g9) (o:b6) (h:W J) (n:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) AC (AA (AA (B4 e f g b b.tt b.lo b.hi d c [] a) (y8 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (y8 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Dp (e q m n:ℕ) (k l o p:g9) (r:b6):aa:=AA (b6.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ j _=>AA (o4 q (fun d h b a g f c i=>AA (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (X1 e q m n k l o p j [d] d.s1) AC (AA (AA (B4 e k l d d.tt d.lo d.hi [] j [] 0) (y8 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (y8 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Ei e m n k l o p r [] 0) (beq q 0)
def X0 (g e h:ℕ) (l j k f:g9) (o:b6) (i:W J) (n:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) AC (AA (AA (D0 g e h l j k f a a.tt a.lo a.hi d b [] c) (G9 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (p4 e k f a d b [] c) (r3 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) AB (ble p e)) o i n
def Eh (i h:ℕ) (j k f g:g9) (n:b6) (e:W J) (m:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) AC (AA (y8 i h j k f g d d.tt d.lo d.hi b c [] a) (m8 f g d b c [] a) (beq d.tt h))) n e m
def Do (h p g:ℕ) (n o l m:g9) (q:b6):aa:=AA (b6.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ j _=>AA (o4 p (fun d k c a f e b i=>AA (AA (AA AB (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA AB (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (X0 h p g n o l m j [d] d.s1) AC (AA (y8 h g n o l m d d.tt d.lo d.hi [] j [] 0) (m8 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Eh h g n o l m q [] 0) (beq p 0)
def P5 (g:ℕ) (l m:E6) (q:J) (j f i:ℕ) (h:W J) (k:b6) (o:W J) (p:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) AC (AA AB (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) AC (AA AB (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Em (j h:ℕ) (m:E6) (q:J) (e i p:ℕ) (k:W J) (l:b6) (n:W J) (o:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) AC (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) AB (ble (lor e r) h)) l n o
def Dn (h:ℕ) (k:E6) (p:J) (o g n:ℕ) (i:W J) (j:b6) (l:W J) (m:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) AC (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def El (g l:ℕ) (o k:E6) (n:J) (i e j:ℕ) (h:W J) (m:b6) (q:W J) (r:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) AC (AA (AA (AA AB (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) AB (ble (land i a.tt) l)) AB (ble a.tt l))) (AA (Dn g k n i e j h b (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def X2 (f e:ℕ) (h g:E6) (j:b6) (b:W J) (k:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) AC (AA (El f e h g a a.tt a.lo a.hi d c [] b) (Em f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble l e)) j b k
def En (e:ℕ) (f g:E6) (i:b6) (a:W J) (j:ℕ):aa:=b6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) AC (P5 e f g d d.tt d.lo d.hi b c [] a)) i a j
def O1 (o d b s:ℕ) (a:ℕ->ℕ->ℕ->b6->aa):E6:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA AB (u8 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;p7 b m e g h f (xor f h) k l fun i=>AD (motive:=fun _=>aa) AB (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def O2 (j p d b t:ℕ) (a:ℕ->ℕ->ℕ->b6->aa):E6:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA AB (u9 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;p8 b n e g h f (xor f h) l m fun i=>AD (motive:=fun _=>aa) AB (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Ci (r b g c o s:ℕ) (a:ℕ->ℕ->ℕ->b6->aa) (p:b6):aa:=let m:=O1 b g c s a;let n:=O2 r b g c s a;AA (b6.rec (motive:=fun _=>aa) AB (fun d _ _ _ _ k _=>AA (v8 o (fun d l _ _ i f j h e q=>AA AB (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA AB (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (X2 b o m n k [d] d.s0) AC (P5 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (En b m n p [] 0) (beq o 0)
def Dr (c a t:ℕ) (g:ℕ->ℕ->ℕ->ℕ->b6->aa):g9:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA AB (u8 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;p7 a p e i j f (xor f j) l m fun d=>AD (motive:=fun _=>aa) AB (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def Ed (k c a u:ℕ) (g:ℕ->ℕ->ℕ->ℕ->b6->aa):g9:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA AB (u9 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;p8 a q e i j f (xor f j) m n fun d=>AD (motive:=fun _=>aa) AB (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Cz (n f b:ℕ) (i:ℕ->ℕ->ℕ->b6->aa) (a0 b0 a:J) (j:ℕ) (p o:W J) (h:b6) (v x q z e:ℕ):aa:=let c:=sub x a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (u8 v a0 b0 p o h fun r u l c0 y=>p7 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD (motive:=fun _=>aa) AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (T4 n d e g a p o h)) (y7 n j d g a.s0 a.a0)) (beq (land c f) f)
def Db (s n f b:ℕ) (i:ℕ->ℕ->ℕ->b6->aa) (b0 c0 a:J) (j:ℕ) (p o:W J) (h:b6) (w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (u9 s w b0 c0 p o h fun r v l d0 z=>p8 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD (motive:=fun _=>aa) AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (T4 n d e g a p o h)) (y7 n j d g a.s0 a.a0)) (beq (land c f) f)
def Kx (f d c:ℕ) (b:ℕ->ℕ->ℕ->b6->aa) (k l:J) (z y:W J) (u:b6) (x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA AB (let g:=land p h;AA AB (u8 x k l z y u fun r w o d0 b0=>p7 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD (motive:=fun _=>aa) AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def La (u f d c:ℕ) (b:ℕ->ℕ->ℕ->b6->aa) (k l:J) (a0 z:W J) (v:b6) (y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA AB (let g:=land p h;AA AB (u9 u y k l a0 z v fun r x o e0 c0=>p8 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD (motive:=fun _=>aa) AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def U4 (f b a b0:ℕ) (o:aa) (l:ℕ->ℕ->ℕ->b6->aa) (k:ℕ->ℕ->ℕ->b6->aa) (t:ℕ->ℕ->ℕ->ℕ->b6->aa):g9:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA AB (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA AB (Kx f b a l p q n m h s c g j d) o) AC (AA AB (Cz f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) AC (AA AB (Cz f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) AC (AA AB (u8 s p q n m h fun y x u c0 a0=>let v:=land g d;p7 a s g j v d (xor d v) p q fun r=>AD (motive:=fun _=>aa) AB (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def U6 (h f b a c0:ℕ) (p:aa) (m:ℕ->ℕ->ℕ->b6->aa) (l:ℕ->ℕ->ℕ->b6->aa) (u:ℕ->ℕ->ℕ->ℕ->b6->aa):g9:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA AB (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA AB (La h f b a m q r o n i t c g k d) p) AC (AA AB (Db h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) AC (AA AB (Db h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) AC (AA AB (u9 h t q r o n i fun z y v d0 b0=>let w:=land g d;p8 a t g k w d (xor d w) q r fun s=>AD (motive:=fun _=>aa) AB (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Ea (h e c b u g t k i:ℕ) (a:ℕ->ℕ->ℕ->b6->aa) (m:ℕ->ℕ->ℕ->ℕ->b6->aa) (f:ℕ->ℕ->ℕ->b6->aa) (d:ℕ->ℕ->ℕ->ℕ->b6->aa) (j:b6):aa:=let n:=Dr c b i d;let o:=Ed h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=U4 e c b i AB a f d;let q:=U6 h e c b i AB a f d;AD (motive:=fun _=>aa) AB (fun s _=>Bo s (AA (w9 h e c g k i AC l a j) AC (o4 k p q j)) (fun r=>AA (w9 h e c g k i AC l a j) AC (Do e k r n o p q j)) (fun r v=>Dp e k r v n o p q j) (W9 e k n o j) j) (add (xor e t) 1)) (AA (w9 h e c g k i AC l a j) AC (o4 k (U4 e c b i AC a f d) (U6 h e c b i AC a f d) j)) (beq g e)
def Dq (g f b x:ℕ) (k:ℕ->ℕ->ℕ->b6->aa):g9:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA AB (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA AB (AA AB (u8 t q r n m j fun y s u z w=>p7 b t i o d e h q r fun l=>AD (motive:=fun _=>aa) AB (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (I1 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Ec (p g f b y:ℕ) (k:ℕ->ℕ->ℕ->b6->aa):g9:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA AB (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA AB (AA AB (u9 p u r s n m j fun z t v a0 x=>p8 b u i o d e h r s fun l=>AD (motive:=fun _=>aa) AB (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (I1 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Cv (j0 h a t s0 n0:ℕ) (k:ℕ->ℕ->ℕ->b6->aa) (f0:ℕ->ℕ->ℕ->b6->aa) (t0:b6):aa:=let b0 (k0:aa) (m n:J) (x r w q:ℕ) (p o:W J) (e:b6) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:J->ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=AA (u8 v m n p o e fun g l b g0 f=>p7 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (u9 j0 v m n p o e fun g l b g0 f=>p8 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA AB (let z:=sub c n.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD (motive:=fun _=>aa) AB (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) AC (AA AB (let y:=sub c m.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD (motive:=fun _=>aa) AB (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) AC (let s:=lor x r;AA AB (let u:=xor j i;AA AB (AA AB (d0 u fun d g l b g0 f=>AD (motive:=fun _=>aa) AB (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (I1 h i j u p o e)) (AA (beq (lor s u) h) AC (beq (lor s i) h))) (beq (lor s j) h));v8 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA AB (b0 AB m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA AB (b0 AC m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Dz (g e c b f i h:ℕ) (a:ℕ->ℕ->ℕ->b6->aa) (d:ℕ->ℕ->ℕ->b6->aa) (j:b6):aa:=AA (w9 g e c f i h AB a a j) AC (AA (W9 e i (Dq e c b h d) (Ec g e c b h d) j) (Cv g e c b i h a d j) (beq f e))
def W8 (s0 y e m l0:ℕ) (s t0:aa) (k0:ℕ->ℕ->ℕ->b6->aa) (l:ℕ->ℕ->ℕ->ℕ->b6->aa) (h:ℕ->ℕ->ℕ->ℕ->b6->aa) (u0:aa) (t u:J) (x0 v0:ℕ) (q0 p0:W J) (j0:b6) (m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:J->ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (u8 m0 t u q0 p0 j0 fun c g b c0 d=>p7 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (u9 s0 m0 t u q0 p0 j0 fun c g b c0 d=>p8 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=b6.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD (motive:=fun _=>aa) AB (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA AB (k0 a.tt i (lor a.s0 q) f) (O0 y f)) s) (add i 1)) (beq (land i e) e)) AC (AA AB (let w:=sub p u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=b6.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD (motive:=fun _=>aa) AB (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) AC (AA AB (let v:=sub p t.c;AA AB (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=b6.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD (motive:=fun _=>aa) AB (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) AC (AA AB (z fun a c g b c0 d=>AD (motive:=fun _=>aa) AB (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def O8 (j s a b d p x n i:ℕ) (c:ℕ->ℕ->ℕ->ℕ->b6->aa) (f:ℕ->ℕ->ℕ->b6->aa) (g:ℕ->ℕ->ℕ->ℕ->b6->aa) (h:ℕ->ℕ->ℕ->ℕ->b6->aa) (o:b6):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (w9 j s a x n i AC (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) AC (o4 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA AB (W8 j s a b p m w f g h AB q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA AB (W8 j s a b p m w f g h AC q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def U3 (u0 n a r m c0 a1 x0:ℕ) (h:ℕ->ℕ->ℕ->b6->aa) (d:ℕ->ℕ->ℕ->ℕ->b6->aa) (b1:b6):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:J) (z q:ℕ) (t s:W J) (l:b6) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:J->ℕ->ℕ->ℕ->ℕ->b6->aa):aa:=let r0:=xor h0 g0;AA (u8 x i j t s l fun f k c k0 g=>p7 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (u9 u0 x i j t s l fun f k c k0 g=>p8 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA AB (let p:=sub (sub e i.c) j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=b6.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD (motive:=fun _=>aa) AB (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) AC (AA AB (let b0:=sub e j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=b6.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD (motive:=fun _=>aa) AB (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) AC (AA AB (let a0:=sub e i.c;AA AB (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=b6.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD (motive:=fun _=>aa) AB (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) AC (AA AB (e0 fun b f k c k0 g=>AD (motive:=fun _=>aa) AB (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));v8 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA AB (i0 AB i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA AB (i0 AC i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure Vf where
 fTight:ℕ->ℕ->ℕ->b6->aa
 fMono :ℕ->ℕ->ℕ->ℕ->b6->aa
 fD0   :ℕ->ℕ->ℕ->b6->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->b6->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->b6->aa
def g8 (e b g i f:ℕ):ℕ->Vf:=let c:=shiftRight f 5;AD (motive:=fun _=>Vf) ⟨fun _ _ _ d=>E2 AB e b g d,fun _ _ _ _ d=>E2 AB e b g d,fun _ _ _ d=>E2 AC e b g d,fun _ _ _ _ d=>E2 AC e b g d,fun _ _ _ _ d=>E2 AC e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA AB (Ci e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA AB (U3 e i f c j m k l h.fTight h.fMono d) (beq a i)) AC (AA AB (G2 b d) (beq m 1)),fun k l a d=>Dz e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Ea e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (O8 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) AC (AA AB (G2 b d) (beq m 1))⟩)
def f7 (m j l o n:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) (n4 j ws) (fun g _=>AD (motive:=fun _=>aa) (z7 nb j l ws) (fun h _=>AD (motive:=fun _=>aa) (x6 nb m j l ws) (fun i _=>let d:=g8 m j l o n (succ i);let c:=X9 ws;let b:=succ (succ (succ i));AA (AA AB (Ef ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) AC (n4 j ws)) h) g) k
def A9 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W i1:=if chkT then (if beq (d5 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j8 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def p3 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W i1 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !m7 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then G5 v tt ws else G1 tt ws) then [] else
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
 let other:=lor pmCut (d5 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A9 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||y7 g other j n a.s0 a.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||y7 g other j n b.s0 b.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def E0 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f9 d b
  let r:=e5 j k g
  p3 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  p3 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  E0 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def o5 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f9 d a
  E0 g i f d e sz ls pz ws a sa h rest [] preCut ++
  o5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def G6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i1 :=
 let tt:=xor h a.tt
 if !D2 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w8 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d5 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def u4 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::post,h,d =>
  G6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  u4 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def m3 (f g e nk:ℕ) (p:aa×i1):W (aa×i1) :=
 let sz:=X9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d5 AB p.2.ws) g then
   (o5 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (o5 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (u4 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma Ld {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma hE (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:i1->aa):(A9 d e g i h c).any f=if e then (beq (d5 AB c) d&&f ⟨i,h,c⟩) else if g then (j8 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold A9;cases e<;>cases g<;>cases beq (d5 AB c) d<;>cases j8 d c<;>simp
lemma By (f a b:J) (d e c:W J):d5 AB (f::a::b::e5 d e c)=lor (b8 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[e5,m2,v7,A7,N3,f9,i9];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d5 AB d).testBit r<;>cases (d5 AB e).testBit r<;>cases (d5 AB c).testBit r<;>rfl
lemma T7 (f a:J) (d e c:W J):d5 AB (f::a::e5 d e c)=lor (lor (lor (lor (b8 d) (b8 e)) (b8 c)) f.s0) a.s0:=by
 simp only[e5,m2,v7,A7,N3,f9,i9];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d5 AB d).testBit r<;>cases (d5 AB e).testBit r<;>cases (d5 AB c).testBit r<;>rfl
lemma D6 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[ca,cj] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[az,h.1] using this,by simpa using h.2⟩
lemma w4 {c a b z:ℕ} (h:m7 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (W0 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma J5 {c a b z:ℕ} (h:c < z):m7 c a b z=AC:=(W0 ..).mpr (inr (inr (inr h)))
lemma Ll {c a b z:ℕ} (h:b=c):m7 c a b z=AC:=(W0 ..).mpr (inr (inr (inl h)))
lemma dR (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:i1->aa):∀ j g,(E0 q v i d e sz ls pz ws a (f9 d a) l j g (lor (d5 d l) (d5 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(p3 q v i d e sz ls pz ws a b (f9 d a) (f9 d b) (lor (d5 d l) (d5 d (o++g))) (e5 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (d5 d p) (d5 d m)) (f9 d b)=lor (d5 d p) (d5 d (b::m)):=fun p m b=>by
  change (d5 d p|||d5 d m)|||f9 d b=d5 d p|||(f9 d b|||d5 d m);rw[bd,be (d5 d m) (f9 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[E0,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[E0,any_append,ad,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[List.reverse_append,ay] using s,t,by simpa[ay] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases D6 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[ay] using y⟩
lemma I0 (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:i1->aa):∀ l f,(o5 p r j d i sz ls pz ws l f (d5 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(p3 p r j d i sz ls pz ws a b (f9 d a) (f9 d b) (lor (d5 d (m++f)) (d5 d g)) (e5 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (d5 d v) (f9 d x)=d5 d (x::v):=fun x v=>be _ _;have h0:∀ f:W J,d5 d f=lor (d5 d f) (d5 d []):=fun f=>by change d5 d f=d5 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[o5,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[o5,any_append,ad,q,ih (a::f)];rw[h0 f,dR];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ay] using congrArg (a::·) e,o,by simpa[ay] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases D6 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cj] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[ay] using t⟩
lemma X5 (x:J) (c:W J):lor (e9 c) x.s1=e9 (x::c):=be _ _
lemma J9 (x:J) (c:W J):lor (b8 c) x.s0=b8 (x::c):=be _ _
lemma B2 (p m:W J) (x:J):lor (lor (e9 p) (e9 m)) x.s1=lor (e9 p) (e9 (x::m)):=by change (e9 p|||e9 m)|||x.s1=e9 p|||(x.s1|||e9 m);rw[bd,be (e9 m) x.s1]
lemma B1 (p m:W J) (x:J):lor (lor (b8 p) (b8 m)) x.s0=lor (b8 p) (b8 (x::m)):=by change (b8 p|||b8 m)|||x.s0=b8 p|||(x.s0|||b8 m);rw[bd,be (b8 m) x.s0]
lemma X4 (p:W J):e9 p=lor (e9 p) (e9 []):=by change e9 p=e9 p|||0;simp
lemma X3 (p:W J):b8 p=lor (b8 p) (b8 []):=by change b8 p=b8 p|||0;simp
lemma mY (a:J):a.s1=e9 [a]:=by change a.s1=a.s1|||0;simp
lemma mX (a:J):a.s0=b8 [a]:=by change a.s0=a.s0|||0;simp
lemma G7 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (co d)] at h;cases h
lemma C7 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma n6 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma O6 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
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
lemma B6 (e c d i f m l j:ℕ) (g:W J) (h:g.length=m+3):(g8 e c d i f m).fTight l j (b8 g) (a8 g)=f7 e c d i f (m+2) AB l j g/\(g8 e c d i f m).fTight l j (b8 g) (a8 g)=f7 e c d i f (m+2) AC l j g:=by
 cases m with
 | zero =>
  change E2 AB e c d (a8 g)=x6 AB e c d g /\
      E2 AB e c d (a8 g)=x6 AC e c d g
  rw[N8];exact ⟨rfl,gN e c d h⟩
 | succ m =>
  have r:n4 c g=AB:=by
   rw[G3];cases g with
   | nil=>simp at h
   | cons _ q=>cases q with | nil=>simp at h | cons _ _=>simp
  have o:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=AC:=beq_eq.mpr (by omega);constructor<;>(unfold f7;dsimp only;rw[G4,B0,r,o,p])
lemma B7 (g c e i f m r q:ℕ) (d:W J) (h:d.length<=m+2):(g8 g c e i f m).fMono r q d.length (b8 d) (a8 d)=f7 g c e i f (m+2) AB r q d:=by
 cases m with
 | zero=>exact N8 AB g c e d
 | succ m =>
  have p:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n6 (by omega);unfold f7;dsimp only;rw[G4,B0,p,o];dsimp only;by_cases l:d.length=1
  . have j:beq d.length 1=AC:=beq_eq.mpr l
    change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G2 c (a8 d)) (beq d.length 1)) =
        AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G2 c (a8 d)) (beq d.length 1))) AC (n4 c d)
    rw[j];dsimp only;rw[I8 c l];cases n4 c d<;>rfl
  . have j:beq d.length 1=AB:=n6 l
    have t:n4 c d=AB:=by
     rw[G3];cases d with
     | nil=>rfl
     | cons _ s=>cases s with | nil=>exact absurd rfl l | cons _ _=>simp
    rw[t]
lemma N7 (f c d i e m q p:ℕ) (g:W J) (h:g.length=m+2):(g8 f c d i e m).fD0 q p (b8 g) (a8 g)=f7 f c d i e (m+2) AC q p g:=by
 cases m with
 | zero=>exact N8 AC f c d g
 | succ m =>
  have s:n4 c g=AB:=by
   rw[G3];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp
  have l:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=AB:=n6 (by omega);have o:beq g.length (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[G4,B0,s,l,j,o]
lemma U9 (g c d i f m r q:ℕ) (e:W J) (h:e.length=m+1):(g8 g c d i f m).fD1 r q (b8 e) (e8 e) (a8 e)=f7 g c d i f (m+2) AC r q e:=by
 cases m with
 | zero=>exact N8 AC g c d e
 | succ m =>
  have t:n4 c e=AB:=by
   rw[G3];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp
  have o:ble e.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=AB:=n6 (by omega);have j:beq e.length (succ (succ (succ m)))=AB:=n6 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[G4,B0,t,o,l,j,p]
lemma Cu (g c e i f m t s:ℕ) (d:W J) (h:d.length<=m):(g8 g c e i f m).fD2 t s d.length (b8 d) (a8 d)=f7 g c e i f (m+2) AC t s d:=by
 cases m with
 | zero=>exact N8 AC g c e d
 | succ m =>
  have r:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n6 (by omega);have l:beq d.length (succ (succ (succ m)))=AB:=n6 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=AB:=n6 (by omega);unfold f7;dsimp only;rw[G4,B0,r,o,l,j];dsimp only;by_cases q:d.length=1
  . have p:beq d.length 1=AC:=beq_eq.mpr q
    change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G2 c (a8 d)) (beq d.length 1)) =
        AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (G2 c (a8 d)) (beq d.length 1))) AC (n4 c d)
    rw[p];dsimp only;rw[I8 c q];cases n4 c d<;>rfl
  . have p:beq d.length 1=AB:=n6 q
    have y:n4 c d=AB:=by
     rw[G3];cases d with
     | nil=>rfl
     | cons _ v=>cases v with | nil=>exact absurd rfl q | cons _ _=>simp
    rw[y]
lemma y9 (o:ℕ) (k2:W J) (y v:q5):let S1 p m:=lor (e9 p) (e9 m)
  let S0 p m:=lor (b8 p) (b8 m)
  let Hit a b e c d :=
   (m7 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e9 d) (S0 e c) (b8 d) e c (a8 d) (land a.tt b.tt)=AC) \/
   (m7 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e9 d) (S0 e c) (b8 d) e c (a8 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (v8 o y v (a8 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->v8 o y v (a8 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[ay] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[az,ay] using c1,by simpa[ay] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[ay] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[az,ay] using c1,by simpa[ay] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o)->(A3 y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[A3,a8,d2]
  | cons b d ih =>
   intro c o0;unfold A3 at ih ⊢;dsimp only[a8];rw[h6,h6,ad,ad,s];dsimp only[S1,S0];rw[B2,B1,ih (b::c) o0];have hp:∀ t,m7 o a.tt b.tt t=AC:=fun t=>(W0 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(L5 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[L5,a8,d2]
  | cons b d ih =>
   intro c g l e1;unfold L5 at ih ⊢;dsimp only[a8];rw[h6,ad,s];dsimp only[S1,S0];rw[B2,B1,ih (b::c) g l e1];apply or_congr_left;simp only[n9,kN,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ad,Ll (beq_eq.mp e4),true_and]
   . simp only[e4,ac,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ac,↓reduceIte,J5 (G7 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (w4 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (w4 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . exact absurd (w4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(L4 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[L4,a8,d2]
  | cons b d ih =>
   intro c g l e3;unfold L4 at ih ⊢;dsimp only[a8];rw[h6,h6,ad,ad,s];dsimp only[S1,S0];rw[B2,B1,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:m7 o a.tt b.tt (lor a.tt b.tt)=AC:=J5 (lt_of_lt_of_le e3 (U2 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[n9];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Ll (beq_eq.mp e4),true_and]
   . simp only[e4,ac,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ac,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ac,↓reduceIte,J5 (G7 l1),true_and]
       . simp only[↓reduceIte,ac,false_iff];rintro ⟨i,_⟩;exact absurd (w4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ac,false_iff];rintro ⟨i,_⟩;exact absurd (w4 i g l e2) (Nat.not_lt.mpr (le_trans (Cc a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (E8 o v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->E8 o v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold E8;simp only[a8];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (j1 d))) o
     . simp only[c3,h6,ad,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[n9] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ac,↓reduceIte] at h1;exact inr ⟨J5 (G7 q),h1⟩
         . simp only[q,↓reduceIte,ac] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[B2,B1] at h2;exact inr (ih1 h2)
     . simp only[c3,n9,ac] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (w4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (I3 a.tt c2.tt) e1))
      . exact w4 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (j1 d))) o=AB:=C7 (lt_of_lt_of_le m0 (fM (ws:=b::d) b2));simp only[c3,h6,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[n9];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (w4 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . simp only[C7 (w4 i g l (b1 b (by simp))),ac,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[B2,B1];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (E5 v a e (a8 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e9 d) (S0 e (m1++c)) (b8 d) e (m1++c) (a8 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[E5,a8,ac,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold E5 at ih ⊢;dsimp only[a8];rw[h6,ad];dsimp only[S1,S0];rw[B2,B1,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[az,ay] using c1,by simpa[S1,S0,ay] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ay] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (E7 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->E7 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,m7 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>J5 (lt_of_lt_of_le e3 (U2 a.tt x.tt));unfold E7;simp only[a8];constructor
   . intro h;cases c3:ble (lor b.tt (j1 d)) o
     . simp only[c3,h6,ad,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[n9] at h1;cases p2:ble b.tt o
         . simp only[p2,ac,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ac,↓reduceIte] at h1;exact inl ⟨J5 (G7 l1),h1⟩
           . simp only[l1,↓reduceIte,ac] at h1
         . simp only[p2,↓reduceIte,ac] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[B2,B1] at h3;exact inr (ih1 h3)
     . simp only[c3,h6,ad,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[B2,B1] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (j1 d)) o
     . simp only[h6,ad];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[n9];have s1:=w4 i g l (b1 b (by simp));simp only[C7 (lt_of_lt_of_le s1 (Cc a.tt b.tt)),C7 s1,ac,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[B2,B1];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Kp (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e9 j) (S0 e (m1++c)) (b8 j) e (m1++c) (a8 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (w4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cc a.tt c2.tt) hble_b'))
        . exact h2
       simp only[h6,ad];rcases D6 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[B2,B1];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ay] using o1⟩
 have w0:∀ f r,o=0->(E9 y v (a8 f) r (e9 r) (b8 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[E9,a8,d1]
  | cons a a1 ih=>intro r o0;unfold E9 at ih ⊢;dsimp only[a8];rw[h6,ad,b0,X5,J9,ih (a::r) o0,X4 r,X3 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(H2 o y v (a8 f) r (e9 r) (b8 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[H2,a8,d1]
  | cons a a1 ih =>
   intro r g;unfold H2 at ih ⊢;dsimp only[a8];rw[h6,ad,b0,X5,J9,ih (a::r) g,X4 r,X3 r,n9];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ac,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (G7 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (D4 o y v (a8 f) r (e9 r) (b8 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->D4 o y v (a8 f) r (e9 r) (b8 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D4;simp only[a8];constructor
   . intro h;cases c3:ble (lor a2.tt (j1 a0)) o
     . simp only[c3,h6,ad,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[X4 r,X3 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (G7 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[X5,J9] at h2;exact inr (ih1 h2)
     . simp only[c3,n9,ac] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (j1 a0)) o=AB:=by
      apply C7;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (w4 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (I3 r1.tt c2.tt) (Kp (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (w4 i g (b1 r1 k0) (b1 c2 k3)) (fN (ws:=a2::a0) k0 k3)
     simp only[c3,h6,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with h5 | s0
     . left;rw[X4 r,X3 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (G7 q)).2 (fun z hz=>b1 z (by simp[hz])) h5
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) h5
     . right;rw[X5,J9];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AE]
 unfold v8;rw[n9];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ac,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[a8];rw[n9];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[h6,ad,<- r0,b0,mY,mX];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(aF.mp u2).1 (au.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ac,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma v3 (j:ℕ) (p o:g9) (z:W J):o4 j p o (a8 z)=v8 j (fun a b e v _ _ c l i t=>p a b e v c l i t) (fun a b e v _ _ c l i t=>o a b e v c l i t) (a8 z):=by
 let s:q5:=fun a b e v _ _ c l i t=>p a b e v c l i t;let r:q5:=fun a b e v _ _ c l i t=>o a b e v c l i t
 have hF:∀ a c d m e f,m8 p o a c (a8 d) m e=A3 s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[m8,A3,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have hL:∀ a c d m e f,Ig j p o a c (a8 d) m e=L5 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[Ig,L5,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have hG:∀ a c d m e f,If j p o a c (a8 d) m e=L4 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[If,L4,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have a3:∀ a c d m e f,r3 j o a c (a8 d) m e=E8 j r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[r3,E8,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have y:∀ a c d m e f,E4 o a c (a8 d) m e=E5 r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[E4,E5,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0)]
 have a4:∀ a c d m e f,p4 j p o a c (a8 d) m e=E7 j s r a c (a8 d) m e f:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g h=>intro m e f;dsimp only[p4,E7,a8] at h ⊢;rw[h (b::m) (lor e b.s1) (lor f b.s0),y]
 have a2:∀ d c e f,D3 p o (a8 d) c e=E9 s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[D3,E9,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),hF]
 have a1:∀ d c e f,H1 j p o (a8 d) c e=H2 j s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[H1,H2,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),hG,hL,hF]
 have a0:∀ d c e f,z8 j p o (a8 d) c e=D4 j s r (a8 d) c e f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g h=>intro c e f;dsimp only[z8,D4,a8] at h ⊢;rw[h (a::c) (lor e a.s1) (lor f a.s0),a4,a3]
 unfold o4 v8;cases beq j 0
 . cases z with
   | nil=>rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (H1 j p o (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (z8 j p o (a8 q) [a] a.s1) AC (m8 p o a [] (a8 q) [] 0)) (beq a.tt j) =
        AA (motive:=fun _=>aa) (H2 j s r (a8 (a::q)) [] 0 0) (AA (motive:=fun _=>aa) (D4 j s r (a8 q) [a] a.s1 a.s0) AC (A3 s r a [] (a8 q) [] 0 0)) (beq a.tt j)
    rw[a1 (a::q) [] 0 0,a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact a2 z [] 0 0
lemma D5 (e c d:aa):AA (motive:=fun _=>aa) e (AA (motive:=fun _=>aa) e AC d) c=AA (motive:=fun _=>aa) e AC (AA (motive:=fun _=>aa) AB d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Kg (d b c:aa):AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) d AC c) d b=AA (motive:=fun _=>aa) d AC (AA (motive:=fun _=>aa) c AB b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev i4 (m60:ℕ) (isOr:aa) (h:g9):g9 :=
 fun a b p1 s1 pre mid post tt=>AA AB (h a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) isOr) (AA (land a.hi b.hi) (lor a.hi b.hi) isOr))) m60)
abbrev y6 (m60 v1:ℕ) (isOr:aa) (h k:g9):g9 :=
 fun a b p1 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v1)) (k a b p1 s1 pre mid post tt) (beq a.tt v1)
abbrev v9 (m60 v1 v2:ℕ) (isOr:aa) (h k:g9):g9 :=
 fun a b p1 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v1)) (beq a.tt v2)) (AA (i4 m60 isOr h a b p1 s1 pre mid post tt) (k a b p1 s1 pre mid post tt) (beq b.tt v2)) (beq a.tt v1)
lemma P1 (v:ℕ) (a:J) (r j o i:g9) (f d m:W J) (h:ℕ) (h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t) (z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(m8 r j a f (a8 d) m h=m8 o i a f (a8 d) m h)/\(r3 v j a f (a8 d) m h=r3 v i a f (a8 d) m h)/\(p4 v r j a f (a8 d) m h=p4 v o i a f (a8 d) m h):=by
 have cF:∀ d m h,m8 r j a f (a8 d) m h=m8 o i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[m8,a8] at l ⊢;rw[l,h1,z]
 have a0:∀ d m h,r3 v j a f (a8 d) m h=r3 v i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[r3,a8] at l ⊢;rw[l,z]
 have y:∀ d m h,E4 j a f (a8 d) m h=E4 i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[E4,a8] at l ⊢;rw[l,z]
 have a1:∀ d m h,p4 v r j a f (a8 d) m h=p4 v o i a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g l=>intro m h;dsimp only[p4,a8] at l ⊢;rw[l,y,h1,z]
 exact ⟨cF d m h,a0 d m h,a1 d m h⟩
lemma I9 (c j:ℕ) (l h:g9) (a:J) (e d m:W J) (f:ℕ):(B4 c l h a a.tt a.lo a.hi e (a8 d) m f=m8 (i4 c AB l) (i4 c AC h) a e (a8 d) m f)/\(K1 c j h a a.tt a.lo a.hi e (a8 d) m f=r3 j (i4 c AC h) a e (a8 d) m f)/\(K0 c j l h a a.tt a.lo a.hi e (a8 d) m f=p4 j (i4 c AB l) (i4 c AC h) a e (a8 d) m f):=by
 have r:∀ d m f,B4 c l h a a.tt a.lo a.hi e (a8 d) m f=m8 (i4 c AB l) (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[B4,m8,a8,i4] at i ⊢;rw[i,D5]
 have p:∀ d m f,K1 c j h a a.tt a.lo a.hi e (a8 d) m f=r3 j (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[K1,r3,a8,i4] at i ⊢;rw[i,D5,Kg]
 have o:∀ d m f,W4 c h a a.tt a.lo a.hi e (a8 d) m f=E4 (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[W4,E4,a8,i4] at i ⊢;rw[i,D5]
 have q:∀ d m f,K0 c j l h a a.tt a.lo a.hi e (a8 d) m f=p4 j (i4 c AB l) (i4 c AC h) a e (a8 d) m f:=by
  intro d;induction d with | nil=>intros;rfl | cons b g i=>intro m f;dsimp only[K0,p4,a8,i4] at i ⊢;rw[i,o,D5,D5]
 exact ⟨r d m f,p d m f,q d m f⟩
lemma V8 (c i:ℕ) (h f:g9) (m:W J):W9 c i h f (a8 m)=o4 i (i4 c AB h) (i4 c AC f) (a8 m):=by
 have r:∀ d e j,Ep c h f (a8 d) e j=D3 (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[Ep,D3,a8] at l ⊢;rw[l,(I9 c i h f a e g [] j).1]
 have p:∀ d e j,X6 c i h f (a8 d) e j=H1 i (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[X6,H1,a8] at l ⊢;rw[l,(I9 c i h f a e g [] j).1];rfl
 have o:∀ d e j,X7 c i h f (a8 d) e j=z8 i (i4 c AB h) (i4 c AC f) (a8 d) e j:=by
  intro d;induction d with | nil=>intros;rfl | cons a g l=>intro e j;dsimp only[X7,z8,a8] at l ⊢;rw[l,(I9 c i h f a e g [] j).2.1,(I9 c i h f a e g [] j).2.2]
 unfold W9 o4;cases beq i 0
 . cases m with
   | nil=>rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (X6 c i h f (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (X7 c i h f (a8 q) [a] a.s1) AC (B4 c h f a a.tt a.lo a.hi [] (a8 q) [] 0)) (beq a.tt i) =
        AA (motive:=fun _=>aa) (H1 i (i4 c AB h) (i4 c AC f) (a8 (a::q)) [] 0) (AA (motive:=fun _=>aa) (z8 i (i4 c AB h) (i4 c AC f) (a8 q) [a] a.s1) AC (m8 (i4 c AB h) (i4 c AC f) a [] (a8 q) [] 0)) (beq a.tt i)
    rw[p (a::q) [] 0,o q [a] a.s1,(I9 c i h f a [] q [] 0).1]
 . exact r m [] 0
lemma Cn (i j v:ℕ) (hA r z p:g9) (a:J) (f d m:W J) (h:ℕ):let o:g9:=fun x b y s e c q t=>AA (i4 i AB hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v)
  let l:g9:=fun x b y s e c q t=>AA (i4 i AC r x b y s e c q t) (p x b y s e c q t) (beq b.tt v)
  (y8 i v hA r z p a a.tt a.lo a.hi f (a8 d) m h=m8 o l a f (a8 d) m h) /\
  (G9 i j v r p a a.tt a.lo a.hi f (a8 d) m h=r3 j l a f (a8 d) m h) /\
  (D0 i j v hA r z p a a.tt a.lo a.hi f (a8 d) m h=p4 j o l a f (a8 d) m h):=by
 intro o l
 have hF:∀ d m h,y8 i v hA r z p a a.tt a.lo a.hi f (a8 d) m h=m8 o l a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g ih=>intro m h;dsimp only[y8,m8,a8] at ih ⊢;rw[ih];dsimp only[o,l,i4];cases beq b.tt v<;>simp only[h6,Bool.or_assoc]
 have a0:∀ d m h,D0 i j v hA r z p a a.tt a.lo a.hi f (a8 d) m h=p4 j o l a f (a8 d) m h:=by
  intro d;induction d with | nil=>intros;rfl | cons b g ih =>
   intro m h;dsimp only[D0,p4,a8] at ih ⊢;rw[ih];dsimp only[o,l,i4];cases ble (lor b.tt (j1 g)) j
   . cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[h6,Bool.or_assoc]
   . rfl
 exact ⟨hF d m h,rfl,a0 d m h⟩
lemma Lc (e h l j:ℕ) (o i r p:g9) (ws:W J):Dp e h l j o i r p (a8 ws)=o4 h (v9 e l j AB o r) (v9 e l j AC i p) (a8 ws):=by
 set y:=v9 e l j AB o r;set s:=v9 e l j AC i p
 have m:∀ a c d f,
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (B4 e o i a a.tt a.lo a.hi c (a8 d) [] f) (y8 e l o i r p a a.tt a.lo a.hi c (a8 d) [] f) (beq a.tt j))
    (y8 e j o i r p a a.tt a.lo a.hi c (a8 d) [] f) (beq a.tt l)=m8 y s a c (a8 d) [] f) /\
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (K0 e h o i a a.tt a.lo a.hi c (a8 d) [] f) (K1 e h i a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h))
    (AA (motive:=fun _=>aa) (D0 e h l o i r p a a.tt a.lo a.hi c (a8 d) [] f) (G9 e h l i p a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h)) (beq a.tt j))
    (AA (motive:=fun _=>aa) (D0 e h j o i r p a a.tt a.lo a.hi c (a8 d) [] f) (G9 e h j i p a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h)) (beq a.tt l) =
    AA (motive:=fun _=>aa) (p4 h y s a c (a8 d) [] f) (r3 h s a c (a8 d) [] f) (ble a.tt h)):=by
  intro a c d f;cases z:beq a.tt l
  . cases h2:beq a.tt j
    . have t:=I9 e h o i a c d [] f;have v:=P1 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v9];rw[z,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v9];rw[z,h2])
      exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
    . have t:=Cn e h l o i r p a c d [] f;have v:=P1 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v9];rw[z,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v9];rw[z,h2])
      exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
  . have t:=Cn e h j o i r p a c d [] f;have v:=P1 h a _ _ y s c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[y,v9];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[s,v9];rw[z])
    exact ⟨t.1.trans v.1,by rw[t.2.1,t.2.2,v.2.1,v.2.2]⟩
 have a1:∀ d c f,Ei e l j o i r p (a8 d) c f=D3 y s (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g ih=>intro c f;dsimp only[Ei,D3,a8] at ih ⊢;rw[ih,(m a c g f).1]
 have a0:∀ d c f,X1 e h l j o i r p (a8 d) c f=z8 h y s (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g ih=>intro c f;dsimp only[X1,z8,a8] at ih ⊢;rw[ih,(m a c g f).2]
 unfold Dp;cases h0:beq h 0
 . cases ws with
   | nil=>unfold o4;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (o4 h y s (a8 (a::q))) (AA (motive:=fun _=>aa) (X1 e h l j o i r p (a8 q) [a] a.s1) AC _) (beq a.tt h)=_;cases ha:beq a.tt h
    . rfl
    . unfold o4;simp only[h0,a8,ha];rw[a0 q [a] a.s1,(m a [] q 0).1]
 . unfold o4;simp only[h0];exact a1 ws [] 0
lemma Lb (e h i:ℕ) (r o m l:g9) (y:W J):Do e h i r o m l (a8 y)=o4 h (y6 e i AB r m) (y6 e i AC o l) (a8 y):=by
 set s:=y6 e i AB r m;set p:=y6 e i AC o l
 have j:∀ a c d f,
   (AA (motive:=fun _=>aa) (y8 e i r o m l a a.tt a.lo a.hi c (a8 d) [] f) (m8 m l a c (a8 d) [] f) (beq a.tt i)=m8 s p a c (a8 d) [] f) /\
   (AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) (D0 e h i r o m l a a.tt a.lo a.hi c (a8 d) [] f) (G9 e h i o l a a.tt a.lo a.hi c (a8 d) [] f) (ble a.tt h))
    (AA (motive:=fun _=>aa) (p4 h m l a c (a8 d) [] f) (r3 h l a c (a8 d) [] f) (ble a.tt h)) (beq a.tt i) =
    AA (motive:=fun _=>aa) (p4 h s p a c (a8 d) [] f) (r3 h p a c (a8 d) [] f) (ble a.tt h)):=by
  intro a c d f;cases z:beq a.tt i
  . have hd:=Cn e h i r o m l a c d [] f;have t:=P1 h a _ _ s p c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y6];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[p,y6];rw[z])
    exact ⟨hd.1.trans t.1,by rw[hd.2.1,hd.2.2,t.2.1,t.2.2]⟩
  . have t:=P1 h a m l s p c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,y6];rw[z]) (fun _ _ _ _ _ _ _=>by dsimp only[p,y6];rw[z])
    exact ⟨t.1,by rw[t.2.1,t.2.2]⟩
 have a1:∀ d c f,Eh e i r o m l (a8 d) c f=D3 s p (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g v=>intro c f;dsimp only[Eh,D3,a8] at v ⊢;rw[v,(j a c g f).1]
 have a0:∀ d c f,X0 e h i r o m l (a8 d) c f=z8 h s p (a8 d) c f:=by
  intro d;induction d with | nil=>intros;rfl | cons a g v=>intro c f;dsimp only[X0,z8,a8] at v ⊢;rw[v,(j a c g f).2]
 unfold Do;cases h0:beq h 0
 . cases y with
   | nil=>unfold o4;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (o4 h s p (a8 (a::q))) (AA (motive:=fun _=>aa) (X0 e h i r o m l (a8 q) [a] a.s1) AC _) (beq a.tt h)=_;cases ha:beq a.tt h
    . rfl
    . unfold o4;simp only[h0,a8,ha];rw[a0 q [a] a.s1,(j a [] q 0).1]
 . unfold o4;simp only[h0];exact a1 y [] 0
lemma Ka (y h p f v pz:ℕ) (e:ℕ->ℕ->ℕ->b6->aa) (ws:W J):Ci y h p f v pz e (a8 ws)=v8 v (fun a b _ _ s j c t l tt=>AA AB (O1 h p f pz e a b c t l tt) (beq (lor (lor s j) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ s j c t l tt=>AA AB (O2 y h p f pz e a b c t l tt) (beq (lor (lor s j) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (a8 ws):=by
 let dA:=O1 h p f pz e;let z:=O2 y h p f pz e;let fA:q5:=fun a b _ _ s j c t l tt=>AA AB (dA a b c t l tt) (beq (lor (lor s j) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:q5:=fun a b _ _ s j c t l tt=>AA AB (z a b c t l tt) (beq (lor (lor s j) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)
 have hF:∀ a c d m o i,P5 h dA z a a.tt a.lo a.hi c (a8 d) m i=A3 fA fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[P5,A3,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0)]
 have a3:∀ a c d m o i,Em h v z a a.tt a.lo a.hi c (a8 d) m i=E8 v fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[Em,E8,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),D5,Kg]
 have a0:∀ a c d m o i,Dn h z a a.tt a.lo a.hi c (a8 d) m i=E5 fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[Dn,E5,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),D5]
 have a4:∀ a c d m o i,El h v dA z a a.tt a.lo a.hi c (a8 d) m i=E7 v fA fO a c (a8 d) m o i:=by
  intro a c d;induction d with | nil=>intros;rfl | cons b g r=>intro m o i;dsimp only[El,E7,a8] at r ⊢;rw[r (b::m) (lor o b.s1) (lor i b.s0),a0]
 have a2:∀ d c o i,En h dA z (a8 d) c i=E9 fA fO (a8 d) c o i:=by
  intro d;induction d with | nil=>intros;rfl | cons a g r=>intro c o i;dsimp only[En,E9,a8] at r ⊢;rw[r (a::c) (lor o a.s1) (lor i a.s0),hF]
 have a1:∀ d c o i,X2 h v dA z (a8 d) c i=D4 v fA fO (a8 d) c o i:=by
  intro d;induction d with | nil=>intros;rfl | cons a g r=>intro c o i;dsimp only[X2,D4,a8] at r ⊢;rw[r (a::c) (lor o a.s1) (lor i a.s0),a4,a3]
 unfold Ci;cases h0:beq v 0
 . cases ws with
   | nil=>unfold v8;rw[h0];rfl
   | cons a q =>
    change AA (motive:=fun _=>aa) (v8 v fA fO (a8 (a::q))) (AA (motive:=fun _=>aa) (X2 h v dA z (a8 q) [a] a.s0) AC (P5 h dA z a a.tt a.lo a.hi [] (a8 q) [] 0)) (beq a.tt v)=_;cases ha:beq a.tt v
    . rfl
    . unfold v8;simp only[h0,a8,ha];rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . unfold v8;simp only[h0];exact a2 ws [] 0 0
lemma Ko (o p m j y v:ℕ) (e:aa) (g f:ℕ->ℕ->ℕ->b6->aa):∀ l i,J1 o p m j y v e g f (a8 l) i (b8 i)=AC<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=AC/\V3 o p m y v e g f a (d++i) (b8 (d++i)) (b8 c) (a8 c)=AC:=by
 intro l;induction l with
 | nil=>intro i;simp only[J1,a8,ac,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl z =>
  intro i;unfold J1 at z ⊢;dsimp only[a8];rw[D5,h6,ad,J9,z (a::i)];constructor
  . rintro (h1 | ⟨d,t,c,s,r,q⟩)
    . obtain ⟨r,q⟩:=Cs h1;exact ⟨[],a,tl,rfl,r,q⟩
    . exact ⟨d++[a],t,c,by simpa[az,ay] using s,r,by simpa[ay] using q⟩
  . rintro ⟨d,t,c,s,r,q⟩;rcases D6 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (gJ r q)
    . exact inr ⟨l3,t,c,c1,r,by simpa[ay] using q⟩
lemma Kr (d m f ls t:ℕ) (g:aa) (j i:ℕ->ℕ->ℕ->b6->aa) {ws e c:W J} {a:J} (h:ws=e.reverse++a::c):V3 d m f ls t g j i a e (b8 e) (b8 c) (a8 c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (b8 e) (b8 c)) a.a0
   let r:=e.reverse++c
   let v:J:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   D2 ls a.tt q&&beq (land p f) f&&w8 d q ws &&
   ((beq o m&&j q p (b8 (v::r)) (a8 (v::r))) ||
   (g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m &&
    i q (sub p a.c) (b8 (v::a::r)) (a8 (v::a::r))))):=by
 have hc:(ws.map J.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map J.tt).contains (xor d a.tt)||(c.map J.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map J.tt).contains (xor d a.tt)<;>cases (c.map J.tt).contains (xor d a.tt)<;>rfl
 unfold V3 w8;dsimp only;rw[Di,Bv,W5,hc];simp only[e5,BH,ch,List.map_nil,List.contains_nil,BV];cases D2 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map J.tt).contains (xor d a.tt)<;>cases (c.map J.tt).contains (xor d a.tt) <;>
 simp only[BC,ai,ak,aj,ag,ah]
 . -- only the all-pass case remains!
   have a0:lor a.s1 (e9 (e.reverse++c))=e9 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (b8 (e.reverse++c))=b8 (a::(e.reverse++c)):=rfl
   have s:lor (e8 (e.reverse++c)) (land a.s1 (e9 (e.reverse++c)))=e8 (a::(e.reverse++c)):=by
    rw[<- A4];change e8 _|||(a.s1&&&g2 _)=(a.s1&&&g2 _)|||e8 _;exact be _ _
   have hq:lor a.tt (j1 (e.reverse++c))=j1 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA AB c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[h6,a3];have a4:∀ (w:J) (l:W J),lor w.s0 (b8 l)=b8 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (b8 e) (b8 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (b8 e) (b8 c)) a.a0) a.s0) m<;>simp only[ai,BC,ak,BV,BW,bi,Bool.or_comm]<;>rfl
lemma C1 {d e c:W J}:lor (lor (e9 d) (e9 e)) (e9 c)=e9 (e5 d e c):=by simp only[e5,J3,A7,N3,i9,bd]
lemma C0 {d e c:W J}:lor (lor (b8 d) (b8 e)) (b8 c)=b8 (e5 d e c):=by simp only[e5,m2,A7,N3,i9,bd]
def l7 (pz:ℕ) (d:aa) (a b:J):ℕ :=
 if d then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))
def l9 (f e:ℕ) (d:aa) (a b:J) (ws:W J):aa :=
 if d then G5 f (g1 e d a b).tt ws else G1 (g1 e d a b).tt ws
lemma O7 (c t:aa):AA AB t c=(c&&t):=by cases c<;>rfl
lemma Vg (j i h g f e d c:aa) (p:j=f) (o:i=e) (m:h=d) (l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma B8 (w:J) (r:W J):b6.cons w (e9 r) (b8 r) (e8 r) (lor w.tt (j1 r)) (a8 r)=a8 (w::r):=rfl
lemma A5 (w:J) (r:W J):lor (e8 r) (land w.s1 (e9 r))=e8 (w::r):=Cp w r
lemma Ks (w x:J) (r:W J):lor (lor (e8 r) (land x.s1 (e9 r))) (land w.s1 (lor x.s1 (e9 r)))=e8 (w::x::r):=by change lor (lor (e8 r) (land x.s1 (e9 r))) (land w.s1 (e9 (x::r)))=_;rw[A5,A5]
lemma gF (w a b:J) (r:W J):lor (lor (lor (e8 r) (land b.s1 (e9 r))) (land a.s1 (lor b.s1 (e9 r)))) (land w.s1 (lor a.s1 (lor b.s1 (e9 r))))=e8 (w::a::b::r):=by change lor (lor (lor (e8 r) (land b.s1 (e9 r))) (land a.s1 (e9 (b::r)))) (land w.s1 (e9 (a::b::r)))=_;rw[A5,A5,A5]
lemma G8 {f d e c:W J} {a b:J} (h:f=d.reverse++a::(e.reverse++b::c)):(e5 d e c).length+2=f.length:=by rw[h];unfold e5;simp only[length_append,List.length_reverse,aN];omega
lemma D7 (c x:J) (r:W J):b6.cons c (lor x.s1 (e9 r)) (lor x.s0 (b8 r)) (lor (e8 r) (land x.s1 (e9 r))) (lor c.tt (lor x.tt (j1 r))) (b6.cons x (e9 r) (b8 r) (e8 r) (lor x.tt (j1 r)) (a8 r))=a8 (c::x::r):=by simp only[a8,A5];rfl
lemma Cl (c a b:J) (r:W J):b6.cons c (lor a.s1 (lor b.s1 (e9 r))) (lor a.s0 (lor b.s0 (b8 r))) (lor (lor (e8 r) (land b.s1 (e9 r))) (land a.s1 (lor b.s1 (e9 r)))) (lor c.tt (lor a.tt (lor b.tt (j1 r)))) (b6.cons a (lor b.s1 (e9 r)) (lor b.s0 (b8 r)) (lor (e8 r) (land b.s1 (e9 r))) (lor a.tt (lor b.tt (j1 r))) (b6.cons b (e9 r) (b8 r) (e8 r) (lor b.tt (j1 r)) (a8 r)))=a8 (c::a::b::r):=by have e:lor (e8 r) (land b.s1 (e9 r))=e8 (b::r):=A5 b r;have d:lor (e8 (b::r)) (land a.s1 (lor b.s1 (e9 r)))=e8 (a::b::r):=A5 a (b::r);simp only[e,d];rfl
lemma Ej (j e:ℕ) (d:aa) {ws f g c:W J} {a b:J} (s:ws=f.reverse++a::(g.reverse++b::c)) (k:J->ℕ->ℕ->ℕ->ℕ->b6->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo
   let m:=if d then lor a.hi b.hi else land a.hi b.hi
   let h:=xor i m;let l:=land i h;let r:=xor h l
   let t:=if d then lor a.tt b.tt else land a.tt b.tt
   AA (u8 t a b f g (a8 c) fun v y p q o=>p7 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o)
    (u9 j t a b f g (a8 c) fun v y p q o=>p8 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d) =
  (l9 j e d a b ws &&
   k (g1 e d a b) (e9 (e5 f g c)) (b8 (e5 f g c)) (e8 (e5 f g c)) (j1 (e5 f g c)) (a8 (e5 f g c))):=by
 cases d
 . simp only[l9,g1,p7,ac,↓reduceIte];rw[M7 _ s]
 . simp only[l9,g1,p8,↓reduceIte];rw[M8 _ _ s]
def O4 (g f h j d m pz:ℕ) (e:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d e a b;let i:=l7 pz e a b
 beq (lor (b8 r) nw.s0) j&&beq (land i d) d&&l9 g d e a b ws &&
 f7 g f h j d (m+2) AB nw.tt i (nw::r)
def V9 (h e f i d m sz pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let g:=l7 pz j a b;let b0:=lor (b8 r) nw.s0;let fr:=l9 h d j a b ws
 beq (land g d) d &&
 ((beq b0 i&&fr&&f7 h e f i d (m+2) AB nw.tt g (nw::r)) ||
  (beq (lor b0 a.s0) i&&beq (land (sub g a.c) d) d&&fr&&f7 h e f i d (m+2) AB nw.tt (sub g a.c) (nw::a::r)) ||
  (beq (lor b0 b.s0) i&&beq (land (sub g b.c) d) d&&fr&&f7 h e f i d (m+2) AB nw.tt (sub g b.c) (nw::b::r)) ||
  (ble (succ sz) (succ (succ (succ m)))&&beq (land (sub (sub g a.c) b.c) d) d&&fr&&f7 h e f i d (m+2) AB nw.tt (sub (sub g a.c) b.c) (nw::a::b::r)))
def F8 (h g i e d m pz:ℕ) (f:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d f a b;let j:=l7 pz f a b;let o1:=e9 r
 beq (lor o1 nw.s1) e&&beq (land j d) d&&(beq (lor o1 nw.s0) e||beq (lor o1 nw.a0) e) &&
 j8 e (nw::r)&&l9 h d f a b ws&&f7 h g i e d (m+2) AC nw.tt j (nw::r)
def F9 (h e g f d m pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let i:=l7 pz j a b;let o1:=e9 r;let b0:=lor (b8 r) nw.s0;let fr:=l9 h d j a b ws
 beq (land i d) d &&
 ((beq (lor o1 nw.s1) f&&(beq (lor o1 nw.s0) f||beq (lor o1 nw.a0) f)&&j8 f (nw::r)&&fr&&f7 h e g f d (m+2) AC nw.tt i (nw::r)) ||
  (beq (lor b0 a.s0) f&&beq (land (sub i a.c) d) d&&fr&&f7 h e g f d (m+2) AC nw.tt (sub i a.c) (nw::a::r)) ||
  (beq (lor b0 b.s0) f&&beq (land (sub i b.c) d) d&&fr&&f7 h e g f d (m+2) AC nw.tt (sub i b.c) (nw::b::r)))
def v4 (g f h j d m pz:ℕ) (e:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d e a b;let i:=l7 pz e a b
 beq (lor (e9 r) nw.s1) j&&beq (land i d) d&&l9 g d e a b ws &&
 f7 g f h j d (m+2) AC nw.tt i (nw::r)
def p5 (i f g e d m pz:ℕ) (j k:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d k a b;let h:=l7 pz k a b;let o1:=e9 r;let b1:=lor o1 nw.s1;let fr:=l9 i d k a b ws
 beq (land h d) d &&
 ((beq b1 e&&fr&&f7 i f g e d (m+2) AC nw.tt h (nw::r)) ||
  (beq (lor b1 a.s1) e&&beq (land (sub h a.c) d) d&&y7 e o1 nw.s0 nw.a0 a.s0 a.a0&&j8 e (nw::a::r)&&fr&&f7 i f g e d (m+2) AC nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (lor b1 b.s1) e&&beq (land (sub h b.c) d) d&&y7 e o1 nw.s0 nw.a0 b.s0 b.a0&&j8 e (nw::b::r)&&fr&&f7 i f g e d (m+2) AC nw.tt (sub h b.c) (nw::b::r)) ||
  (j&&beq (land (sub (sub h a.c) b.c) d) d&&beq (lor e nw.s0) e&&fr&&f7 i f g e d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)))
def W6 (g e f i d m sz pz:ℕ) (j:aa) (a b:J) (ws r:W J):aa :=
 let nw:=g1 d j a b;let h:=l7 pz j a b;let b1:=lor (e9 r) nw.s1;let fr:=l9 g d j a b ws
 beq (land h d) d &&
 ((beq b1 i&&fr&&f7 g e f i d (m+2) AC nw.tt h (nw::r)) ||
  (beq (lor b1 a.s1) i&&beq (land (sub h a.c) d) d&&fr&&f7 g e f i d (m+2) AC nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (lor b1 b.s1) i&&beq (land (sub h b.c) d) d&&fr&&f7 g e f i d (m+2) AC nw.tt (sub h b.c) (nw::b::r)) ||
  (beq (land (sub (sub h a.c) b.c) d) d&&fr &&
   (if beq (succ (succ sz)) (succ (succ (succ m))) then j8 i (nw::a::b::r)&&f7 g e f i d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)
   else f7 g e f i d (m+2) AC nw.tt (sub (sub h a.c) b.c) (nw::a::b::r))))
lemma U5 (l f j g c m s:ℕ) (d:aa) {t h i e:W J} {a b:J} (hsz:t.length=m+4) (o:t=h.reverse++a::(i.reverse++b::e)):AA AB ((if d then O2 l g c (shiftRight c 5) s (g8 l f j g c m).fTight else O1 g c (shiftRight c 5) s (g8 l f j g c m).fTight) a b h i (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (b8 h) (b8 i)) (b8 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=O4 l f j g c m s d a b t (e5 h i e):=by
 have p:(g1 c d a b::e5 h i e).length=m+3:=by have:=G8 o;simp;omega
 have q:=(B6 l f j g c m (g1 c d a b).tt (l7 s d a b) (g1 c d a b::e5 h i e) p).1;cases d
 . simp only[O4,l9,l7,g1,O1,ac,↓reduceIte] at q ⊢;rw[C0];cases v:beq (lor (b8 (e5 h i e)) _) g;simp;cases beq (land _ c) c;simp;rw[M7 _ o];dsimp only[p7,Nat.add];have r:b8 (g1 c AB a b::e5 h i e)=g:=(be _ _).trans (beq_eq.mp v);simp only[g1,ac,↓reduceIte] at r;rw[r] at q;rw[B8,q];simp
 . simp only[O4,l9,l7,g1,O2,↓reduceIte] at q ⊢;rw[C0];cases v:beq (lor (b8 (e5 h i e)) _) g;simp;cases beq (land _ c) c;simp;rw[M8 _ _ o];dsimp only[p8,Nat.add];have r:b8 (g1 c AC a b::e5 h i e)=g:=(be _ _).trans (beq_eq.mp v);simp only[g1,↓reduceIte] at r;rw[r] at q;rw[B8,q];simp
lemma x8 (j h i l c m q:ℕ) (d:aa) {v f g e:W J} {a b:J} (hsz:v.length=m+2) (o:v=f.reverse++a::(g.reverse++b::e)):AA AB ((if d then Ed j c (shiftRight c 5) q (g8 j h i l c m).fD1 else Dr c (shiftRight c 5) q (g8 j h i l c m).fD1) a b (lor (e9 f) (e9 g)) (e9 e) f g (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (e9 f) (e9 g)) (e9 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=v4 j h i l c m q d a b v (e5 f g e):=by
 have p:(g1 c d a b::e5 f g e).length=m+1:=by have:=G8 o;simp;omega
 have s:=A5 (g1 c d a b) (e5 f g e);have t:lor (g1 c d a b).s0 (b8 (e5 f g e))=b8 (g1 c d a b::e5 f g e):=rfl;have r:=U9 j h i l c m (g1 c d a b).tt (l7 q d a b) (g1 c d a b::e5 f g e) p;cases d
 . simp only[v4,l9,l7,g1,Dr,ac,↓reduceIte] at s t r ⊢;rw[C1];cases beq (lor (e9 (e5 f g e)) _) l;simp;cases beq (land _ c) c;simp;rw[M7 _ o];dsimp only[p7,Nat.add];rw[s,t,B8,r];simp
 . simp only[v4,l9,l7,g1,Ed,↓reduceIte] at s t r ⊢;rw[C1];cases beq (lor (e9 (e5 f g e)) _) l;simp;cases beq (land _ c) c;simp;rw[M8 _ _ o];dsimp only[p8,Nat.add];rw[s,t,B8,r];simp
lemma q2 (h d f e c m pz:ℕ) (g i:aa) {ws o p j:W J} {a b:J} (hsz:ws.length=m+2) (a3:ws=o.reverse++a::(p.reverse++b::j)) (c2:g=AC->b8 ws=e):(if i then U6 h e c (shiftRight c 5) pz g (g8 h d f e c m).fTight (g8 h d f e c m).fD0 (g8 h d f e c m).fD1 else U4 e c (shiftRight c 5) pz g (g8 h d f e c m).fTight (g8 h d f e c m).fD0 (g8 h d f e c m).fD1) a b (lor (e9 o) (e9 p)) (e9 j) o p (a8 j) (if i then lor a.tt b.tt else land a.tt b.tt)=p5 h d f e c m pz g i a b ws (e5 o p j):=by
 have hrl:=G8 a3;set w:=g1 c i a b;set r:=e5 o p j;set l:=l7 pz i a b;have d1:(w::r).length=m+1:=by simp;omega
 have c0:∀ k:J,(w::k::r).length=m+2:=fun _=>by simp;omega
 have d0:(w::a::b::r).length=m+3:=by simp;omega
 have a4:g=AC->beq (lor e w.s0) e=AC->b8 (w::a::b::r)=e:=fun c1 hb=>by
  rw[m2,By,<- a3,c2 c1];exact beq_eq.mp hb
 have a1:=Jm e w a o p j;have a0:=Jm e w b o p j;have b0:=A5 w r;have b2:lor w.s0 (b8 r)=b8 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (b8 r))=b8 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (b8 r))=b8 (w::b::r):=rfl;have z:=U9 h d f e c m w.tt l (w::r) d1;have y:=N7 h d f e c m w.tt (sub l a.c) (w::a::r) (c0 a);have v:=N7 h d f e c m w.tt (sub l b.c) (w::b::r) (c0 b);have a2:=B8 w r;have s:=D7 w a r;have q:=D7 w b r;have t:=Cl w a b r
 have b1:(g&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor e w.s0) e&&(l9 h c i a b ws&&(g8 h d f e c m).fTight w.tt (sub (sub l a.c) b.c) e (a8 (w::a::b::r)))))) =
   (g&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor e w.s0) e&&l9 h c i a b ws&&f7 h d f e c (m+2) AC w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by
  cases c1:g;simp;cases c3:beq (lor e w.s0) e;simp
  have hf:=(B6 h d f e c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) d0).2;rw[a4 c1 c3] at hf;rw[hf];ac_rfl
 cases i
 . simp only[w,r,l,p5,l9,l7,g1,U4,Cz,Kx,ac,↓reduceIte] at a1 a0 b0 b2 b4 b3 z y v a2 s q t b1 ⊢;rw[C1];cases beq (land (sub pz _) c) c;simp;simp only[ai,h6,O7,M7 _ a3,p7,a2,s,q,t,a1,a0,b0,b2,b4,b3,z,y,v];exact Vg _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b1
 . simp only[w,r,l,p5,l9,l7,g1,U6,Db,La,↓reduceIte] at a1 a0 b0 b2 b4 b3 z y v a2 s q t b1 ⊢;rw[C1];cases beq (land (sub pz _) c) c;simp;simp only[ai,h6,O7,M8 _ _ a3,p8,a2,s,q,t,a1,a0,b0,b2,b4,b3,z,y,v];exact Vg _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b1
lemma T9 (l f i j c m t:ℕ) (d:aa) {y g h e:W J} {a b:J} (hsz:y.length=m+3) (r:y=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then Ec l j c (shiftRight c 5) t (g8 l f i j c m).fD0 else Dq j c (shiftRight c 5) t (g8 l f i j c m).fD0) a b (lor (e9 g) (e9 h)) (e9 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (e9 g) (e9 h)) (e9 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=F8 l f i j c m t d a b y (e5 g h e):=by
 have s:(g1 c d a b::e5 g h e).length=m+2:=by have:=G8 r;simp;omega
 have q:=Jl j (g1 c d a b) g h e;have v:lor (g1 c d a b).s0 (b8 (e5 g h e))=b8 (g1 c d a b::e5 g h e):=rfl;have p:=B8 (g1 c d a b) (e5 g h e);have o:=N7 l f i j c m (g1 c d a b).tt (l7 t d a b) (g1 c d a b::e5 g h e) s;cases d
 . simp only[F8,l9,l7,g1,Dq,ac,↓reduceIte] at q v p o ⊢;rw[C1,q,M7 _ r];simp only[p7,v,p,o,h6,O7];ac_rfl
 . simp only[F8,l9,l7,g1,Ec,↓reduceIte] at q v p o ⊢;rw[C1,q,M8 _ _ r];simp only[p8,v,p,o,h6,O7];ac_rfl
lemma U0 (g e f d c m pz:ℕ) (h:aa) {ws j l i:W J} {a b:J} (hsz:ws.length=m+3) (b1:ws=j.reverse++a::(l.reverse++b::i)):(let p0:=l7 pz h a b;let lo:=if h then lor a.lo b.lo else land a.lo b.lo;let hi:=if h then lor a.hi b.hi else land a.hi b.hi
   let z:=xor lo hi;let s0:=land lo z;let b0:=lor (lor (lor (b8 j) (b8 l)) (b8 i)) s0;let tt:=if h then lor a.tt b.tt else land a.tt b.tt
   let mk (a0:ℕ) (k:J->ℕ->ℕ->ℕ->ℕ->b6->aa):=AA (u8 tt a b j l (a8 i) fun p s v q y=>p7 (shiftRight c 5) tt lo hi s0 z a0 a b fun o=>k o p s v q y) (u9 g tt a b j l (a8 i) fun p s v q y=>p8 (shiftRight c 5) tt lo hi s0 z a0 a b fun o=>k o p s v q y) h
   AA AB (AA (AA (AA AB
    (let pb:=sub p0 b.c;AA AB (mk (xor z s0) fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun pb _=>(g8 g e f d c m).fTight o.tt pb d (.cons o (lor b.s1 p) (lor b.s0 s) (lor v (land b.s1 p)) (lor o.tt (lor b.tt q)) (.cons b p s v (lor b.tt q) y))) (add pb 1)) (beq (land pb c) c)) (beq (lor b0 b.s0) d))
    AC (AA AB (let pa:=sub p0 a.c;AA AB (mk (xor z s0) fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun pa _=>(g8 g e f d c m).fTight o.tt pa d (.cons o (lor a.s1 p) (lor a.s0 s) (lor v (land a.s1 p)) (lor o.tt (lor a.tt q)) (.cons a p s v (lor a.tt q) y))) (add pa 1)) (beq (land pa c) c)) (beq (lor b0 a.s0) d)))
    AC (let o1:=lor (lor (e9 j) (e9 l)) (e9 i);AA AB (let a0:=xor z s0;AA AB (AA AB (mk a0 fun o p s v q y=>AD (motive:=fun _=>aa) AB (fun p0 _=>(g8 g e f d c m).fD0 o.tt p0 (lor o.s0 s) (.cons o p s v (lor o.tt q) y)) (add p0 1)) (I1 d s0 z a0 j l (a8 i))) (AA (beq (lor o1 a0) d) AC (beq (lor o1 s0) d))) (beq (lor o1 z) d))) (beq (land p0 c) c)) =
  F9 g e f d c m pz h a b ws (e5 j l i):=by
 have hrl:=G8 b1;set w:=g1 c h a b;set r:=e5 j l i;set t:=l7 pz h a b;set fr:=l9 g c h a b ws
 have b4:∀ (x:J) (px:ℕ),AA AB (AA AB (fr&&(g8 g e f d c m).fTight w.tt px d (a8 (w::x::r))) (beq (land px c) c)) (beq (lor (lor (b8 r) w.s0) x.s0) d) =
   (beq (lor (lor (b8 r) w.s0) x.s0) d&&beq (land px c) c&&fr&&f7 g e f d c (m+2) AC w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (lor (lor (b8 r) w.s0) x.s0) d;simp;cases beq (land px c) c;simp
  have hm:b8 (w::x::r)=d:=by rw[<- beq_eq.mp hb];change _|||(x.s0|||b8 _)=(b8 _|||_)|||x.s0;rw[be x.s0 (b8 _),<- bd,be _ (b8 _)]
  have hf:=(B6 g e f d c m w.tt px (w::x::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];simp
 dsimp only[F9];rw[C1,C0];cases beq (land t c) c;simp;have c0:=Jl d w j l i;have h0:lor w.s0 (b8 r)=b8 (w::r):=rfl;have a4:=B8 w r;have a2:=D7 w a r;have a1:=D7 w b r;have b3:=b4 a (sub t a.c);have b2:=b4 b (sub t b.c);have a3:=N7 g e f d c m w.tt t (w::r) (by simp;omega);simp only[ai,h6,Ej g c h b1];dsimp only[w,r,t,fr,g1] at c0 h0 a4 a2 a1 b3 b2 a3 ⊢;simp only[a4,a2,a1];rw[h0,b3,b2,c0,a3];simp only[O7];ac_rfl
lemma U7 (g d f e c m l pz:ℕ) (h:aa) {ws a1 a2 p:W J} {a b:J} (hsz:ws.length=l) (hle:l<=m+3) (d0:ws=a1.reverse++a::(a2.reverse++b::p)):(let k1:=beq l (succ (succ (succ m)));let k2:=beq (succ l) (succ (succ (succ m)))
   let p0:=l7 pz h a b;let lo:=if h then lor a.lo b.lo else land a.lo b.lo;let hi:=if h then lor a.hi b.hi else land a.hi b.hi
   let s1:=xor lo hi;let s0:=land lo s1;let b0:=lor (lor (lor (b8 a1) (b8 a2)) (b8 p)) s0;let tt:=if h then lor a.tt b.tt else land a.tt b.tt
   let mk (k:J->ℕ->ℕ->ℕ->ℕ->b6->aa):=let a0:=xor s1 s0;AA (u8 tt a b a1 a2 (a8 p) fun o s t q z=>p7 (shiftRight c 5) tt lo hi s0 s1 a0 a b fun i=>k i o s t q z) (u9 g tt a b a1 a2 (a8 p) fun o s t q z=>p8 (shiftRight c 5) tt lo hi s0 s1 a0 a b fun i=>k i o s t q z) h
   let r5:=g8 g d f e c m
   AA AB (AA (AA (AA (AA AB
    (let j:=sub (sub p0 a.c) b.c;AA AB (mk fun i o s t q z=>let a3:=lor b.s1 o;let c1:=lor b.s0 s;let c2:=lor t (land b.s1 o);let bq:=lor b.tt q;let e2:=lor a.s1 a3;let a4:=lor a.s0 c1;let e3:=lor c2 (land a.s1 a3);let aq:=lor a.tt bq;AD (motive:=fun _=>aa) AB (fun j _=>AA (r5.fMono i.tt j (succ l) (lor i.s0 a4) (.cons i e2 a4 e3 (lor i.tt aq) (.cons a a3 c1 c2 aq (.cons b o s t bq z)))) (r5.fTight i.tt j (lor i.s0 a4) (.cons i e2 a4 e3 (lor i.tt aq) (.cons a a3 c1 c2 aq (.cons b o s t bq z)))) k2) (add j 1)) (beq (land j c) c)) (ble (succ l) (succ (succ (succ m)))))
    AC (AA AB (let pb:=sub p0 b.c;AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun pb _=>AA (r5.fMono i.tt pb l e (.cons i (lor b.s1 o) (lor b.s0 s) (lor t (land b.s1 o)) (lor i.tt (lor b.tt q)) (.cons b o s t (lor b.tt q) z))) (r5.fTight i.tt pb e (.cons i (lor b.s1 o) (lor b.s0 s) (lor t (land b.s1 o)) (lor i.tt (lor b.tt q)) (.cons b o s t (lor b.tt q) z))) k1) (add pb 1)) (beq (land pb c) c)) (beq (lor b0 b.s0) e)))
    AC (AA AB (let pa:=sub p0 a.c;AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun pa _=>AA (r5.fMono i.tt pa l e (.cons i (lor a.s1 o) (lor a.s0 s) (lor t (land a.s1 o)) (lor i.tt (lor a.tt q)) (.cons a o s t (lor a.tt q) z))) (r5.fTight i.tt pa e (.cons i (lor a.s1 o) (lor a.s0 s) (lor t (land a.s1 o)) (lor i.tt (lor a.tt q)) (.cons a o s t (lor a.tt q) z))) k1) (add pa 1)) (beq (land pa c) c)) (beq (lor b0 a.s0) e)))
    AC (AA AB (mk fun i o s t q z=>AD (motive:=fun _=>aa) AB (fun p0 _=>r5.fMono i.tt p0 (sub l 1) e (.cons i o s t (lor i.tt q) z)) (add p0 1)) (beq b0 e))) (beq (land p0 c) c)) =
  V9 g d f e c m l pz h a b ws (e5 a1 a2 p):=by
 have hrl:=G8 d0;set w:=g1 c h a b;set r:=e5 a1 a2 p;set v:=l7 pz h a b;set fr:=l9 g c h a b ws;have h1:(w::r).length=sub l 1:=by change _=l - 1;simp;omega
 have e0:∀ x:J,(w::x::r).length=l:=fun _=>by simp;omega
 have d3:(w::a::b::r).length=succ l:=by simp;omega
 have hD:AA AB (fr&&(g8 g d f e c m).fMono w.tt v (sub l 1) e (a8 (w::r))) (beq (lor (b8 r) w.s0) e) =
   (beq (lor (b8 r) w.s0) e&&fr&&f7 g d f e c (m+2) AB w.tt v (w::r)):=by
  cases hb:beq (lor (b8 r) w.s0) e;simp
  have hm:b8 (w::r)=e:=(be _ _).trans (beq_eq.mp hb);have hf:=B7 g d f e c m w.tt v (w::r) (by simp;omega);rw[hm,h1] at hf;rw[hf];simp
 have e1:∀ (x:J) (px:ℕ),AA AB (AA AB (fr&&AA ((g8 g d f e c m).fMono w.tt px l e (a8 (w::x::r))) ((g8 g d f e c m).fTight w.tt px e (a8 (w::x::r))) (beq l (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (b8 r) w.s0) x.s0) e) =
   (beq (lor (lor (b8 r) w.s0) x.s0) e&&beq (land px c) c&&fr&&f7 g d f e c (m+2) AB w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (lor (lor (b8 r) w.s0) x.s0) e;simp;cases beq (land px c) c;simp
  have hm:b8 (w::x::r)=e:=by rw[<- beq_eq.mp hb];change _|||(x.s0|||b8 _)=(b8 _|||_)|||x.s0;rw[be x.s0 (b8 _),<- bd,be _ (b8 _)]
  cases y:beq l (succ (succ (succ m)))
  . have e4:l≠m+3:=fun he=>by rw[beq_eq.mpr he] at y;cases y
    have hf:=B7 g d f e c m w.tt px (w::x::r) (by simp;omega);rw[hm,e0 x] at hf;rw[hf];simp
  . have f0:=beq_eq.mp y;have hf:=(B6 g d f e c m w.tt px (w::x::r) (by simp;omega)).1;rw[hm] at hf;rw[hf];simp
 have h0:∀ j,AA AB (AA AB (fr&&AA ((g8 g d f e c m).fMono w.tt j (succ l) (b8 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 g d f e c m).fTight w.tt j (b8 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ l) (succ (succ (succ m))))) (beq (land j c) c)) (ble (succ l) (succ (succ (succ m)))) =
   (ble (succ l) (succ (succ (succ m)))&&beq (land j c) c&&fr&&f7 g d f e c (m+2) AB w.tt j (w::a::b::r)):=fun j=>by
  cases g0:ble (succ l) (succ (succ (succ m)));simp;cases beq (land j c) c;simp;have h2:succ l<=m+3:=ble_eq.mp g0
  cases y:beq (succ l) (succ (succ (succ m)))
  . have e4:succ l≠m+3:=fun he=>by rw[beq_eq.mpr he] at y;cases y
    have hf:=B7 g d f e c m w.tt j (w::a::b::r) (by simp;omega);rw[d3] at hf;rw[hf];simp
  . have f0:=beq_eq.mp y;rw[(B6 g d f e c m _ _ _ (by simp;omega)).1];simp
 dsimp only[V9];rw[C0];cases beq (land v c) c;simp;simp only[ai,h6,Ej g c h d0];have d2:=e1 a (sub v a.c);have d1:=e1 b (sub v b.c);have b4:=h0 (sub (sub v a.c) b.c);have c3:=B8 w r;have b2:=D7 w a r;have b1:=D7 w b r;have b3:=Cl w a b r;have c0:lor w.s0 (lor a.s0 (lor b.s0 (b8 r)))=b8 (w::a::b::r):=rfl;dsimp only[w,r,v,fr,g1] at hD d2 d1 b4 c3 b2 b1 b3 c0 ⊢;simp only[c3,b2,b1,b3,c0];rw[hD,d2,d1,b4];ac_rfl
lemma V5 (f d e g c m j pz:ℕ) (h:aa) {ws p q o:W J} {a b:J} (hsz:ws.length=j) (hlt:succ j < m+3) (b0:ws=p.reverse++a::(q.reverse++b::o)):(let p0:=l7 pz h a b;let r5:=g8 f d e g c m
   AA AB (W8 f g c (shiftRight c 5) j (beq (succ (succ j)) (succ (succ (succ m)))) (beq (succ (succ (succ j))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 h a b (lor (e9 p) (e9 q)) (e9 o) p q (a8 o) (if h then lor a.tt b.tt else land a.tt b.tt) p0 (if h then lor a.lo b.lo else land a.lo b.lo) (if h then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c)) =
  W6 f d e g c m j pz h a b ws (e5 p q o):=by
 have hrl:=G8 b0;set w:=g1 c h a b;set r:=e5 p q o;set l:=l7 pz h a b;set fr:=l9 f c h a b ws;have e0:(w::r).length=sub j 1:=by change _=j - 1;simp;omega
 have c2:∀ x:J,(w::x::r).length=j:=fun _=>by simp;omega
 have c1:(w::a::b::r).length=succ j:=by simp;omega
 have hD:AA AB (fr&&(g8 f d e g c m).fD2 w.tt l (sub j 1) (b8 (w::r)) (a8 (w::r))) (beq (lor (e9 r) w.s1) g) =
   (beq (lor (e9 r) w.s1) g&&fr&&f7 f d e g c (m+2) AC w.tt l (w::r)):=by
  have z:=Cu f d e g c m w.tt l (w::r) (by simp;omega);rw[e0] at z;rw[z];cases beq (lor (e9 r) w.s1) g<;>simp
 have c3:∀ (x:J) (s:ℕ),AA AB (AA AB (fr&&AA ((g8 f d e g c m).fD2 w.tt s j (b8 (w::x::r)) (a8 (w::x::r))) ((g8 f d e g c m).fD1 w.tt s (b8 (w::x::r)) (e8 (w::x::r)) (a8 (w::x::r))) (beq (succ (succ j)) (succ (succ (succ m))))) (beq (land s c) c)) (beq (lor (lor (e9 r) w.s1) x.s1) g) =
   (beq (lor (lor (e9 r) w.s1) x.s1) g&&beq (land s c) c&&fr&&f7 f d e g c (m+2) AC w.tt s (w::x::r)):=fun x s=>by
  cases hc:beq (succ (succ j)) (succ (succ (succ m)))
  . have hne:succ (succ j)≠m+3:=fun he=>by rw[beq_eq.mpr he] at hc;cases hc
    have z:=Cu f d e g c m w.tt s (w::x::r) (by simp;omega);rw[c2 x] at z;rw[z];cases beq (lor (lor (e9 r) w.s1) x.s1) g<;>cases beq (land s c) c<;>simp
  . have b1:=beq_eq.mp hc;rw[U9 f d e g c m _ _ _ (by simp;omega)];cases beq (lor (lor (e9 r) w.s1) x.s1) g<;>cases beq (land s c) c<;>simp
 have d3:∀ i,AA AB (fr&&AA (AA ((g8 f d e g c m).fD2 w.tt i (succ j) (b8 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 f d e g c m).fD1 w.tt i (b8 (w::a::b::r)) (e8 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ (succ (succ j))) (succ (succ (succ m))))) (AA AB ((g8 f d e g c m).fD0 w.tt i (b8 (w::a::b::r)) (a8 (w::a::b::r))) (O0 g (a8 (w::a::b::r)))) (beq (succ (succ j)) (succ (succ (succ m))))) (beq (land i c) c) =
   (beq (land i c) c&&fr&&(if beq (succ (succ j)) (succ (succ (succ m))) then j8 g (w::a::b::r)&&f7 f d e g c (m+2) AC w.tt i (w::a::b::r) else f7 f d e g c (m+2) AC w.tt i (w::a::b::r))):=fun i=>by
  cases hc:beq (succ (succ j)) (succ (succ (succ m)))
  . have e2:succ (succ j)≠m+3:=fun he=>by rw[beq_eq.mpr he] at hc;cases hc
    simp only[ac,↓reduceIte];cases a3:beq (succ (succ (succ j))) (succ (succ (succ m)))
    . have e1:succ (succ (succ j))≠m+3:=fun he=>by rw[beq_eq.mpr he] at a3;cases a3
      have z:=Cu f d e g c m w.tt i (w::a::b::r) (by simp;omega);rw[c1] at z;rw[z];cases beq (land i c) c<;>simp
    . have b1:=beq_eq.mp a3;rw[U9 f d e g c m _ _ _ (by simp;omega)];cases beq (land i c) c<;>simp
  . have b1:=beq_eq.mp hc;simp only[↓reduceIte];rw[fW,N7 f d e g c m _ _ _ (by simp;omega)];cases beq (land i c) c<;>cases j8 g _<;>simp
 dsimp only[W6,W8];rw[C1];cases beq (land l c) c;simp;simp only[ai,h6,Ej f c h b0];have c0:=c3 a (sub l a.c);have b4:=c3 b (sub l b.c);have a1:=d3 (sub (sub l a.c) b.c);have a4:=B8 w r;have v:=D7 w a r;have t:=D7 w b r;have y:=Cl w a b r;have d0:lor w.s0 (b8 r)=b8 (w::r):=rfl;have d2:lor w.s0 (lor a.s0 (b8 r))=b8 (w::a::r):=rfl;have d1:lor w.s0 (lor b.s0 (b8 r))=b8 (w::b::r):=rfl;have a2:lor w.s0 (lor a.s0 (lor b.s0 (b8 r)))=b8 (w::a::b::r):=rfl;have b3:=Ks w a r;have b2:=Ks w b r;have a0:=gF w a b r;dsimp only[w,r,l,fr,g1] at hD c0 b4 a1 a4 v t y d0 d2 d1 a2 b3 b2 a0 ⊢;simp only[a4,v,t,y,d0,d2,d1,a2,b3,b2,a0];rw[hD,c0,b4,a1];ac_rfl
lemma hM (d:aa) {e f c:W J}:lor (lor (d5 d e) (d5 d f)) (d5 d c)=d5 d (e5 e f c):=by
 cases d;rw[<- m2,<- m2,<- m2,<- m2];exact C0
 rw[<- J3,<- J3,<- J3,<- J3];exact C1
lemma F5 (t m j:ℕ) (d:aa) (f p ls pz:ℕ) (ws v y s:W J) (a b:J) (q:aa) (P:i1->aa):(p3 t m j d f p ls pz ws a b (f9 d a) (f9 d b) (lor (d5 d v) (d5 d y)) (e5 v y s) s q).any P=AC<->let w:=g1 j q a b;let o:=l7 pz q a b;let r:=e5 v y s
  let z:=d5 d r;let bD:=lor z (f9 d w)
  m7 ls a.tt b.tt w.tt=AC/\beq (land o j) j=AC/\l9 t j q a b ws=AC /\
  ((ble (sub p 1) f=AC/\beq bD m=AC/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=AC /\
    (if d&&beq p f then j8 m (w::r)=AC/\P ⟨w.tt,o,w::r⟩=AC else P ⟨w.tt,o,w::r⟩=AC)) \/
   (ble p f=AC/\beq (land (sub o a.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d a)) m)=AC /\
    (!(d&&beq (succ p) f)||y7 m z w.s0 w.a0 a.s0 a.a0)=AC /\
    (if d&&beq p f then beq (d5 AB (w::a::r)) m=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC
     else if d&&beq (succ p) f then j8 m (w::a::r)=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC
     else P ⟨w.tt,sub o a.c,w::a::r⟩=AC)) \/
   (ble p f=AC/\beq (land (sub o b.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d b)) m)=AC /\
    (!(d&&beq (succ p) f)||y7 m z w.s0 w.a0 b.s0 b.a0)=AC /\
    (if d&&beq p f then beq (d5 AB (w::b::r)) m=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC
     else if d&&beq (succ p) f then j8 m (w::b::r)=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC
     else P ⟨w.tt,sub o b.c,w::b::r⟩=AC)) \/
   (ble (succ p) f=AC/\beq (land (sub (sub o a.c) b.c) j) j=AC /\
    (if d&&beq (succ p) f then beq (d5 AB (w::a::b::r)) m=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC
     else if d&&beq (succ (succ p)) f then j8 m (w::a::b::r)=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC
     else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC))):=by
 dsimp only;unfold p3;have h1:∀ (c:aa) (l:W i1),(if !c then [] else l).any P=AC<->c=AC/\l.any P=AC:=fun c l=>by cases c<;>simp
 have h2:∀ (c e g:aa) (i h:ℕ) (l:W J),(if c then A9 m e g i h l else []).any P=AC <->
   c=AC/\(if e then beq (d5 AB l) m=AC/\P ⟨i,h,l⟩=AC else if g then j8 m l=AC/\P ⟨i,h,l⟩=AC else P ⟨i,h,l⟩=AC):=fun c e g i h l=>by
  cases c<;>cases e<;>cases g<;>simp[hE]
 cases q<;>(
  simp only[g1,l7,l9,ac,↓reduceIte,h1,any_append,ad,h2,hM];cases d<;>simp only[f9,ac,↓reduceIte,BC,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Js (h d f o c m q p:ℕ) {i j l e:W J} {a b:J} (g:aa) (r:i.length=m+4):(m7 q a.tt b.tt (g1 c g a b).tt=AC/\O4 h d f o c m p g a b i (e5 j l e)=AC)<->(p3 h o c AB (succ (succ (succ m))) i.length q p i a b (f9 AB a) (f9 AB b) (lor (d5 AB j) (d5 AB l)) (e5 j l e) e g).any (fun s=>f7 h d f o c (m+2) AB s.ls s.pz s.ws)=AC:=by
 rw[F5];dsimp only
 simp only[O4,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),C7 (by omega:succ (succ (succ m)) < i.length),C7 (by omega:succ (succ (succ m)) < succ i.length),
  f9,m2,ac,↓reduceIte,BC,ah,aj,true_and,false_and,or_false,af]
 tauto
lemma Jy (h d f l c m r q:ℕ) {o i j e:W J} {a b:J} (g:aa) (p:o.length<=m+3):(m7 r a.tt b.tt (g1 c g a b).tt=AC/\V9 h d f l c m o.length q g a b o (e5 i j e)=AC)<->(p3 h l c AB (succ (succ (succ m))) o.length r q o a b (f9 AB a) (f9 AB b) (lor (d5 AB i) (d5 AB j)) (e5 i j e) e g).any (fun s=>f7 h d f l c (m+2) AB s.ls s.pz s.ws)=AC:=by
 rw[F5];dsimp only
 simp only[V9,O6 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,
  f9,m2,ac,↓reduceIte,BC,ah,aj,ak,true_and,af,ad]
 tauto
lemma Kh (i d g o c m q p:ℕ) {e j l f:W J} {a b:J} (h:aa) (r:succ e.length < m+3):(m7 q a.tt b.tt (g1 c h a b).tt=AC/\W6 i d g o c m e.length p h a b e (e5 j l f)=AC)<->(p3 i o c AC (succ (succ (succ m))) e.length q p e a b (f9 AC a) (f9 AC b) (lor (d5 AC j) (d5 AC l)) (e5 j l f) f h).any (fun s=>f7 i d g o c (m+2) AC s.ls s.pz s.ws)=AC:=by
 rw[F5];dsimp only
 simp only[W6,O6 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),
  n6 (by omega:e.length≠succ (succ (succ m))),n6 (by omega:succ e.length≠succ (succ (succ m))),
  f9,J3,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad]
 cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma Jo (j l i e r t s:ℕ) (q:W J) (P:i1->aa):∀ g f,(u4 j l i e r t s q g f (b8 f)).any P=AC<->∃ d a c,g=d.reverse++a::c/\(G6 j l i e r t s q a (b8 (d++f)) ((d++f).reverse++c) c).any P=AC:=by
 intro g;induction g with
 | nil=>intro f;simp only[u4,any_nil,ac,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a y ih =>
  intro f;simp only[u4,any_append,ad,J9,ih (a::f)];constructor
  . rintro (h1 | ⟨d,p,c,o,m⟩)
    . exact ⟨[],a,y,rfl,by simpa using h1⟩
    . exact ⟨d++[a],p,c,by simpa[az,ay] using o,by simpa[ay] using m⟩
  . rintro ⟨d,p,c,o,m⟩;rcases D6 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩
    . simp only[cj] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)
    . exact inr ⟨z,p,c,c1,by simpa[ay] using m⟩
lemma jB (g e f j c m:ℕ) (p:aa×i1):f7 g e f j c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=AC->(n4 e p.2.ws||(m3 g j c (succ (succ m)) p).any (fun q=>f7 g e f j c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 rcases p with ⟨nb,⟨ls,pz,t⟩⟩;intro h;unfold f7 at h;dsimp only at h;rw[G4,B0] at h;rw[ad];cases d1:n4 e t;swap;left;exact rfl;right;rw[d1] at h;dsimp only at h;cases k1:ble t.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v2:t.length<=m+4:=ble_eq.mp k1;set r5:=g8 g e f j c m
 have c2:∀ (a3:aa) (nD nK:ℕ->ℕ->ℕ->b6->aa),
   t.length<=m+3->(a3=AC->succ t.length<=m+3) ->
   (∀ c1 c0 r,r.length=t.length->nD c1 c0 (b8 r) (a8 r)=f7 g e f j c (m+2) AB c1 c0 r) ->
   (a3=AC->∀ c1 c0 r,r.length=succ t.length->nK c1 c0 (b8 r) (a8 r)=f7 g e f j c (m+2) AB c1 c0 r) ->
   w9 g j c (b8 t) ls pz a3 nD nK (a8 t)=AC ->
   (u4 g j c (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f7 g e f j c (m+2) AB s.ls s.pz s.ws)=AC:=by
  intro a3 nD nK p1 u3 t3 t2 hu;unfold w9 at hu;obtain ⟨o,a,l,hs,_,hh⟩:=(Ko _ _ _ _ _ _ _ _ _ t []).mp hu;simp only[AE] at hh;rw[Kr g j c ls pz a3 nD nK hs] at hh;apply (Jo _ _ _ _ _ _ _ _ _ t []).mpr;refine ⟨o,a,l,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain ⟨⟨⟨a0,b0⟩,u0⟩,f0⟩:=hh;unfold G6;simp only[a0,b0,u0,m2,ag,ac,↓reduceIte,any_append,Ld,List.any_cons,any_nil,BV,ble_eq.mpr p1,ai];simp only[ad,af];rcases f0 with ⟨l2,hd⟩ | ⟨⟨⟨h0,d0⟩,g0⟩,hk⟩
  . left;rw[t3 _ _ _ (by rw[hs];simp;omega)] at hd;exact ⟨l2,hd⟩
  . right;rw[t2 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact ⟨⟨⟨ble_eq.mpr (u3 h0),d0⟩,g0⟩,hk⟩
 have a4:∀ (d:aa) (y v:q5),
   (∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l)->m7 ls a.tt b.tt (g1 c i a b).tt=AC ->
    (if i then v else y) a b (lor (e9 o) (e9 z)) (e9 l) (lor (b8 o) (b8 z)) (b8 l) o z (a8 l) (g1 c i a b).tt=AC ->
    (p3 g j c d (succ (succ (succ m))) t.length ls pz t a b (f9 d a) (f9 d b) (lor (d5 d o) (d5 d z)) (e5 o z l) l i).any (fun s=>f7 g e f j c (m+2) d s.ls s.pz s.ws)=AC) ->
   v8 ls y v (a8 t)=AC ->
   (o5 g j c d (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f7 g e f j c (m+2) d s.ls s.pz s.ws)=AC:=fun d y v i0 p2=>by
  obtain ⟨o,a,z,b,l,hs,r1⟩:=(y9 ..).1 p2;apply (I0 ..).mpr;simp only[AE];refine ⟨o,a,z,b,l,hs,?_⟩;rcases r1 with ⟨a0,hy⟩ | ⟨a0,hv⟩
  . exact ⟨AB,i0 AB a b o z l hs a0 hy⟩
  . exact ⟨AC,i0 AC a b o z l hs a0 hv⟩
 have b4:t.length=m+4->(g8 g e f j c (succ m)).fTight ls pz (b8 t) (a8 t)=AC ->
   (if beq (d5 AB t) j then (o5 g j c AB (succ (succ (succ m))) t.length ls pz t t [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 g e f j c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=AC:=fun e4 ht=>by
  dsimp only[g8] at ht;cases b2:beq (b8 t) j;rw[b2] at ht;cases ht;rw[b2] at ht;dsimp only at ht;rw[Ka] at ht;rw[<- m2,b2];simp only[↓reduceIte,AS,bj];exact a4 AB _ _ (fun i a b o z l hs a0 h1=>(Js g e f j c m ls pz i e4).mp ⟨a0,by cases i;exact (U5 g e f j c m pz AB e4 hs).symm.trans h1;exact (U5 g e f j c m pz AC e4 hs).symm.trans h1⟩) ht
 unfold m3;rw[B0];cases nb
 . simp only[ah,aj,↓reduceIte] at h ⊢;cases h4:beq t.length (succ (succ (succ (succ m))))
   . rw[h4] at h;dsimp only[g8] at h;have q0:t.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:t.length<=m+3:=by omega
     have r0:beq (b8 t) j=AC/\U3 g j c (shiftRight c 5) (succ (succ (succ m))) t.length ls pz r5.fTight r5.fMono (a8 t)=AC:=by
      by_cases h1:t.length=1
      . simp only[beq_eq.mpr h1,I8 e h1,d1] at h;exact Cs h
      . simp only[n6 h1] at h;exact Cs h
     rw[<- m2,r0.1];simp only[↓reduceIte,AS,bj];exact a4 AB _ _ (fun i a b o z l hs a0 h1=>(Jy g e f j c m ls pz i b3).mp ⟨a0,by cases i;exact (U7 g e f j c m t.length pz AB rfl b3 hs).symm.trans h1;exact (U7 g e f j c m t.length pz AC rfl b3 hs).symm.trans h1⟩) r0.2
   . rw[h4] at h;exact b4 (beq_eq.mp h4) h
 . simp only[ag,ak] at h ⊢;cases h4:beq t.length (succ (succ (succ (succ m))))
   . rw[h4] at h;simp only[ac,↓reduceIte,any_append,AS,bj,ad];have q0:t.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:t.length<=m+3:=by omega
     cases h3:beq t.length (succ (succ (succ m)))
     . rw[h3] at h;have v0:t.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
       cases h2:beq (succ t.length) (succ (succ (succ m)))
       . rw[h2] at h;dsimp only[g8] at h;have v1:succ t.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
         have e3:succ t.length < m+3:=by omega
         have k3:O8 g j c (shiftRight c 5) (succ (succ (succ m))) t.length (b8 t) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 t)=AC:=by
          by_cases h1:t.length=1
          . simp only[beq_eq.mpr h1,I8 e h1,d1] at h;exact h
          . simp only[n6 h1] at h;exact h
         unfold O8 at k3;rw[h6,ad] at k3;rcases k3 with hb | hu
         . left;rw[v3] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>(Kh g e f j c m ls pz i e3).mp ⟨a0,by cases i;exact (V5 g e f j c m t.length pz AB rfl e3 hs).symm.trans h1;exact (V5 g e f j c m t.length pz AC rfl e3 hs).symm.trans h1⟩) hb
         . right;exact c2 AC _ _ b3 (fun _=>by omega)
            (fun _ _ r hr=>by rw[<- hr];exact B7 g e f j c m _ _ _ (by omega))
            (fun _ _ _ r hr=>by rw[<- hr];exact B7 g e f j c m _ _ _ (by omega)) hu
       . rw[h2] at h;dsimp only[g8] at h;have a2:t.length=m+2:=by have:=beq_eq.mp h2;omega
         have b1:∀ (e1:aa),(e1=AC->b8 t=j)->∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l) ->
           m7 ls a.tt b.tt (g1 c i a b).tt=AC->p5 g e f j c m pz e1 i a b t (e5 o z l)=AC ->
           (p3 g j c AC (succ (succ (succ m))) t.length ls pz t a b (f9 AC a) (f9 AC b) (lor (d5 AC o) (d5 AC z)) (e5 o z l) l i).any (fun s=>f7 g e f j c (m+2) AC s.ls s.pz s.ws)=AC:=fun e1 p0 i a b o z l hs a0 hP=>by
          rw[F5];dsimp only;simp only[p5,af,ad] at hP;obtain ⟨b0,f0⟩:=hP
          simp only[O6 (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ t.length<=succ (succ (succ m))),
           n6 (by omega:t.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ t.length=succ (succ (succ m))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and]
          rcases f0 with ((⟨⟨l2,hf⟩,he⟩ | ⟨⟨⟨⟨⟨g0,d0⟩,j0⟩,d2⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨l0,e2⟩,j0⟩,d2⟩,hf⟩,he⟩) | ⟨⟨⟨⟨t6,k0⟩,t0⟩,hf⟩,he⟩
          . exact ⟨a0,b0,hf,inl ⟨l2,he⟩⟩
          . exact ⟨a0,b0,hf,inr (inl ⟨d0,g0,j0,d2,he⟩)⟩
          . exact ⟨a0,b0,hf,inr (inr (inl ⟨e2,l0,j0,d2,he⟩))⟩
          . exact ⟨a0,b0,hf,inr (inr (inr ⟨k0,by rwa [By,<- hs,p0 t6],he⟩))⟩
         have a1:∀ i a b r,v4 g e f j c m pz i a b t r=AC->p5 g e f j c m pz AB i a b t r=AC:=fun i a b r hd=>by
          unfold v4 at hd;unfold p5;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨hb,b0⟩,hf⟩,k2⟩:=hd;exact ⟨b0,inl (inl (inl ⟨⟨hb,hf⟩,k2⟩))⟩
         have c3:w9 g j c (b8 t) ls pz AC (fun c1 c0 h5 s1=>r5.fMono c1 c0 (succ (succ m)) h5 s1) r5.fTight (a8 t)=AC ->
           (u4 g j c (succ (succ (succ m))) t.length ls pz t t [] 0).any (fun s=>f7 g e f j c (m+2) AB s.ls s.pz s.ws)=AC:=fun hu =>
          c2 AC _ _ b3 (fun _=>by omega) (fun c1 c0 r hr=>by have hf:=B7 g e f j c m c1 c0 r (by omega);rw[hr,a2] at hf;exact hf)
           (fun _ _ _ r hr=>(B6 g e f j c m _ _ r (by omega)).1) hu
         unfold Ea at h;cases b2:beq (b8 t) j
         . rw[b2] at h;dsimp only[Nat.add] at h;rw[Lo] at h;cases hf:t.filter (fun w=>!l5 (xor j (e8 t)) w) with
           | nil =>
            rw[hf] at h;dsimp only at h;rw[h6,ad] at h;rcases h with hb | hu
            . left;rw[v3] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by cases i;exact (q2 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1;exact (q2 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) hb
            . exact inr (c3 hu)
           | cons u1 s0=>cases s0 with
            | nil =>
             rw[hf] at h;dsimp only at h;rw[h6,ad] at h;rcases h with hb | hu
             . left;rw[Lb,v3] at hb
               exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by
                cases i
                . simp only[ac,↓reduceIte,y6,i4] at h1;cases ha:beq a.tt u1.tt<;>cases l3:beq b.tt u1.tt<;>simp only[ha,l3] at h1 <;>
                   first | exact a1 AB _ _ _ ((x8 g e f j c m pz AB a2 hs).symm.trans h1) | exact (q2 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1
                . simp only[↓reduceIte,y6,i4] at h1;cases ha:beq a.tt u1.tt<;>cases l3:beq b.tt u1.tt<;>simp only[ha,l3] at h1 <;>
                   first | exact a1 AC _ _ _ ((x8 g e f j c m pz AC a2 hs).symm.trans h1) | exact (q2 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) hb
             . exact inr (c3 hu)
            | cons u2 r2=>cases r2 with
             | nil =>
              rw[hf] at h;dsimp only at h;left;rw[Lc,v3] at h
              exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by
               cases i
               . simp only[ac,↓reduceIte,v9,i4] at h1;cases o0:beq a.tt u1.tt<;>cases n0:beq b.tt u2.tt<;>cases m1:beq a.tt u2.tt<;>cases m0:beq b.tt u1.tt<;>simp only[o0,n0,m1,m0] at h1 <;>
                  first | exact a1 AB _ _ _ ((x8 g e f j c m pz AB a2 hs).symm.trans h1) | exact (q2 g e f j c m pz AB AB a2 hs (by simp)).symm.trans h1
               . simp only[↓reduceIte,v9,i4] at h1;cases o0:beq a.tt u1.tt<;>cases n0:beq b.tt u2.tt<;>cases m1:beq a.tt u2.tt<;>cases m0:beq b.tt u1.tt<;>simp only[o0,n0,m1,m0] at h1 <;>
                  first | exact a1 AC _ _ _ ((x8 g e f j c m pz AC a2 hs).symm.trans h1) | exact (q2 g e f j c m pz AB AC a2 hs (by simp)).symm.trans h1)) h
             | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[V8,v3] at h;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AB (by simp) i a b o z l hs a0 (by cases i;exact a1 AB _ _ _ ((x8 g e f j c m pz AB a2 hs).symm.trans h1);exact a1 AC _ _ _ ((x8 g e f j c m pz AC a2 hs).symm.trans h1))) h
         . rw[b2] at h;rw[h6,ad] at h;rcases h with hb | hu
           . left;rw[v3] at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>b1 AC (fun _=>beq_eq.mp b2) i a b o z l hs a0 (by cases i;exact (q2 g e f j c m pz AC AB a2 hs (fun _=>beq_eq.mp b2)).symm.trans h1;exact (q2 g e f j c m pz AC AC a2 hs (fun _=>beq_eq.mp b2)).symm.trans h1)) hb
           . exact inr (c3 hu)
     . rw[h3] at h;dsimp only[g8] at h;have d3:=beq_eq.mp h3;unfold Dz at h;rw[h6,ad] at h;rcases h with hb | hu
       . left
         have e0:∀ i a b o z l,t=o.reverse++a::(z.reverse++b::l) ->
           m7 ls a.tt b.tt (g1 c i a b).tt=AC->F9 g e f j c m pz i a b t (e5 o z l)=AC ->
           (p3 g j c AC (succ (succ (succ m))) t.length ls pz t a b (f9 AC a) (f9 AC b) (lor (d5 AC o) (d5 AC z)) (e5 o z l) l i).any (fun s=>f7 g e f j c (m+2) AC s.ls s.pz s.ws)=AC:=fun i a b o z l _ a0 hP=>by
          rw[F5];dsimp only;simp only[F9,af,ad] at hP;obtain ⟨b0,f0⟩:=hP
          simp only[O6 (by omega:t.length<=succ (succ (succ m))),ble_eq.mpr (by omega:t.length<=succ (succ (succ m))),
           beq_eq.mpr (by omega:t.length=succ (succ (succ m))),n6 (by omega:succ t.length≠succ (succ (succ m))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and]
          rcases f0 with (⟨⟨⟨⟨l1,o1⟩,d2⟩,hf⟩,he⟩ | ⟨⟨⟨g0,d0⟩,hf⟩,he⟩) | ⟨⟨⟨l0,e2⟩,hf⟩,he⟩
          . exact ⟨a0,b0,hf,inl ⟨l1,(ad ..).mpr o1,d2,he⟩⟩
          . exact ⟨a0,b0,hf,inr (inl ⟨d0,by rw[T7,C0];exact g0,he⟩)⟩
          . exact ⟨a0,b0,hf,inr (inr (inl ⟨e2,by rw[T7,C0];exact l0,he⟩))⟩
         cases b2:beq (b8 t) j
         . rw[b2] at hb;rw[V8,v3] at hb
           exact a4 AC _ _ (fun i a b o z l hs a0 h1=>e0 i a b o z l hs a0 (by
            have hd:F8 g e f j c m pz i a b t (e5 o z l)=AC:=by cases i;exact (T9 g e f j c m pz AB d3 hs).symm.trans h1;exact (T9 g e f j c m pz AC d3 hs).symm.trans h1
            unfold F8 at hd;unfold F9;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨⟨⟨l1,b0⟩,o1⟩,d2⟩,hf⟩,k2⟩:=hd;exact ⟨b0,inl (inl ⟨⟨⟨⟨l1,o1⟩,d2⟩,hf⟩,k2⟩)⟩)) hb
         . rw[b2] at hb;unfold Cv at hb;exact a4 AC _ _ (fun i a b o z l hs a0 h1=>e0 i a b o z l hs a0 (by cases i;exact (U0 g e f j c m pz AB d3 hs).symm.trans h1;exact (U0 g e f j c m pz AC d3 hs).symm.trans h1)) hb
       . right;exact c2 AB _ _ b3 (by simp) (fun _ _ r hr=>(B6 g e f j c m _ _ r (by omega)).1) (by simp) hu
   . rw[h4] at h;simp only[↓reduceIte];exact b4 (beq_eq.mp h4) h
lemma t7 (e c f g d m:ℕ) (o:W (aa×i1)) (j:o.all (fun p=>!n4 c p.2.ws)=AC) (i:(o.flatMap (m3 e g d (succ (succ m)))).all (fun q=>!f7 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bk] at j i ⊢;intro p s;have y:n4 c p.2.ws=AB:=by simpa using j p s
 rw[cb];cases h:f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=jB e c f g d m p h;rw[y,ak,bp] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (m3 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma Bz (f c e g d l:ℕ) (j:W i1) (i:j.all (fun s=>!n4 c s.ws)=AC) (h:(j.flatMap (fun s=>m3 f g d (succ (succ l)) (AC,s))).all (fun q=>!f7 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!f7 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=t7 f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g6 (ws:W J):ℕ:=AF (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def B3 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g6 l)) d) d&&beq (d5 (!beq l.length (k+1)) l) f&&(if beq l.length k then j8 f l else AC)
end FastEval
section Soundness
def O9 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,f3 x l<=1/\(f3 x l=1->P l)
structure f6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u6 pairs w.tt
 hhi:w.hi=u5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=t8 lanes.length^^^w.c
lemma x9 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:f6 M d c w):O9 w.c c.length (fun l=>h8 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ w5 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,z5];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Dm p n;refine ⟨m,fun g=>(B9 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma o2 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f6 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,al,ar,w7,w6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma o3 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f6 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ar,w7,w6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma z3 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f6 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ar,al,ar,w7,w6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma gG {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f6 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,ar,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma kL {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:f6 M d c a) (f:f6 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  f6 M d c ⟨y,o,v,t,m,z,s,r,q,t8 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[D8,e.sub,f.sub]
 . rw[e.hlo,f.hlo,kF]
 . rw[e.hhi,f.hhi,kD]
 . refine ⟨w5 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[z5];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Dm u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D8];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨x7 e.hb.1,fun l g=>?_⟩;rw[A6];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=V7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D8,uP (j i).1,vP (j i).2,cd]
lemma lV {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:f6 M d c a) (f:f6 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  f6 M d c ⟨y,o,v,t,m,z,s,r,q,t8 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[G0,e.sub,f.sub]
 . rw[e.hlo,f.hlo,lT]
 . rw[e.hhi,f.hhi,kO]
 . refine ⟨x7 e.ha.1,fun l g=>?_⟩;rw[A6];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=V7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[G0,uP (j i).1,vP (j i).2];rfl
 . refine ⟨w5 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[z5];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Dm u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[G0];rcases j i with h | h
   . rw[uP h,be,N6 (by rw[bf,cd])]
   . rw[vP h,N6 (by rw[bf,cd])]
lemma kM {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:f6 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  f6 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,ar] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,kG (fun o h=>(j o h).1)]
 . rw[e.hhi,kE (fun o h=>(j o h).2)]
 . rw[e.hs1];apply ao;intro r;simp only[ar];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,ar,ap,w7,w6];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply ao;intro r;simp only[ar];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cm,cn m];exact bv m
   dsimp only;rw[N9 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cm,cn m];exact bv m
   dsimp only;rw[N9 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,be]
 . exact e.hnc
lemma hH {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:f6 M j c a) (q:f6 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=f3 r l) (a0:∀ l < c.length,f3 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),f6 M j c w->∀ l < c.length,¬(f3 w.a l=1/\f3 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cm,cn e];exact bv e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Bx c.length r (a.c&&&b.c) o (x7 (x9 i).1) (fun l e=>by
  rw[A6];have h0:=a0 l e;have h1:=((x9 i).2 l e).1;have h2:=((x9 q).2 l e).1;have h3:=(V7 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,f3 d l<=1/\f3 d l+f3 (a.c&&&b.c) l=f3 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=o7 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=o7 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact eY c.length _ _ t.1 s.1 (fun l e=>by
   change f3 (r - d) l=f3 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   f3 a.nc l=1^^^(f3 a.a l|||f3 a.b l)/\f3 b.nc l=1^^^(f3 b.a l|||f3 b.b l) /\
   f3 a.c l=f3 a.a l|||f3 a.b l/\f3 b.c l=f3 b.a l|||f3 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Le,Jp _ _ e,z5],
   by rw[q.hnc,q.hc,Le,Jp _ _ e,z5],
   by rw[i.hc,z5],by rw[q.hc,z5]⟩
 cases m<;>simp only[↓reduceIte,ac,j3,i9]
 . exact b0 _ _ (w5 (x7 i.ha.1) (x7 q.ha.1))
    (w5 (w5 i.ha.1 q.ha.1) (x7 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[z5,A6,e1,e2,e3,e4] using gI (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (w5 (x7 i.hb.1) (x7 q.hb.1))
    (w5 (x7 i.ha.1) (w5 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[z5,A6,e1,e2,e3,e4] using gP (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma eI {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:f6 M d c a) (g:f6 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   f3 (a.c&&&b.c) l<=f3 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,A6,z5]
 . exact eX o m j i
 . exact fK o m j i
lemma jZ (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma kK (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g7 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g7,bb,bc] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ar,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma J4 (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma jH (M p q a b z:ℕ) (c:z ∈ g3 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[g3,bb,ba,bc] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[al,an] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma N1 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,f6 M c g w) (h:j4 (g3 M) (g7 M) e nu s (m.map J.tt).toFinset):d5 AC m=2^c.length - 1:=by
 apply ao;intro r;rw[m9,ap];by_cases l:r < c.length
 . simp only[l,decide_true,bp];have f:=y _ (bv l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=dY (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (jZ M c[r].1 c[r].2) (kK M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=au.mp (aw.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[o3 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(f9 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=AC at i;rw[o3 (j w p)] at i;simp[l] at i
lemma Cd {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,f6 M c f w) (h:j4 (g3 M) (g7 M) e 0 v (m.map J.tt).toFinset):d5 AB m=2^c.length - 1:=by
 apply ao;intro r;rw[m9,ap];by_cases j:r < c.length
 . simp only[j,decide_true,bp];have l:=z _ (bv j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=dZ (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (J4 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=au.mp (aw.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[o2 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(f9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=AC at g;rw[o2 (i w p)] at g;simp[j] at g
lemma I4 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,f6 M c f w) (h:j4 (g3 M) (g7 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):d5 AB i=2^c.length - 1:=by
 have e:=q1 h;rw[bs p,bu,hc] at e;have j:v.length=k:=by omega
 apply ao;intro r;rw[m9,ap];by_cases m:r < c.length
 . simp only[m,decide_true,bp];have o:=hp _ (bv m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (J4 M c[r].1 c[r].2) h (by rw[bs p,bu,hc,j])
   obtain ⟨w,s,rfl⟩:=au.mp (aw.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[o2 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(f9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=AC at g;rw[o2 (l w s)] at g;simp[m] at g
lemma Jh {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),j4 (g3 M) (g7 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=q1 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[aN] at hc;rcases m with l1 | k3
       . rw[BP,AJ l1] at hc;have:=cl b d;omega
       . rw[AJ k3] at hc;have:=cl a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bm y];omega
      refine ⟨s,∅,cu _,BO _,AT _,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain ⟨w,hw,hd⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1
      . exact (J4 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (J4 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bx a (bx b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (jH M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=q1 a0;rw[bm y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[aN] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bm j]
    have g:(insert z d).card=zs.length+1:=by rw[bm y];simp only[aN] at hc;omega
    have e2:z=M^^^a:=bc.mp (bb.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bv hr);obtain ⟨w,hw,hd⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1
    . right;refine ⟨a,ct _,?_⟩;rw[e2,ar,ar,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Kb {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,f6 M c b2 w) (R S:ab ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):j8 (2^c.length - 1) ws=AC:=by
 rw[F7,af];set c2:=2^c.length - 1;set d:=c2^^^e8 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[j3,cg,h0]
  obtain ⟨r,g⟩:=c3;rw[al,af] at g
  have s:∀ h:r < c.length,(e8 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ar,ap,h,decide_true] at ho;cases hd:(e8 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ac,↓reduceIte] at g ⊢
  . have p:=g.2;rw[o2 (f w j)] at p;split_ifs at p with h;rw[af,cb] at p;have m:w.s1.testBit r=AC:=by rw[o3 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hR y));exact (I2 ws r (s h) w j a2 o m (by rw[o3 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hS y));have c1:=I2 ws r (s h) w j a2 o m (by rw[o3 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[z3 (f w j)] at q;split_ifs at q with h;rw[af,cb] at q;have m:w.s1.testBit r=AC:=by rw[o3 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hR y));have c1:=I2 ws r (s h) w j a2 o m (by rw[o3 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=au.mp (aw.mp (hS y));exact (I2 ws r (s h) w j a2 o m (by rw[o3 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bk];intro w j;unfold l5;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cp.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply ao;intro r;rw[fR,ap];by_cases h:r < c.length
   . simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=au.mp (aw.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact cp.mp z y (l AC w j b0));unfold A8;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[o3 (f w j)];simp[h,e,i]
       . simp only[a1,ac,↓reduceIte];rw[o2 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=au.mp (aw.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold A8;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[o3 (f w j)];simp[h,e,i]
       . simp only[a0,ac,↓reduceIte];rw[z3 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(A8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bp.mp ha;unfold A8 at t;split_ifs at t
       . rw[o3 (f w j)] at t;simp[h] at t
       . rw[z3 (f w j)] at t;simp[h] at t
       . rw[o2 (f w j)] at t;simp[h] at t
lemma Ca {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,f6 M e l w) (h:j4 (g3 M) (g7 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):j8 (2^e.length - 1) i=AC:=by
 have f:=q1 h;rw[bs m,bu,hc] at f;by_cases y:q.length+1=k
 . have p:=I4 hp m j h (Nat.le_refl _) (by omega);refine Kb i j (i.map J.tt).toFinset ∅ (cu _) (BO _) (AT _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m9,ap] at g;simp only[hr,decide_true,bp] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[o2 (j w z)] at d;simp only[hr,↓reduceDIte,af,cb] at d;exact ⟨w.tt,aw.mpr (au.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Jh hp q nu (i.map J.tt).toFinset h (by rw[bs m,bu,hc,s])
   exact Kb i j R S hR hS o t
lemma Jk {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,f6 M c l w) (h:j4 (g3 M) (g7 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=q1 h;rw[bs m,bu,z] at f;by_cases s:q.length+1=k
 . have o:=I4 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cu _,BO _,AT _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m9,ap] at g;simp only[t,decide_true,bp] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[o2 (p w v)] at e;simp only[t,↓reduceDIte,af,cb] at e;exact ⟨w.tt,aw.mpr (au.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Jh y q nu _ h (by rw[bs m,bu,z];omega)
lemma fS {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,f6 M c l w) (h:j4 (g3 M) (g7 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (d5 AC r) j.s0) (2^c.length - 1)||beq (lor (d5 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Jk hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,f6 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (d5 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply ao;intro i;rw[i9,an,ap];by_cases q:i < c.length
  . simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=au.mp (aw.mp (hR z));rcases ax.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[o2 d];simp[q,p,o]
      . left;rw[m9,bp];exact ⟨w,m,by change w.s1.testBit i=AC;rw[o3 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=au.mp (aw.mp (hS z));rcases ax.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ac];rw[z3 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m9,bp];exact ⟨w,m,by change w.s1.testBit i=AC;rw[o3 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(d5 AC r).testBit i=AB:=by rw[m9,BD];intro w t;change ¬ w.s1.testBit i=AC;rw[o3 (f w t)];simp[q]
    rw[a2,ak];cases y<;>simp only[↓reduceIte,ac]
    . rw[z3 d];simp[q]
    . rw[o2 d];simp[q]
 rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>cp.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma fT {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,f6 M e t w) (h:j4 (g3 M) (g7 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):y7 (2^e.length - 1) (d5 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Jk hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,f6 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (d5 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[i9,i9,an,an,ap];by_cases p:i < e.length
  . simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp (hR hu));rcases ax.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[o2 c];simp[p,o,m]
      . rcases ax.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[o2 d];simp[p,o,m]
        . left;left;rw[m9,bp];exact ⟨w,v,by change w.s1.testBit i=AC;rw[o3 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp (hS hu));rcases ax.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ac];rw[z3 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases ax.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ac];rw[z3 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m9,bp];exact ⟨w,v,by change w.s1.testBit i=AC;rw[o3 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(d5 AC r).testBit i=AB:=by rw[m9,BD];intro w hw;change ¬ w.s1.testBit i=AC;rw[o3 (l w hw)];simp[p]
    rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac]
    . rw[z3 c,z3 d];simp[p]
    . rw[z3 c,o2 d];simp[p]
    . rw[o2 c,z3 d];simp[p]
    . rw[o2 c,o2 d];simp[p]
 unfold y7;simp only[h6,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>cp.mp j z) (by simp) (fun _=>cp.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>cp.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>cp.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Ce {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j4 (g3 M) (g7 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):z7 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=T5 i h;simp[z7,ha]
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
     . rcases r.1 with s | s<;>simp[z7,h6,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[z7,h6,ad,beq_eq,j3];left;rw[l,j,bg,<- s]
       . simp only[z7,h6,ad,beq_eq,i9];right;rw[l,j,be,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bm o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AV (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=T5 i hs';simp only[g7,bb,bc] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- BU] using this.symm
     simp[z7,h6,hx,b2]
lemma Ki {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j4 (g3 M) (g7 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):x6 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,ar,cg] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ g3 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[g3] using (bb.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Ce u3 h h1;cases ws with
   | nil=>simp[z7] at l1
   | cons a t=>cases t with
    | nil=>simpa[x6,z7] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[z7,x6,h6,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[z7] at l1
 . have l3:zs.length=2:=by omega
   have b2:=q1 h;rw[bs u3,bu,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 h5,a1.toNat+o.toNat<=nb.toNat /\
      t9 (g3 M) (g7 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t9 (g3 M) (g7 M) o s1 z2 h5/\h5={e}:=by
     rcases h with ⟨s1,⟨d1,⟨h5,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨h5,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,h5,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,h5,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,h5,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,h5,by cases nb<;>simp at a3 y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,h5,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bw] at hc;omega);subst y1;have b3:z2=e:=AV (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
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
       simp only[x6,h6,ad,beq_eq,j3,i9];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[x6,h6,ad,beq_eq,j3,i9,w3];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bc.mp (bb.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[x6,h6,ad,beq_eq,j3,i9,w3];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[x6,h6,ad,beq_eq,j3,i9];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def j2 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>f3 w.c l).sum
lemma eP {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,f6 M d c w) {l:ℕ} (y:l < c.length):j2 h l<=((h.map J.tt).toFinset.filter (fun t=>h8 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[j2]
 | cons w e r =>
  have hnd':=aF.mp o;have f:=j w (by simp);have g:∀ x ∈ e,f6 M d c x:=fun x s=>j x (bR _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(x9 f).2 l y;simp only[j2,br,cq,BQ,AU]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h8 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (aw.mp (bb.mp v).1)
  by_cases p:h8 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bm m];unfold j2 at i;omega
  . have q:f3 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p6 (f:ℕ->ab ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  f3 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   n7 (g3 e) (g7 e) u un (f e) av /\
   (∀ w ∈ ws,j7 e av (w.tt&&&e)) /\
   f3 pz l+lb_l+j2 ws l=32+u+k
lemma fC {c:ℕ->ab ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p6 c d k e o m) (hle:f<=e):p6 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma I5 {M d:ℕ} {avM_fn:ℕ->ab ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,f6 M j c w) (i:p6 avM_fn c k nu pz v) (b0:j4 (g3 M) (g7 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&j6 c.length=j6 c.length:=by
 rw[B5 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cm,cn hl];exact bv hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j7 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=au.mp (aw.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Jj e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Kn r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (V1 f (by omega) a2)
 have hfc:=eP b2 a1 hl;omega
lemma eL {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:i1),(c ∈ p3 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (d5 d p)) (e5 m (p.reverse++j) f) f AB\/c ∈ p3 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (d5 d p)) (e5 m (p.reverse++j) f) f AC)->c ∈ E0 l o i d g s v t r a (f9 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[ch,E0,bh,BH,E1,i9,ck] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[ca,E0,bh];right;apply z (y::j) (lor e (f9 d y)) f c;simpa[az,ay,v7,i9,bd] using q
lemma eM {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:i1),(c ∈ p3 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (d5 d o)) (d5 d l)) (e5 (o.reverse++i) l.reverse f) f AB\/c ∈ p3 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (d5 d o)) (d5 d l)) (e5 (o.reverse++i) l.reverse f) f AC)->c ∈ o5 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[ch,o5,bh,BH,E1,i9,ck] at p ⊢;left;exact eL l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[ca,o5,bh];right;apply v (y::i) (lor e (f9 d y)) l f c;simpa[az,ay,v7,i9,bd] using p
lemma fY {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:i1),c ∈ G6 i j g f p r q o a (lor d (d5 AB l)) ((l.reverse++h).reverse++e) e->c ∈ u4 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[ch,u4,bh,BH,E1,i9,ck] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[ca,u4,bh];right;apply s (y::h) (lor d y.s0) e c;simpa[az,ay,v7,f9,i9,bd] using m
lemma Kv {d c:W J} (e:d.Perm c) (l:ℕ):j2 d l=j2 c l :=
 (e.map _).sum_eq
lemma dX {M:ℕ} {s:ℕ->ab ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:f6 M k1 c a) (m:f6 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ g3 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p6 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=f3 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p6 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,f3 b1 l<=62/\f3 b1 l+f3 nw.c l=f3 pz l+f3 (a.c&&&b.c) l):=by
 have f:=x9 i;have g:=x9 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ac]
  . exact w5 (w5 i.ha.1 m.ha.1) (x7 i.hb.1)
  . exact w5 (x7 i.ha.1) (w5 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,f3 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ac,A6,z5]
  . exact gE (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact gH (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,f3 (a.c&&&b.c) l<=1:=fun l e=>by rw[A6];exact (V7 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Bx c.length pz (a.c&&&b.c) e2.1 (x7 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=o7 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=eI i m t
 have d:∀ l < c.length,f3 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=f3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   f3 ((pz+(a.c&&&b.c)) - nw.c) l+f3 nw.c l=f3 pz l+f3 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:f3 (a.c&&&b.c) l<=f3 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\n7 (g3 za) (g7 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j7 za q (w.tt&&&za))/\f3 ((pz+(a.c&&&b.c)) - nw.c) l+s1+j2 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:j2 ws l=f3 a.c l+f3 b.c l+j2 r l:=by rw[Kv y l];simp only[j2,br,cq];omega
  have s0:j2 (nw::r) l=f3 nw.c l+j2 r l:=by simp only[j2,br,cq]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ab ℕ},j7 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[ax] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:f3 a.c l=0/\f3 b.c l=0
  . have z1:f3 (a.c&&&b.c) l=0:=by rw[A6,h0.1,h0.2];rfl
    rcases Ke av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Jz c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Kc c3 x3 x2 v1 v2,
       p (inr (inr (bL _ _))) (fun w hw=>Ct (j w hw)),by omega⟩
  . have o1:f3 a.c l=1\/f3 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z
    have c2:j7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>T6 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>T6 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))))
    have z0:=(gD u2 t3).2 o1;rw[A6] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,f3 x.c l<=1)->(x=a\/x=b) ->
   p6 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have h5:=o7 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨h5.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[h5.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[ax] at hw ⊢;tauto)),?_⟩;have r0:j2 (nw::x::r) l=f3 x.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[ax] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=o7 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=o7 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:j2 (nw::a::b::r) l=f3 a.c l+f3 b.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma eC {M:ℕ} {o:ℕ->ab ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:f6 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g7 M a.tt) (y:ws.Perm (a::r)) (q:p6 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=f3 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p6 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,f3 a1 l<=62/\f3 a1 l=f3 pz l - f3 a.c l):=by
 have e:=x9 d3;have d:=o7 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\n7 (g3 n) (g7 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j7 n j (w.tt&&&n))/\f3 (pz - a.c) l+h4+j2 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cm,cn g];exact bv g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:j2 ws l=f3 a.c l+j2 r l:=by rw[Kv y l];simp only[j2,br,cq]
  have h3:j2 (nw::r) l=f3 a.c l+j2 r l:=by simp only[j2,br,cq,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ab ℕ},j7 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[ax] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:f3 a.c l=0
  . rcases Kf (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Jz v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Kd v l1 k2,
       f (inr (inr (bL _ _))) (fun w hw=>Ct (i w hw)),by omega⟩
  . have t:j7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,N9 (z _ c3)];rcases (B9 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ac]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[ax] at hw ⊢;tauto),b0⟩⟩
 . have k1:=o7 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:j2 (nw::a::r) l=f3 a.c l+j2 (nw::r) l:=by simp only[j2,br,cq];omega
   rw[d.2 l g] at b0;omega
lemma eH {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,f6 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (b8 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):b8 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i9,j3,w3,an,al,ar] at f;rw[<- f];cases c:(b8 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(b8 i).testBit r=AC:=by
     rw[m2,m9,bp];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(b8 i).testBit r=AC:=by
     rw[m2,m9,bp];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,ar] at p;rw[hb'.hs0,hb'.hs1,al,ar] at o;cases e<;>simp only[ac,↓reduceIte,j3,i9,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma gB {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:f6 M c d a) (h:f6 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   j3,i9,w3,al,an,ar] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma gC {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:f6 M c d a) (h:f6 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ac,↓reduceIte,i.hs1,h.hs1,
   j3,i9,w3,al,an,ar] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma U1 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ e5 d e c):w ∈ g:=by rw[f];unfold e5 at h;simp only[bh,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Jx {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,f6 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:d5 AB (g1 guard isOr a b::k::e5 h i g)=2^c.length - 1):b8 q=2^c.length - 1:=by
 rw[m2];have ha:f6 M c e a:=j a (f ▸ by simp)
 have hb:f6 M c e b:=j b (f ▸ by simp)
 apply ao;intro r;rw[ap,m9];by_cases p:r < c.length
 . simp only[p,decide_true,bp]
   have m:(d5 AB (g1 guard isOr a b::k::e5 h i g)).testBit r=AC:=by
    rw[o,ap];simp[p]
   rw[m9,bp] at m;rcases m with ⟨w,l,d⟩;simp only[ax] at l;rcases l with rfl | rfl | s
   . rcases gB ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,U1 f s,d⟩
 . simp only[p,decide_false,BD];intro w y;change ¬ w.s0.testBit r=AC;rw[o2 (j w y)];simp[p]
lemma dS (m:W J) (r:ℕ):(e8 m).testBit r=AC<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=AC/\t.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[e8,cg,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[e8,an,al,ad,af,Cw,bp,q];constructor
  . rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BA o;exact ⟨[],w,e,t,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,t,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,t,d,c,l,j⟩;cases g with
    | nil=>simp only[ch] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨t,by simp,j⟩⟩
    | cons x l1'=>simp only[ca,cj] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,t,d,rfl,l,j⟩
lemma Je {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,f6 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ e5 j l c) (y:l5 ((2^d.length - 1)^^^e8 ws) w=AB):j8 (2^d.length - 1) (g1 o q a b::g::e5 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:f6 M d s a:=e2 a (a1 ▸ by simp)
 have hb:f6 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=U1 a1 v;have t:f6 M d s w:=e2 w c3
 have i:(a::b::e5 j l c).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 j l c) ws:=by
   rw[a1];unfold e5;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BJ
   have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- ay];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(aF.mp i).1 (h0 ▸ au.mpr ⟨w,bR _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(aF.mp (aF.mp i).2).1 (h0 ▸ au.mpr ⟨w,v,rfl⟩);have b0:(e5 j l c).map J.tt |>.Nodup:=(aF.mp (aF.mp i).2).2;set f:=g1 o q a b::g::e5 j l c
 have b2:∀ r,w.s1.testBit r=AC->(e8 ws).testBit r=AB->(e8 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(e8 f).testBit r=AC:=by cases h:(e8 f).testBit r<;>simp_all
  rw[dS] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>I2 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(g1 o q a b).s1.testBit r=AB:=by
   cases h:(g1 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases gC ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=g1 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,ch] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,ca,ch] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,ca] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,ca,cj] at a0;have a2:e5 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (U1 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (U1 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[ay,AL,br,List.nodup_append,aF,bh,ax] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l5 (p^^^e8 f) w=AB:=by
  unfold l5 at y ⊢;simp only[BK] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^e8 ws) e) 0=AB->beq (land (p^^^e8 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^e8 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^e8 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^e8 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[cg,j3,al];cases hm:e.testBit r
   . simp
   . simp only[BW];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=o3 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^e8 f)&&&e).testBit r=AB:=by rw[<- j3,hz',cg]
     rw[al,hm,BW,ar,e1] at h0';cases hd:(e8 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ar,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,al,af] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ar,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[F7]
 have d3:f.all (l5 (p^^^e8 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,bR _ (bR _ v),by simp[c1]⟩
 simp[d3]
lemma I6 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ e5 d e c:=by
 rw[f] at j;unfold e5;simp only[bh,ax] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Jn {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[br,aF,au] at c;rcases ax.mp h with rfl | f<;>rcases ax.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma fB {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ e5 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I6 g (bt.mp d).1 h1.1 h1.2,(bt.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,I6 g (bt.mp c).1 h2.1 h2.2,(bt.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[br,List.map_nil,aF,BR] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[AL,br,AL,br] at f;exact fun he=>(aF.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Jn f (g ▸ (bt.mp c).1) (by simp) a0];exact (bt.mp c).2
   have a2:P b=AC:=by rw[<- Jn f (g ▸ (bt.mp d).1) (by simp) q];exact (bt.mp d).2
   simp only[List.filter_append,AQ,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,ch] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,ca] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma eZ {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ e5 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[br,aF,ax,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,I6 o (bt.mp f).1 c1.1 c1.2,(bt.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I6 o (bt.mp e).1 c2.1 c2.2,(bt.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,I6 o (bt.mp d).1 z.1 z.2,(bt.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Li {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:f6 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ar,w7,w6];have f:¬ r < c.length:=by omega
 simp[f]
lemma Cf {M g:ℕ} {d a2:W (ℕ×ℕ)} (l e f ls pz m:ℕ) (c:aa) (nD nK:ℕ->ℕ->ℕ->b6->aa) (i:W J) (a4:∀ w ∈ i,f6 M d a2 w) (c0:i.length<=f) (c2:c=ble (succ i.length) f) (b4:∀ v q r,r.length=i.length->nD v q (b8 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r) (b3:c=AC->∀ v q r,r.length=succ i.length->nK v q (b8 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r) (h:(u4 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>f7 M g l (2^d.length - 1) e (m+2) AB s.ls s.pz s.ws)=AC):w9 M (2^d.length - 1) e (b8 i) ls pz c nD nK (a8 i)=AC:=by
 set t:=2^d.length - 1;obtain ⟨z,a,o,hs,p⟩:=(Jo _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold G6 at p;dsimp only at p;cases y:D2 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p)
 cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p)
 cases a3:w8 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p)
 simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Ld,List.any_cons,any_nil,BV,ble_eq.mpr c0,ai,<- c2,m2,ad] at p
 have b1:beq (lor (b8 i) a.s1) t=AC:=by
  have qa:=a4 a (hs ▸ by simp)
  have hi:∀ x:ℕ,lor (lor (d5 AB z) (d5 AB o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (b8 i) a.s1=t:=by
   intro x hx d1;rw[m2];apply ao;intro r;rw[i9,ap];by_cases hr:r < d.length
   . simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- i9,h,ap];simp[hr])
     rw[<- hx] at b2
     have c3:d5 AB i|||a.s1=((d5 AB z|||d5 AB o)|||a.a0)|||a.s0:=by
      rw[hs,A7,N3,v7,<- gG qa];apply ao;intro j;simp only[an,f9];cases (d5 AB z).testBit j<;>cases (d5 AB o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
     rw[c3];exact b2
   . simp only[hr,decide_false];rw[an,m9,o3 qa];have h0:i.any (fun w=>(f9 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[o2 (a4 w hw)];simp[hr]
     simp[h0,hr]
  exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))
 unfold w9;apply (Ko _ _ _ _ _ _ _ _ _ i []).mpr;refine ⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Kr M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk
 . left;obtain ⟨hb,hn⟩:=ae.mp hd;refine ⟨by simpa[m2] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn
 . right;obtain ⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=by simpa only[af] using hk
   refine ⟨⟨⟨a1,b0⟩,by simpa[m2] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn
lemma dO {M:ℕ} {c y:W (ℕ×ℕ)} {o m ls pz:ℕ} {f:aa} {nD nK:ℕ->ℕ->ℕ->b6->aa} {d:W J} {u1 u2:J} (a2:∀ w ∈ d,f6 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (b0:u1≠u2) (a4:l5 ((2^c.length - 1)^^^e8 d) u1=AB) (a3:l5 ((2^c.length - 1)^^^e8 d) u2=AB):w9 o (2^c.length - 1) m (b8 d) ls pz f nD nK (a8 d)=AB:=by
 set e:=2^c.length - 1
 have ho:∀ u ∈ d,l5 (e^^^e8 d) u=AB->∃ r,e.testBit r=AC/\(b8 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l5 at hv;simp only[BK] at hv
  have h4:∃ r,(land (e^^^e8 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k;have hz:land (e^^^e8 d) u.a0=0:=ao fun r=>by rw[cg];cases h:(land (e^^^e8 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[j3,al,af,ar] at hr;have j:=a2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ar] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Li j r (co n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[ap];exact decide_eq_true h3
  have z:(e8 d).testBit r=AB:=by have h1':=hr.1;rw[s] at h1';cases hd:(e8 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (I2 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[m2,m9];cases h:d.any (fun w=>(f9 AB w).testBit r);rfl;exfalso;obtain ⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u
  . subst c1;exact absurd a1 (by simp[f9,g.2])
  . have b1:=a2 a ha;rw[f9,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain ⟨r2,h5,k2,e1⟩:=ho u2 h2 a3
 have hm:∀ a ∈ d,beq (lor (b8 d) a.s1) e=AB:=fun a ha=>n6 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i9,an,k2,e1 u1 h1 b0,h5] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i9,an,k1,e2 a ha t,s1] at h';cases h'
 have b2:∀ p q p0,(∀ a ∈ p,a ∈ d)->J1 o e m (b8 d) ls pz f nD nK (a8 p) q p0=AB:=by
  intro p;induction p with | nil=>intros;rfl | cons a tl ih =>
   intro q p0 v;change AA (motive:=fun _=>aa) (J1 o e m (b8 d) ls pz f nD nK (a8 tl) (a::q) (lor p0 a.s0)) _ (beq (lor (b8 d) a.s1) e)=AB;rw[hm a (v a (by simp))];exact ih (a::q) (lor p0 a.s0) (fun x hx=>v x (by simp[hx]))
 exact b2 d [] 0 (fun _ hx=>hx)
lemma gA {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:i1) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,f6 M pairs lanes w) (_p:c.pz < 64^lanes.length) (_s:∀ l < lanes.length,32<=f3 c.pz l) (a1:c.ws.length<=k+4):(n4 target c.ws||(m3 M (2^pairs.length - 1) (j6 lanes.length) (k+2) (nb,c)).any (fun q=>f7 M target g (2^pairs.length - 1) (j6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->f7 M target g (2^pairs.length - 1) (j6 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 intro h;set d:=2^pairs.length - 1;set p:=j6 lanes.length;set r5:=g8 M target g d p k;unfold f7;dsimp only;rw[G4,B0];rw[ad] at h;cases d0:n4 target c.ws;swap;rfl;rw[d0] at h;rcases h with h0 | o;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold m3 at o;rw[B0] at o
 have d3:c.ws.length=k+4 ->
   (if beq (d5 AB c.ws) d then (o5 M d p AB (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 M target g d p (k+2) q.1 q.2.ls q.2.pz q.2.ws)=AC ->
   (g8 M target g d p (succ k)).fTight c.ls c.pz (b8 c.ws) (a8 c.ws)=AC:=fun g0 hk=>by
  dsimp only[g8];cases a4:beq (b8 c.ws) d;rw[<- m2,a4] at hk;simp at hk;dsimp only;rw[<- m2,a4] at hk;simp only[↓reduceIte,AS,bj] at hk;rw[Ka];obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(I0 ..).mp hk;simp only[AE] at t;obtain ⟨v,hP⟩:=(Js M target g d p k c.ls c.pz isOr g0).mpr t;apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(U5 M target g d p k c.pz AB g0 y).trans hP⟩;exact inr ⟨v,(U5 M target g d p k c.pz AC g0 y).trans hP⟩
 cases nb
 . simp only[ah,aj,↓reduceIte] at o ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))))
   . dsimp only[g8];have q0:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:c.ws.length<=k+3:=by omega
     have k2:beq (b8 c.ws) d=AC/\U3 M d p (shiftRight p 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (a8 c.ws)=AC:=by
      cases a4:beq (b8 c.ws) d;rw[<- m2,a4] at o;simp at o
      refine ⟨rfl,?_⟩;rw[<- m2,a4] at o;simp only[↓reduceIte,AS,bj] at o;obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(I0 ..).mp o;simp only[AE] at t;obtain ⟨v,hP⟩:=(Jy M target g d p k c.ls c.pz isOr b3).mpr t;unfold U3;apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(U7 M target g d p k c.ws.length c.pz AB rfl b3 y).trans hP⟩;exact inr ⟨v,(U7 M target g d p k c.ws.length c.pz AC rfl b3 y).trans hP⟩
     by_cases h1:c.ws.length=1
     . simp only[beq_eq.mpr h1,I8 target h1,d0,k2.1];exact k2.2
     . simp only[n6 h1,k2.1];exact k2.2
   . exact d3 (beq_eq.mp h4) o
 . simp only[ag,ak] at o ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))))
   . rw[h4] at o;simp only[ac,↓reduceIte,any_append,AS,bj,ad] at o;have q0:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
     have b3:c.ws.length<=k+3:=by omega
     cases h3:beq c.ws.length (succ (succ (succ k)))
     . have v0:c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
       cases h2:beq (succ c.ws.length) (succ (succ (succ k)))
       . dsimp only[g8];have v1:succ c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
         have f0:succ c.ws.length < k+3:=by omega
         have i0:O8 M d p (shiftRight p 5) (succ (succ (succ k))) c.ws.length (b8 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 c.ws)=AC:=by
          unfold O8;rw[h6,ad];rcases o with hB | hU
          . left;rw[v3];obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(I0 ..).mp hB;simp only[AE] at t;obtain ⟨v,hP⟩:=(Kh M target g d p k c.ls c.pz isOr f0).mpr t;apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(V5 M target g d p k c.ws.length c.pz AB rfl f0 y).trans hP⟩;exact inr ⟨v,(V5 M target g d p k c.ws.length c.pz AC rfl f0 y).trans hP⟩
          . right;exact Cf g p (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i b3 (ble_eq.mpr (by omega)).symm
             (fun _ _ r hr=>by rw[<- hr];exact B7 M target g d p k _ _ _ (by omega))
             (fun _ _ _ r hr=>by rw[<- hr];exact B7 M target g d p k _ _ _ (by omega)) hU
         by_cases h1:c.ws.length=1
         . simp only[beq_eq.mpr h1,I8 target h1,d0];exact i0
         . simp only[n6 h1];exact i0
       . dsimp only[g8];have a2:c.ws.length=k+2:=by have:=beq_eq.mp h2;omega
         have c2:(u4 M d p (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M target g d p (k+2) AB s.ls s.pz s.ws)=AC ->
           w9 M d p (b8 c.ws) c.ls c.pz AC (fun e1 e0 l2 l1=>r5.fMono e1 e0 (succ (succ k)) l2 l1) r5.fTight (a8 c.ws)=AC:=fun hU =>
          Cf g p (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i b3 (ble_eq.mpr (by omega)).symm
           (fun e1 e0 r hr=>by have hf:=B7 M target g d p k e1 e0 r (by omega);rw[hr,a2] at hf;exact hf)
           (fun _ _ _ r hr=>(B6 M target g d p k _ _ r (by omega)).1) hU
         have c3:∀ (b2:aa),b2=beq (b8 c.ws) d->(o5 M d p AC (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M target g d p (k+2) AC s.ls s.pz s.ws)=AC ->
           ∃ j a m b e,c.ws=j.reverse++a::(m.reverse++b::e)/\∃ isOr:aa,m7 c.ls a.tt b.tt (g1 p isOr a b).tt=AC /\
            (v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)=AC \/
             (p5 M target g d p k c.pz b2 isOr a b c.ws (e5 j m e)=AC /\
             (b2=AC\/j8 d (g1 p isOr a b::a::e5 j m e)=AC\/j8 d (g1 p isOr a b::b::e5 j m e)=AC))):=fun b2 p0 hB=>by
          obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(I0 ..).mp hB;simp only[AE] at t;rw[F5] at t;dsimp only at t
          simp only[n6 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),
           f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at t
          obtain ⟨v,c0,hf,k3⟩:=t;refine ⟨j,a,m,b,e,y,isOr,v,?_⟩;rcases k3 with ⟨_,d1,hn⟩ | ⟨_,e4,t0,l3,c1,hn⟩ | ⟨_,e3,t6,l3,c1,hn⟩ | ⟨_,m0,b0,hn⟩
          . left;unfold v4;simp only[af];exact ⟨⟨⟨d1,c0⟩,hf⟩,hn⟩
          . right;refine ⟨by unfold p5;simp only[af,ad];exact ⟨c0,inl (inl (inr ⟨⟨⟨⟨⟨t0,e4⟩,l3⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩
          . right;refine ⟨by unfold p5;simp only[af,ad];exact ⟨c0,inl (inr ⟨⟨⟨⟨⟨t6,e3⟩,l3⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩
          . right;have l0:d5 AB (g1 p isOr a b::a::b::e5 j m e)=lor (b8 c.ws) (g1 p isOr a b).s0:=by rw[By,<- y]
            have t3:a ∈ c.ws:=by rw[y];simp
            have t2:b ∈ c.ws:=by rw[y];simp
            have j0:b8 c.ws=d:=eH isOr i t3 t2 (beq_eq.mp (by rwa [<- l0]));have p1:b2=AC:=by rw[p0,beq_eq.mpr j0]
            have h0eq':lor d (g1 p isOr a b).s0=d5 AB (g1 p isOr a b::a::b::e5 j m e):=by rw[<- j0,<- l0]
            refine ⟨by unfold p5;simp only[af,ad];exact ⟨c0,inr ⟨⟨⟨⟨p1,m0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p1⟩
         have a0:∀ b2 isOr a b r,v4 M target g d p k c.pz isOr a b c.ws r=AC->p5 M target g d p k c.pz b2 isOr a b c.ws r=AC:=fun b2 isOr a b r hd=>by
          unfold v4 at hd;unfold p5;simp only[af,ad] at hd ⊢;obtain ⟨⟨⟨hb,c0⟩,hf⟩,h5⟩:=hd;exact ⟨c0,inl (inl (inl ⟨⟨hb,hf⟩,h5⟩))⟩
         have b1:∀ {isOr a b j m e w},c.ws=j.reverse++a::(m.reverse++b::e)->w ∈ e5 j m e->l5 (d^^^e8 c.ws) w=AB ->
           ¬ (j8 d (g1 p isOr a b::a::e5 j m e)=AC\/j8 d (g1 p isOr a b::b::e5 j m e)=AC):=fun y hw hv hd=>by
          rcases hd with r1 | i0
          . rw[Je f i y (inl rfl) hw hv] at r1;cases r1
          . rw[Je f i y (inr rfl) hw hv] at i0;cases i0
         unfold Ea;cases a4:beq (b8 c.ws) d
         . dsimp only[Nat.add];rw[Lo];cases hf:c.ws.filter (fun w=>!l5 (xor d (e8 c.ws)) w) with
           | nil =>
            rw[h6,ad];rcases o with hB | hU
            . left;rw[v3];apply (y9 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;have hK:=a3.elim (a0 AB isOr a b _) And.left;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(q2 M target g d p k c.pz AB AB a2 y (by simp)).trans hK⟩;exact inr ⟨v,(q2 M target g d p k c.pz AB AC a2 y (by simp)).trans hK⟩
            . exact inr (c2 hU)
           | cons u1 s0=>cases s0 with
            | nil =>
             dsimp only;rw[h6,ad];rcases o with hB | hU
             . left;rw[Lb,v3];apply (y9 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;refine ⟨j,a,m,b,e,y,?_⟩
               have z:AA (AA (v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)) (p5 M target g d p k c.pz AB isOr a b c.ws (e5 j m e)) (beq b.tt u1.tt)) (p5 M target g d p k c.pz AB isOr a b c.ws (e5 j m e)) (beq a.tt u1.tt)=AC:=by
                rcases a3 with hd | ⟨hk,h0 | b4⟩
                . cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact a0 AB isOr a b _ hd
                . cases h0
                . have s1:beq a.tt u1.tt=AC\/beq b.tt u1.tt=AC:=by
                   by_contra hnot;push Not at hnot;have e2:=bt.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 y (I6 y e2.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e2.2) b4
                  rcases s1 with u0 | d1;rw[u0];exact hk;rw[d1];cases beq a.tt u1.tt<;>exact hk
               cases isOr
               . left;refine ⟨v,?_⟩;dsimp only[y6,i4];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at z ⊢ <;>
                 first | exact (x8 M target g d p k c.pz AB a2 y).trans z | exact (q2 M target g d p k c.pz AB AB a2 y (by simp)).trans z
               . right;refine ⟨v,?_⟩;dsimp only[y6,i4];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at z ⊢ <;>
                 first | exact (x8 M target g d p k c.pz AC a2 y).trans z | exact (q2 M target g d p k c.pz AB AC a2 y (by simp)).trans z
             . exact inr (c2 hU)
            | cons u2 k1 =>
             have k0:w9 M d p (b8 c.ws) c.ls c.pz AC (fun e1 e0 l2 l1=>r5.fMono e1 e0 (succ (succ k)) l2 l1) r5.fTight (a8 c.ws)=AB:=by
              have r0:((u1::u2::k1).map J.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map J.tt);have e2:=bt.mp (hf ▸ (by simp:u1 ∈ u1::u2::k1));have p2:=bt.mp (hf ▸ (by simp:u2 ∈ u1::u2::k1));exact dO i e2.1 p2.1 (fun he=>(aF.mp r0).1 (by simp[he])) (by simpa using e2.2) (by simpa using p2.2)
             have hB:=o.elim id fun hU=>by have:=c2 hU;rw[k0] at this;cases this
             obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AB a4.symm hB;cases k1 with
             | nil =>
              dsimp only;rw[Lc,v3];apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
              have z:AA (AA (v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)) (AA (v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)) (p5 M target g d p k c.pz AB isOr a b c.ws (e5 j m e)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)) (p5 M target g d p k c.pz AB isOr a b c.ws (e5 j m e)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AC:=by
               rcases a3 with hd | ⟨hk,h0 | b4⟩
               . cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact a0 AB isOr a b _ hd
               . cases h0
               . have r2:a.tt=u1.tt/\b.tt=u2.tt:=by by_contra hnot;obtain ⟨w,hw,hv⟩:=fB f y (fun w=>!l5 (d^^^e8 c.ws) w) hf hnot;exact b1 y hw (by simpa using hv) b4
                 rw[beq_eq.mpr r2.1,beq_eq.mpr r2.2];exact hk
              cases isOr
              . left;refine ⟨v,?_⟩;dsimp only[v9,i4];cases h1:beq a.tt u1.tt<;>cases o0:beq b.tt u2.tt<;>cases n0:beq a.tt u2.tt<;>cases m1:beq b.tt u1.tt<;>simp only[h1,o0,n0,m1] at z ⊢ <;>
                first | exact (x8 M target g d p k c.pz AB a2 y).trans z | exact (q2 M target g d p k c.pz AB AB a2 y (by simp)).trans z
              . right;refine ⟨v,?_⟩;dsimp only[v9,i4];cases h1:beq a.tt u1.tt<;>cases o0:beq b.tt u2.tt<;>cases n0:beq a.tt u2.tt<;>cases m1:beq b.tt u1.tt<;>simp only[h1,o0,n0,m1] at z ⊢ <;>
                first | exact (x8 M target g d p k c.pz AC a2 y).trans z | exact (q2 M target g d p k c.pz AB AC a2 y (by simp)).trans z
             | cons u3 tl3 =>
              dsimp only;rw[V8,v3];apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
              have hd:v4 M target g d p k c.pz isOr a b c.ws (e5 j m e)=AC:=by
               rcases a3 with hd | ⟨_,h0 | b4⟩;exact hd;cases h0;obtain ⟨w,hw,hv⟩:=eZ f y (fun w=>!l5 (d^^^e8 c.ws) w) hf;exact (b1 y hw (by simpa using hv) b4).elim
              cases isOr;exact inl ⟨v,(x8 M target g d p k c.pz AB a2 y).trans hd⟩;exact inr ⟨v,(x8 M target g d p k c.pz AC a2 y).trans hd⟩
         . rw[h6,ad];rcases o with hB | hU
           . left;rw[v3];apply (y9 ..).2 f;obtain ⟨j,a,m,b,e,y,isOr,v,a3⟩:=c3 AC a4.symm hB;have hK:=a3.elim (a0 AC isOr a b _) And.left;refine ⟨j,a,m,b,e,y,?_⟩;cases isOr;exact inl ⟨v,(q2 M target g d p k c.pz AC AB a2 y (fun _=>beq_eq.mp a4)).trans hK⟩;exact inr ⟨v,(q2 M target g d p k c.pz AC AC a2 y (fun _=>beq_eq.mp a4)).trans hK⟩
           . exact inr (c2 hU)
     . dsimp only[g8];have d2:=beq_eq.mp h3;unfold Dz;rw[h6,ad];rcases o with hB | hU
       . left;obtain ⟨j,a,m,b,e,y,isOr,t⟩:=(I0 ..).mp hB;simp only[AE] at t;rw[F5] at t;dsimp only at t
         simp only[O6 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),C7 (by omega:succ (succ (succ k)) < succ c.ws.length),
          h3,n6 (by omega:succ c.ws.length≠succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at t
         obtain ⟨v,c0,hf,k3⟩:=t;cases a4:beq (b8 c.ws) d
         . rw[V8,v3];apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
           have hD:F8 M target g d p k c.pz isOr a b c.ws (e5 j m e)=AC:=by
            rcases k3 with ⟨d1,o1,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩
            . unfold F8;simp only[af];exact ⟨⟨⟨⟨⟨d1,c0⟩,o1⟩,c1⟩,hf⟩,hn⟩
            . rw[beq_eq.mpr (Jx i y (inl rfl) (isOr:=isOr) (guard:=p) (beq_eq.mp b0))] at a4;cases a4
            . rw[beq_eq.mpr (Jx i y (inr rfl) (isOr:=isOr) (guard:=p) (beq_eq.mp b0))] at a4;cases a4
           cases isOr;exact inl ⟨v,(T9 M target g d p k c.pz AB d2 y).trans hD⟩;exact inr ⟨v,(T9 M target g d p k c.pz AC d2 y).trans hD⟩
         . unfold Cv;apply (y9 ..).2 f;refine ⟨j,a,m,b,e,y,?_⟩
           have hF:F9 M target g d p k c.pz isOr a b c.ws (e5 j m e)=AC:=by
            unfold F9;simp only[af,ad];refine ⟨c0,?_⟩;rcases k3 with ⟨d1,o1,c1,hn⟩ | ⟨e4,b0,hn⟩ | ⟨e3,b0,hn⟩
            . exact inl (inl ⟨⟨⟨⟨d1,(ad ..).mp o1⟩,c1⟩,hf⟩,hn⟩)
            . exact inl (inr ⟨⟨⟨by rwa [T7,C0] at b0,e4⟩,hf⟩,hn⟩)
            . exact inr ⟨⟨⟨by rwa [T7,C0] at b0,e3⟩,hf⟩,hn⟩
           cases isOr;exact inl ⟨v,(U0 M target g d p k c.pz AB d2 y).trans hF⟩;exact inr ⟨v,(U0 M target g d p k c.pz AC d2 y).trans hF⟩
       . right;exact Cf g p (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i b3 (C7 (by omega)).symm
          (fun _ _ r hr=>(B6 M target g d p k _ _ r (by omega)).1) (fun h=>by cases h) hU
   . rw[h4] at o;simp only[↓reduceIte] at o;exact d3 (beq_eq.mp h4) o
lemma hO {M o:ℕ} {m0:ℕ->ab ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (j0:(t.map J.tt).Nodup) (f0:∀ w ∈ t,f6 M q f w) (z2:p6 m0 f (k+3) nb.toNat pz t) (zi:n1 (g3 M) (g7 M) o nb.toNat ls zs (t.map J.tt).toFinset) (xh:zs.length<=k+3) (xq:t.map J.tt≠[o]):∃ (c:i1) (nb':aa),(if !nb||beq t.length (k+4) then d5 AB t=2^q.length - 1/\nb'=AB/\c ∈ o5 M (2^q.length - 1) (j6 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ o5 M (2^q.length - 1) (j6 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ u4 M (2^q.length - 1) (j6 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f6 M q f w)/\p6 m0 f (k+2) nb'.toNat c.pz c.ws/\n1 (g3 M) (g7 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have xf:=o8 zi;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=T5 j0 zi;exact absurd (by simp[hx]) xq
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=j6 f.length;have x4:∀ l < f.length,32<=f3 pz l:=(B5 f.length pz z2.1).mp (I5 u2 j0 f0 z2 xf xh);have hle':k3.length<=k+2:=by simp only[aN] at xh;omega
  have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:j4 (g3 M) (g7 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,f6 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ A9 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold A9;cases chkT
   . simp only[ac,↓reduceIte];cases chkS
     . simp
     . simp[Ca hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[I4 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have a3:∀ d (nw x:J) (r:W J),d5 d (nw::x::r)=y->beq (lor (f9 d nw|||d5 d r) (f9 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i9,<- hc,v7,v7];apply ao;intro i;simp only[an];cases (f9 d nw).testBit i<;>cases (d5 d r).testBit i<;>cases (f9 d x).testBit i<;>rfl
  rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xa,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ |
            ⟨xo,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o8 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=q1 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));have qa:b_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));obtain ⟨wa,zr,rfl⟩:=au.mp d0;obtain ⟨wb,zq,rfl⟩:=au.mp qa;have xj:wa≠wb:=fun he=>xa (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ g3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n1 (g3 M) (g7 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,f6 M q f w)->(g.map J.tt).toFinset=insert z m->d5 d g=y) ->
      ∃ c ∈ o5 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f6 M q f w) /\
        p6 m0 f (k+2) nu_out c.pz c.ws/\n1 (g3 M) (g7 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 zx b3 ze hz' zh s0 hcut_c;have b2:=o8 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BJ;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,ay] using (BJ (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map J.tt:=fun hm=>(aF.mp s1).1 (bR _ hm);have t0:b.tt ∉ r.map J.tt:=(aF.mp (aF.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(aF.mp (aF.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(aF.mp s1).1 (by simp[he]);have zt:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,f6 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=bb.mp hz';have zz:w8 M z t=AC:=Ku b1.2.1 b1.2.2 (fun hm=>u3 (aw.mpr hm));have zv:m7 ls a.tt b.tt z=AC:=kH ls a.tt b.tt z zh
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[ba,bc] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=g1 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:f6 M q f nw:=by
      have xm:shiftRight gd 5=t8 f.length:=fD f.length;cases e<;>(simp only[nw,g1,ac,↓reduceIte,xm] at o0 ⊢;subst o0;first | exact kL d2 p0 | exact lV d2 p0)
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by
      have t6:(t.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by rw[<- t6,<- ze]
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
     have a0:∀ w ∈ g,f6 M q f w:=by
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
     have n0:=dX (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (fC z2 zx) x4 s k1;have a2:p6 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by rw[<- bu J.tt,<- bs r1,e1,bm e0];omega
     have c1:b0&&&gd=gd:=I5 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[B5 f.length d1 e2];intro l hl;have y0:=(B5 f.length b0 a2.1).mp c1 l hl;have e4:=x9 d2;have w0:=x9 p0
      have xb:∀ j < f.length,31<=f3 d1 j:=fun j hj=>by
       have hq:f3 d1 j+f3 nw.c j=f3 pz j+f3 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((x9 e3).2 j hj).1;omega
      have hsub_le:f3 b0 l<=f3 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(o7 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xb j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(o7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xb j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have zf:=o7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xb j hj;have h2:=(e4.2 j hj).1;omega)
         have xn:=o7 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xb j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[xn.2 l hl,zf.2 l hl];omega
      omega
     have x0:d5 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (d5 d l0)) (d5 d l1)) (d5 d a1)=d5 d r:=by simp[r,A7,bd]
     have xe:⟨z,b0,g⟩ ∈ p3 M y gd d (k+3) t.length ls pz t a b (f9 d a) (f9 d b) (lor (lor 0 (d5 d l0)) (d5 d l1)) r a1 e:=by
      unfold p3;have hpor':m7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[j3,i9,<- o0] using zv
      have hfr':(if e then G5 M z t else G1 z t)=AC:=by cases e<;>simp only[↓reduceIte,ac];exact eB zz;exact eK zz
      have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=hH (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,g1] using h1
      have r5:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zw:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have u:lor (lor (lor (lor 0 (d5 d l0)) (d5 d l1)) (d5 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=f9 d nw|||d5 d r:=by
       rw[k2,i9,be];cases e<;>cases d<;>rfl
      rw[zw,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za]
      simp only[hfr',ag,ac,↓reduceIte,bh]
      have w2:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (f9 d nw|||d5 d r) (f9 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||y7 y (d5 d r) nw.s0 nw.a0 x.s0 x.a0) then A9 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have h5:=a3 d nw x r x0
       have xk:(!(d&&beq (succ t.length) (k+3))||y7 y (d5 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases xi:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ag,ak];obtain ⟨rfl,h1⟩:=ae.mp xi;have:=beq_eq.mp h1;exact fT hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,h5,xk,Bool.or_true,BX,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have h5:beq (f9 d nw|||d5 d r) y=AC:=by simpa[beq_eq,v7] using x0
        have xl:(!(d&&beq t.length (k+3))||(beq (lor (d5 d r) nw.s0) y||beq (lor (d5 d r) nw.a0) y))=AC:=by
         cases xi:d&&beq t.length (k+3)
         . simp
         . simp only[ag,ak];obtain ⟨rfl,h0⟩:=ae.mp xi;have:=beq_eq.mp h0;exact fS hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,h5,xl,BX,↓reduceIte]
        exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
      . exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,BX,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)
     have n:⟨z,b0,g⟩ ∈ o5 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zd:⟨z,b0,g⟩ ∈ o5 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply eM l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show e5 (l0.reverse++[]) l1.reverse a1=r from by simp[e5,r]]
       cases e;exact inl xe;exact inr xe
      rwa [<- b3] at zd
     exact ⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases c0 with h0 | hm | xg;exact inl h0
     . simp only[ba,bc] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr xg))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n1 (g3 M) (g7 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,f6 M q f w)->(g.map J.tt).toFinset=insert z m->d5 d g=y) ->
      ∃ c ∈ o5 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,f6 M q f w) /\
        p6 m0 f (k+2) nu_out c.pz c.ws/\n1 (g3 M) (g7 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun zm xc xd=>by
     obtain ⟨l0,l1,a1,b3 | b3⟩:=jV zr zq xj
     . exact go zm b3 hs hz g0 xc xd
     . exact go zm b3 (by rw[hs,Finset.pair_comm]) (jI M wa.tt wb.tt ▸ hz) (by tauto) xc xd
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have zn:d5 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | b4
       . cases nb;exact Cd hp f0 xf;simp at hnb0
       . exact I4 hp j0 f0 xf xh (beq_eq.mp b4)
      have h4:n1 (g3 M) (g7 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | b4
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp b4
         have hwr:t.length<=m.card+2:=by
          rw[<- bu J.tt,<- bs j0,hs];have:=bz ({wa.tt,wb.tt}:ab ℕ) m;have:=cl wa.tt {wb.tt};simp at this;omega
         exact eE k0 (by rw[bm e0];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Cd hp a0 (e1 ▸ o8 h4));exact ⟨c,AB,by simp[x3,zn,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have zj:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>N1 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[zj,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at xo
    | true =>
     have h4:n1 (g3 M) (g7 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o8 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=q1 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map J.tt:=aw.mp (hs ▸ bo _ (by simp));obtain ⟨a,zo,rfl⟩:=au.mp d0;have b1:=bb.mp hz;have z1:z=M^^^a.tt:=bc.mp b1.1
     have zp:t.length<=k+3:=by
      rw[<- bu J.tt,<- bs j0,hs];have:=bz ({a.tt}:ab ℕ) m;rw[bw] at this;omega
     have zz:w8 M z t=AC:=Ku b1.2.1 b1.2.2 (fun hm=>u3 (aw.mpr hm));have zu:D2 ls a.tt z=AC:=jU ls a.tt z (by rcases c0 with h0 | hm | xg;exact inl h0;exact inr (inl (bc.mp hm));exact inr (inr xg));obtain ⟨l0,a1,b3⟩:=BA zo;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[b3];exact BJ
     have v0:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map J.tt:=(aF.mp v0).1;have r0:(r.map J.tt).Nodup:=(aF.mp v0).2;have zt:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=f0 a zo;have o1:∀ w ∈ r,f6 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:f6 M q f nw:=by subst z1;exact kM (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have t6:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by rw[<- t6,<- hs]
      simp only[ba,AW,bc,aw] at he;constructor
      . intro hv;have zy:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zy) (fun hr=>⟨hr,zy⟩)
      . rintro ⟨hv,zy⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zy) id
     let s:aa:=decide (a.tt ∈ m);have n0:=eC (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map J.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
     let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c
     have i0:(g.map J.tt).Nodup:=by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ac]
      . exact aF.mpr ⟨m1,r0⟩
      . exact aF.mpr ⟨by simp[nw,a4,m1],aF.mpr ⟨u1,r0⟩⟩
     have a0:∀ w ∈ g,f6 M q f w:=fun w hw=>by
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
     have c1:b0&&&gd=gd:=I5 u2 i0 a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[B5 f.length (pz - a.c) e2];intro l hl;have y0:=(B5 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0
      . exact y0
      . have e4:=x9 d2;have zf:=o7 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[zf.2 l hl] at y0;omega
     have q0:d5 AB g=y:=Cd hp a0 (e1 ▸ x1);have k2:lor (lor 0 (d5 AB l0)) (d5 AB a1)=d5 AB r:=by simp[r,A7]
     have xp:⟨z,b0,g⟩ ∈ G6 M y gd (k+3) t.length ls pz t a (lor 0 (d5 AB l0)) r a1:=by
      unfold G6
      simp only[show D2 ls a.tt (xor M a.tt)=AC from by simpa[w3,<- z1] using zu,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w8 M (xor M a.tt) t=AC from by simpa[w3,<- z1] using zz,
       ag,ac,↓reduceIte,bh]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (d5 AB l0)) (d5 AB a1)) a.a0=f9 AB nw|||d5 AB r from by rw[k2,i9,be];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢
      . left;simp[ble_eq.mpr zp,show beq (f9 AB nw|||d5 AB r) y=AC from by simpa[beq_eq,v7] using q0]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have h5:beq (lor (f9 AB nw|||d5 AB r) a.s0) y=AC:=a3 AB nw a r q0;simp only[r2,y1,h5,BX,↓reduceIte,BR];rfl
     have zl:⟨z,b0,g⟩ ∈ u4 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zd:⟨z,b0,g⟩ ∈ u4 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=fY l0 [] 0 a1 _ (by simpa[r] using xp)
      rwa [<- b3] at zd
     have zk:beq t.length (k+4)=AB:=n6 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[zk,zl,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩
lemma Km {M target:ℕ} {avM_fn:ℕ->ab ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,f6 M pairs lanes w)->p6 avM_fn lanes k r.toNat pz i->n1 (g3 M) (g7 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->f7 M target (M^^^target) (2^pairs.length - 1) (j6 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=T5 e d;cases r<;>simp[f7,G3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . exact Ce e (o8 d) f
   . exact Ce e (o8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . exact Ki e (fun w hw=>(o w hw).sub) c1 b2 (o8 d) f
    . exact Ki e (fun w hw=>(o w hw).sub) c1 b2 (o8 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=q1 (o8 d);rw[bs e,bu] at hc;omega
    have q:∀ l < lanes.length,32<=f3 pz l :=
     (B5 lanes.length pz m.1).mp (I5 a0 e o m (o8 d) f)
    apply gA (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ad];by_cases hg:i.map J.tt=[target]
    . left;simp[G3,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=hO hp a0 e o m d f hg;unfold m3;simp only[B0];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (d5 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AS,bj,bp];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ac,↓reduceIte,any_append,AS,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def C5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*C5 tt rest
def C6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*C6 tt rest
lemma eS (e:ℕ) (c:W (ℕ×ℕ)):O9 (C5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[C5],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C5;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[aN,ce,cf];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q4];simp only[AY]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*C5 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,j3] using j
    | succ l =>
     rw[q3]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*C5 e d)/64 =
       C5 e d:=by omega
     rw[m];simpa[AZ] using h.2 l (cs g)
lemma eT (e:ℕ) (c:W (ℕ×ℕ)):O9 (C6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[C6],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C6;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[aN,ce,cf];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q4];simp only[AY]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*C6 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,j3] using j
    | succ l =>
     rw[q3]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*C6 e d)/64 =
       C6 e d:=by omega
     rw[m];simpa[AZ] using h.2 l (cs g)
lemma O5 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,f6 M f c w) (h:g.length<=63):g6 g < 64^c.length/\∀ l < c.length,f3 (g6 g) l=j2 g l/\j2 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g6,j2,V6],by simp[j2]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,f6 M f c x:=fun x r=>p x (bR _ r);have ⟨n,k⟩:=q o (by simp only[aN] at h;omega);have e:=x9 m
  have j:=Bx c.length w.c (g6 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aN] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change f3 (w.c+g6 d) l=f3 w.c l+j2 d l /\
   f3 w.c l+j2 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j5:ℕ:=36
def c6:ℕ:=68719476735
def i2:ℕ:=19415170293
lemma jK:c6=2^j5 - 1:=by decide +kernel
lemma D9 (r:ℕ):c6.testBit r=decide (r < j5):=by rw[jK,ap]
def Lm:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def mU (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def C9:W (W aa):=Lm.map mU
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ie (M:ℕ):ab ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ l4 (g3 M) (g7 M) (i2&&&M) k 1 (Ie M)
def J7 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (u6 e w.tt)&&beq w.hi (u5 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (C5 w.tt d)&&beq w.b (C6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (t8 d.length) w.c)
def L3 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=u6 e w
 let hi:=u5 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=C5 w d
 let b:=C6 w d
 let c:=lor a b
 let nc:=xor (t8 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def y3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then y3 xs d else y3 xs (x::d)
lemma V4 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:J7 M d c w=AC):f6 M d c w:=by
 unfold J7 at h;simp only[af,cb,beq_eq,j3,i9,w3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact eS w.tt c
 . rw[p];exact eT w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def i3 (J:W (W aa)) (i:ℕ):ℕ:=z9 (J.map fun w=>w.getD i AB)
lemma gK (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cm,BT];cases J[r]?<;>simp
lemma z4 (J:W (W aa)) (i r:ℕ):(i3 J i).testBit r=(J.getD r []).getD i AB:=by rw[i3,Cy,gK]
lemma Dk {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cm,cn h,Option.getD_some];exact bv h
lemma Dj {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BE h]
lemma gM {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cm];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BE (by simp;omega),BE (by omega)]
lemma gL {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Lf (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cm,BT];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Eb {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):i3 (J.map (fun w=>step w g)) i=i3 J i:=by
 apply ao;intro r;rw[z4,z4,Lf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[gM (by rw[c _ (Dk h)];exact d)]
 . simp only[h,↓reduceIte];rw[Dj (co h)]
lemma hW {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):i3 J i=0:=by
 apply ao;intro r;rw[z4,cg];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Dk h)];exact d)
 . rw[Dj (co h)];rfl
lemma jY {J:W (W aa)} (hN:J.length=j5) (i r:ℕ) (hr:j5<=r):(i3 J i).testBit r=AB:=by rw[z4,Dj (by omega)];rfl
lemma Lk {x:ℕ} (c:∀ r,j5<=r->x.testBit r=AB):x&&&c6=x:=by apply ao;intro r;rw[al,D9];by_cases h:r < j5<;>simp[h];exact c r (co h)
lemma Ln {x:ℕ} (c:∀ r,j5<=r->x.testBit r=AB):x|||c6=c6:=by apply ao;intro r;rw[an,D9];by_cases h:r < j5<;>simp[h];exact c r (co h)
def Ee (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma C8 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j5) (g:Gate) (z:ℕ) (c:∀ r,(r < j5->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j5<=r->z.testBit r=AB)):i3 (J.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[z4,Lf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=gL (w:=J.getD r []) (g:=g);rw[d _ (Dk h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Lq:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def z6 (gs:W Gate):ℕ:=(gs.filter fun g=>Lq g.op).length
lemma dV (C:Circuit):z6 C.gates=PEqualNP.NotBracket.notCount C:=by unfold z6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma iA {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j5) (av:ab ℕ) (c:∀ i,j7 c6 av (i3 J i)) (g:Gate) (hg:Ee g):∃ z,(j7 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ g3 c6 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g7 c6 a))/\i3 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=jY o;have s:∀ r,j5<=r->c6.testBit r=AB:=fun r f=>by rw[D9];simp;omega
 have hmk':∀ r,r < j5->c6.testBit r=AC:=fun r f=>by rw[D9];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),C8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),C8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),C8 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i3 J i,inl (c i),C8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z4,GateOp.eval],m i r⟩
  . refine ⟨i3 J i,inl (c i),C8 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z4,GateOp.eval],m i r⟩
  . refine ⟨c6^^^i3 J i,?_,C8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c6^^^i3 J i=0
        . exact inl (inl e)
        . by_cases d:c6^^^i3 J i=c6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i3 J i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,z4,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨i3 J i&&&i3 J j,?_,C8 t o _ _ ?_⟩
    . by_cases e:i3 J i&&&i3 J j=0
      . exact inl (inl e)
      . by_cases d:i3 J i&&&i3 J j=c6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bg,Lk (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Lk (m i)];exact c i
            . by_cases he:i3 J i=i3 J j
              . left;rw[he,cd];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z4,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨i3 J i|||i3 J j,?_,C8 t o _ _ ?_⟩
    . by_cases e:i3 J i|||i3 J j=0
      . exact inl (inl e)
      . by_cases d:i3 J i|||i3 J j=c6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,be,Ln (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,ck];exact c i
            . rw[a0,Ln (m i)] at d;exact absurd rfl d
            . by_cases he:i3 J i=i3 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,bb.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z4,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c6^^^i3 J i,?_,C8 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c6^^^i3 J i=0
        . exact inl (inl e)
        . by_cases d:c6^^^i3 J i=c6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,i3 J i,l,bb.mpr ⟨ct _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,z4,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def P2 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma jC (c:W Gate):∀ J,P2 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[P2]
 | cons g c d=>intro J;show P2 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma jD (gs:W Gate) (hg:∀ g ∈ gs,Ee g)
  (m:i2≠0) (l:i2≠c6) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ab ℕ),(∀ w ∈ J,w.length=L)->J.length=j5 ->
   (∀ i,j7 c6 av (i3 J i))->∀ o,i3 (P2 gs J) o=i2 ->
   l4 (g3 c6) (g7 c6) i2 gs.length (z6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=iA hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=au.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j5:=by simp[hN]
  have e:z6 gs<=z6 (g::gs):=by
   unfold z6;rw[AQ];split_ifs<;>simp
  rw[aN];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j7 c6 av (i3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Eb hl g hi];exact d i
    exact inl (F6 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j7 c6 (insert z av) (i3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Eb hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     F6 (ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j7 c6 (insert z av) (i3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bL _ _))
     . rw[Eb hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:z6 (g::gs)=z6 gs+1:=by
     unfold z6;rw[AQ,ite_eq_left (by simp[Lq,j])];simp
    have h:z6 (g::gs) - 1=z6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (bR _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma lW:C9.length=j5:=by decide +kernel
lemma Lp:∀ w ∈ C9,w.length=12:=by decide +kernel
lemma N2:i2≠0/\i2≠c6/\i2&&&c6=i2:=by decide +kernel
lemma kC:(AH 12).all (fun i=>let x:=i3 C9 i
 beq x 0||beq x c6||(a6.map (fun u=>land u c6)).contains x)=AC:=by decide +kernel
lemma kB:z9 (Lm.map (fun p=>(19415170293:ℕ).testBit (6*p.1.val+p.2.val)))=i2:=by decide +kernel
def V0 (i j w:Nat):Nat:=T1 (CA 2 i) fun pi=>T1 (CA 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q4L (i j w:Nat):V0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold V0;rw[Ek,Ek,X8,X8];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma fH (i j w k:Nat):(V0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q4L];by_cases e:i=j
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
def n5:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>V0 i j (n5 xs w)
def Cq:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Cq xs)
lemma N0 (c:W (Nat×Nat)) (w k:Nat):(n5 c w).testBit k=w.testBit (Cq c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (fH i j _ k).trans (e _)
lemma fF (c:W (Nat×Nat)):Function.Injective (n5 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Cq c).surjective k;simpa only[N0] using congrArg (fun z:Nat=>z.testBit j) d
lemma fE (c:W (Nat×Nat)) (a b:Nat):n5 c (a&&&b)=n5 c a&&&n5 c b:=by apply ao;intro j;simp only[N0,al]
lemma fP (c:W (Nat×Nat)) (a b:Nat):n5 c (a|||b)=n5 c a|||n5 c b:=by apply ao;intro j;simp only[N0,an]
lemma fG (c:W (Nat×Nat)) (a b:Nat):n5 c (a^^^b)=n5 c a^^^n5 c b:=by apply ao;intro j;simp only[N0,ar]
lemma eU (c:W (Nat×Nat)):n5 c 0=0:=by apply ao;intro j;simp[N0]
lemma eF (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):l4 (g3 m) (g7 m) g k nu s->l4 (g3 (n5 i m)) (g7 (n5 i m)) (n5 i g) k nu (s.image (n5 i)):=by
 let f:=n5 i;have t:Function.Injective f:=fF i;have z0:f 0=0:=eU i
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
      . exact ba.mpr (inl (fE i a b))
      . rcases bc.mp h with rfl;exact ba.mpr (inr (bc.mpr (fP i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=bb.mp q
    refine inr (inr ⟨l,f a,AR f r,f z,bb.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bc.mp c with rfl;exact bc.mpr (fG i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def l8 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a5 (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l4 (g3 M) (g7 M) (i2&&&M) k 1 (l8 M A)
def E3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E3 xs (am/2) else E3 xs (am/2)
def B (am:ℕ):W ℕ:=E3 a6 am
lemma eW {M k:ℕ} (h:d4 M k):a5 M a6 k:=h
lemma Kj {M k:ℕ} (h:a5 M a6 k):d4 M k:=h
lemma jF {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):l8 M A ⊆ l8 M d:=by intro x c;simp only[l8,bb,aw,au] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Jt {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:a5 M c k):a5 M A k :=
 fun d=>e (I7 d (jF h))
lemma eN {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:a5 M c k):a5 M A k :=
 Jt (fun a d=>bl.mp (bk.mp h a d)) e
lemma U8 (L:W ℕ):∀ (d a:ℕ),a ∈ E3 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[E3] at c
 | cons x xs e =>
  intro d a c;simp only[E3] at c;split_ifs at c
  . rcases ax.mp c with rfl | f
    . exact ax.mpr (inl rfl)
    . exact ax.mpr (inr (e _ _ f))
  . exact ax.mpr (inr (e _ _ c))
lemma dW (c:ℕ) {M k:ℕ} (h:d4 M k):a5 M (B c) k :=
 Jt (fun a d=>U8 a6 c a d) h
def a7 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n1 (g3 M) (g7 M) (i2&&&M) 1 0 zs S
lemma Bs {M K:ℕ} {A:W ℕ} (h:a7 M A K []):a5 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=fL g;exact h e S d i (fun _ f=>nomatch f) c
lemma fZ (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a7 M s K e) (z:a7 M A K (w::e)):a7 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases ax.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[l8,bb,aw,au] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def P4 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=x5 M d (AH j5)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (y3 raw []).map (L3 e f)
def C4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=x5 M d (AH j5)
 beq (land M c6) M &&
 beq d (land i2 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (j6 e.length) &&
 beq j (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i2 p.1) 0&&!beq (land i2 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (J7 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def f5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=x5 M d (AH j5)
 beq (land M c6) M &&
 beq d (land i2 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (j6 e.length) &&
 beq i (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i2 p.1) 0&&!beq (land i2 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m5 (M d f g:ℕ):aa :=
 let e:=x5 M d (AH j5)
 beq (land M c6) M &&
 beq d (land i2 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def d6 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (j6 d.length) &&
 beq f (l6 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i2 p.1) 0&&!beq (land i2 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma d8 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:m5 M c d j=AC) (i:d6 M f g K e=AC):f5 M c d j f g K e=AC:=by unfold f5;unfold m5 at h;unfold d6 at i;simp only[af] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma fU (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):C4 M c f i g h K e d A=(f5 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (J7 M (x5 M c (AH j5)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ky:∀ (d c:W ℕ) (y:ℕ),y ∈ y3 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[y3]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bl.mp e;rw[y3,ite_eq_left e,f,ax];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[y3,ite_eq_right e,f,ax,ax];tauto
lemma fV:∀ (d c:W ℕ),c.Nodup->(y3 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[y3];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[y3,ite_eq_left e];exact f c h
  . rw[y3,ite_eq_right e];exact f _ (aF.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma mT (c d:W (ℕ×ℕ)) (w:ℕ):(L3 c d w).tt=w:=rfl
lemma jA (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (L3 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[br,e,mT]
lemma Lh (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(m4 M c d A).map J.tt=y3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 jA _ _ _
lemma hZ {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):J7 M c d (L3 c d y)=AC:=by unfold J7 L3;simp only[e,g,f,ah,BZ,BW]
lemma Lg {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ m4 M c d A):∃ x ∈ A,w=L3 (x5 M c (AH j5)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m4,au] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Ky _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bt,au,af,
  cb] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Cm {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:f5 M c e i f g K d=AC):C4 M c e i f g K d (m4 M c d A) A=AC:=by
 rw[fU,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Lh];exact fV _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Lg l;exact hZ (by rw[j3,j3,bf,cd]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((m4 M c d A).map J.tt).contains (land x M))=AC
   rw[Lh];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Ky _ _ _).mpr;left;simp only[bt,au,af,cb];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Lg l;exact bl.mpr (au.mpr ⟨x,j,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=jG d c
lemma eV {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a7 M A K c):a7 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma dP {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:a5 M A K):a7 M A K d:=by intro zs S e f _ c;exact h (I7 (V1 (Jq (o8 c)) e (le_refl 1)) f)
lemma Kw {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:C4 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>P4 M k0 l&&B3 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n1 (g3 M) (g7 M) c 1 0 zs (l.map J.tt).toFinset):a7 M A K k0:=by
 unfold C4 at h2
 simp only[af,cb,beq_eq,ble_eq,j3,w3,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=x5 M c (AH j5)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Cr M c (AH j5)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i2&&&p.1:=by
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
 have i:∀ w ∈ l,f6 M g d w:=fun w hw =>
  V4 (zb w (bt.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aw,au,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[l8,bb,aw,au] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=au.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n1 (g3 M) (g7 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o8 hpor'
 have h3:l.length<=K+1:=by
  have:=q1 htr';rw[bs b0,bu] at this;omega
 have t2:=T8 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=O5 i (by omega)
 have b1:=o7 d.length (l6 K d) (g6 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p6 (fun M'=>l8 M' A) d K 1 (o - g6 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cm,cn e];exact bv e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,l8 (d.getD f (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bt.mp hw).1;obtain ⟨u,b2,p2⟩:=au.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bf,bg M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have h5:(o - g6 l)&&&m=m:=by
  rw[l2];exact I5 (avM_fn:=fun M'=>l8 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=N1 v i htr';rw[hl,E1] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j5,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[cg];by_cases h4:b < j5
      . by_cases a0:M.testBit b=AC
        . exact cv.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cv.mpr a0;rw[j,al,s1,bi]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,D9] at this;simp[h4] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,D9] at this;simp[h4] at this;exact this
        rw[j,al,a0,bi]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Cg,O3,BG,au,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:B3 k1 m o K l=AC:=by
  unfold B3;simp only[zi,ah,ai,af,ble_eq,beq_eq,j3];refine ⟨⟨⟨h3,h5⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact N1 v i htr'
    . simp only[ag];exact I4 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ca v b0 i htr' t h
    . rfl
 have k2:P4 M k0 l=AC:=by
  simp only[P4,bk,j3,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact aw.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>P4 M k0 l&&B3 k1 m o K l) :=
  bt.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma eG {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:C4 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (k2:B3 e1 m g K e=AC->!f7 M c b1 e1 m K AC 0 (sub g (g6 e)) e=AC):a7 M A K A:=by
 unfold C4 at h4
 simp only[af,cb,beq_eq,ble_eq,j3,w3,
  decide_eq_true_eq,bk,ad,bl] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have h5:c≠M:=fun he=>by simp[he] at m1
 let r:=x5 M c (AH j5)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Cr M c (AH j5)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i2&&&p.1:=by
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
 have j:∀ w ∈ e,f6 M r d w:=fun w hw=>V4 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,aw,au,bt,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[l8,bb,aw,au] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=au.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n1 (g3 M) (g7 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o8 hpor'
 have k0:e.length<=K+1:=by
  have:=q1 htr';rw[bs k,bu] at this;omega
 have r1:=T8 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=O5 j (by omega)
 have b0:=o7 d.length (l6 K d) (g6 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p6 (fun v2=>l8 v2 A) d K 1 (g - g6 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cm,cn f];exact bv f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,l8 (d.getD i (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=au.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bf,bg M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g6 e)&&&m=m:=by
  rw[d1];exact I5 (avM_fn:=fun v2=>l8 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=N1 o j htr';rw[hl,E1] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j5,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply ao;intro b;rw[cg];by_cases k1:b < j5
      . by_cases a1:M.testBit b=AC
        . exact cv.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bi]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,D9] at this;simp[k1] at this;exact this
        rw[s,al,a1,bi]
     have u3:∃ b < j5,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply h5;apply ao;intro b;by_cases k1:b < j5
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cv.mpr a1;rw[s,al,p0,bi]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[al,D9] at this;simp[k1] at this;exact this
        rw[s,al,a1,bi]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Cg,O3,BG,au,bt,List.mem_range,
       af,cb]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:B3 e1 m g K e=AC:=by
  unfold B3;simp only[zd,ah,ai,af,ble_eq,beq_eq,j3];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ah];exact N1 o j htr'
    . simp only[ag];exact I4 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Ca o k j htr' y h
    . rfl
 have h1:=Km (avM_fn:=fun v2=>l8 v2 A) t2 h5 o t K AC 0
  (g - g6 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !f7 M c b1 e1 m K AC 0 (g - g6 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma F4 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:f5 M c e i f g K d=AC) (l:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:([⟨0,sub g (g6 (m4 M c d A)),m4 M c d A⟩]:W i1).all (fun s=>!f7 M c e i f K AC s.ls s.pz s.ws)=AC):a7 M A K A :=
 eG (Cm j) l (fun _=>by simpa using h)
lemma eJ {K m:ℕ} (d:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC) (h:a7 c6 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n1 (g3 c6) (g7 c6) i2 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have f:=bk.mp d x (U8 a6 m x e);simpa[af,j3,and_assoc] using f
 have j:i2&&&c6=i2:=N2.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=aw.mp e;have f:=c i;exact bb.mpr ⟨aw.mpr (au.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact aw.mpr e
lemma c5 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:a5 M c k):a5 M A k:=eN h d
lemma c8 (c:ℕ) {M k:ℕ} (h:d4 M k):a5 M (B c) k:=dW c h
lemma b9 {M k:ℕ} (h:d4 M k):a5 M a6 k:=h
lemma e7 {M k:ℕ} (h:a5 M a6 k):d4 M k:=h
lemma f2 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a7 M d K c) (f:a7 M A K (w::c)):a7 M A K c:=fZ w e g f
lemma f1 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a7 M A K c):a7 M A K d:=eV e h
lemma P6 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:a5 M A K):a7 M A K c:=dP c h
lemma k8 {M K:ℕ} {A:W ℕ} (h:a7 M A K []):a5 M A K:=Bs h
lemma N {a b:aa} (h:(a&&b)=AC):a=AC:=(af a b ▸ h).1
lemma O {a b:aa} (h:(a&&b)=AC):b=AC:=(af a b ▸ h).2
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def W7 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ji {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ W7 M A<->x ∈ l8 M A:=by
 simp only[W7,l8,bt,au,bb,aw,
  af,cb,j3]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cv.mpr (fun h=>e (beq_eq.mp h)),cv.mpr (fun h=>d (beq_eq.mp h))⟩
def V (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (n5 xs M) M'&&beq (n5 xs (land i2 M)) (land i2 M')&&(W7 M A).all (fun x=>(W7 M' A').contains (n5 xs x))
lemma Z {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:U e M f A g=AC) (h:a5 f g k):a5 M A k:=by unfold U at c;simp only[af,beq_eq,j3,bk,bl] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=eF e M (i2&&&M) k 1 (l8 M A) l;rw[o,m] at hb';apply h;apply I7 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Ji.mp (d x (Ji.mpr j))
lemma Ck:∀ (c:W ℕ) (m:ℕ),c.Nodup->(E3 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[aF] at e
  unfold E3
  split_ifs
  . rw[aF]
    exact ⟨fun d=>e.1 (U8 c (m/2) x d),Ck c (m/2) e.2⟩
  . exact Ck c (m/2) e.2
def i5 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c6) M_sub&&!beq (land i2 M_sub) 0&&!beq (land i2 M_sub) M_sub&&ble K ((A.filter (fun u=>h8 M_sub u)).length+K_sub)
lemma i7 {M_sub K_sub K m:ℕ} (s:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC) (c3:a6.Nodup) (c:i5 M_sub K_sub K (B m)=AC) (hL:a5 M_sub (B m) K_sub):a7 c6 (B m) K (B m):=by
 unfold i5 at c;simp only[af,cb,beq_eq,ble_eq,j3] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i2&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i2&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i2&&&c6=i2:=N2.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bk.mp s x (U8 a6 m x hx);simpa[af,j3,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[l8,bb,aw,au] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact aw.mpr o
  . intro hx;have o:=aw.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o8 l
 have g:∀ t ∈ (B m).toFinset,j7 M_sub (l8 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=aw.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Jj j c2 c1 zs 1 (B m).toFinset (l8 M_sub (B m)) b2 g;have v:(B m).Nodup:=Ck a6 m c3
 have f:((B m).toFinset.filter (fun w=>h8 M_sub w=AC)) =
   ((B m).filter (fun w=>h8 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h8 M_sub w=AC)).card =
   ((B m).filter (fun w=>h8 M_sub w)).length:=by
  rw[f,bs (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (V1 d1 d (le_refl 1))
def J2 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i1
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i1) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i1) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j8 e l) (beq len K))
       (beq (d5 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AF (motive:=fun _=>W i1) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i1)
       (AA (motive:=fun _=>W i1) []
        (J2 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i1) []
       (T1 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i1) []
         (T1 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i1) []
           (J2 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def y5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i1:=J2 h e K g M d (J8 AC d) 0 f 0 []
lemma hQ (d c:W J):g6 (d++c)=g6 d+g6 c:=by
 induction d with
 | nil=>simp[g6]
 | cons w e ih=>change w.c+g6 (e++c)=(w.c+g6 e)+g6 c;omega
lemma Bt {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,f6 M c e w) (r:ℕ) (j:c.length<=r):(d5 d g).testBit r=AB:=by
 rw[m9];simp only[BD];intro w h;have i:=Li (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,al,i,bi];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Jr {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,f6 M c e w) (h:d5 AB g=2^c.length - 1):d5 AC g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m9,bp] at o;obtain ⟨w,j,d⟩:=o;rw[m9,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Bt f r i,ap];simp[l]
lemma Jf {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,f6 M c d w) (g:∀ w ∈ f,f6 M c d w) (e:d5 AC (l++p)=2^c.length - 1):lor (d5 AC l) (d5 AC f)=2^c.length - 1:=by
 apply ao;intro r;change ((d5 AC l)|||(d5 AC f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,A7,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[m9,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(d5 AC f).testBit r=AC:=by
      rw[m9,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Bt h r j,Bt g r j,ap];simp[q]
lemma eR {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,f6 M l c w) (s:∀ w ∈ q,f6 M l c w) (v:(p++q).length<=K+1) (hg:(l6 K c - g6 (p++q))&&&j6 c.length=j6 c.length):(l6 K c - g6 p)&&&j6 c.length=j6 c.length:=by
 have y:=T8 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,f6 M l c w:=fun w hw=>by
  rcases bh.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=O5 o (by omega);have i:=O5 m (by simp at v;omega)
 have h:=o7 c.length (l6 K c) (g6 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=o7 c.length (l6 K c) (g6 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cm,cn d];exact bv d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[B5 c.length _ h.1] at hg;rw[B5 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:j2 p e<=j2 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[j2]
  | cons w ws ih=>simp only[ca,j2];exact Nat.add_le_add_left ih _
 omega
lemma Jg {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,f6 M d lanes w)->P4 M c3 (c.reverse++l2)=AC->B3 (2^d.length - 1) (j6 lanes.length) (l6 K lanes) K (c.reverse++l2)=AC->(⟨0,l6 K lanes - g6 (c.reverse++l2),c.reverse++l2⟩:i1) ∈ J2 (2^d.length - 1) (j6 lanes.length) K c3 M s (J8 AC s) c.length (l6 K lanes - g6 c.reverse) (d5 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold B3 at v;simp only[af,cb,ble_eq,beq_eq,j3] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:d5 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jr t l
  unfold J2
  have h0:(!c.isEmpty&&beq (d5 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (j8 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (d5 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[n9];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,l6 K lanes - g6 c.reverse,c.reverse⟩:i1) ∈
   AA (motive:=fun _=>W i1) [] [⟨0,l6 K lanes - g6 c.reverse,c.reverse⟩]
    (AA
     (AA AC (j8 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (d5 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,f6 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:f6 M d lanes w:=t w (BF _ (List.mem_cons_self));have i:∀ x ∈ s,f6 M d lanes x:=fun x hx=>t x (BF _ (bR _ hx))
  have k1:∀ x ∈ c.reverse++l2,f6 M d lanes x:=fun x hx=>by
   rcases bh.mp hx with ha | hl
   . exact g x ha
   . exact t x (BF _ (z.subset hl))
  have h:=v;unfold B3 at h;simp only[af,cb,ble_eq,beq_eq,j3] at h
  have m:d5 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jr k1 l
  rw[hJ AC (w::s)];unfold J2;simp only[bh];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[br,aF] at h4;rw[AL,bh] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (d5 AC c.reverse) (d5 AC s)=2^d.length - 1 :=
    Jf hsub' g i m
   simp only[a1,j,BZ]
   have hnd':((c.reverse++s).map J.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map J.tt)
   have hwf':∀ x ∈ c.reverse++s,f6 M d lanes x:=fun x hx=>by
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
   have d3:g6 (w::c).reverse=g6 c.reverse+w.c:=by
    rw[az,hQ];change g6 c.reverse+(w.c+0)=_;omega
   have e2:sub (l6 K lanes - g6 c.reverse) w.c =
     l6 K lanes - g6 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,f6 M d lanes x:=fun x hx=>by
    rw[az,bh,BR] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,f6 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(l6 K lanes - g6 (w::c).reverse)&&&j6 lanes.length =
     j6 lanes.length:=by
    apply eR o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (d5 AC c.reverse) w.s1=d5 AC (w::c).reverse:=by
    rw[az,A7];change (d5 AC c.reverse)|||w.s1=(d5 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (d5 AC (w::c).reverse) (d5 AC s)=2^d.length - 1:=by
    apply Jf hsub' o i;rw[q];exact m
   simp only[y,n9,↓reduceIte,Ek,e2,j3,a2,BZ,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[az,ay] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,f6 M d lanes x:=by
    simpa[az,ay] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma fQ {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:C4 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,a5 p.1 A (p.2 - 1)) (k1:(y5 c2 j f K k2 M m).all (fun s=>!f7 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a7 M A K k2:=by
 have m1:=b2;unfold C4 at b2
 simp only[af,cb,beq_eq,ble_eq,j3,w3,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=x5 M d (AH j5)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Cr M d (AH j5)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (g3 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i2&&&p.1:=by
   rw[l1,bf,bg M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,f6 M a1 c w:=fun w hw=>V4 (x w hw);apply Kw m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bt.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - g6 l,l⟩:i1) ∈ y5 c2 j f K k2 M m:=by
  unfold y5;rw[d3,r,t]
  have h1:=Jg p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g6,d5] using h1
 have c3:∀ w ∈ l,f6 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o8 d2
 have p1:l.length<=K+1:=by
  have:=q1 htr';rw[bs e1,bu] at this;omega
 have o0:=T8 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=O5 c3 (by omega)
 have z:=o7 c.length (l6 K c) (g6 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p6 (fun t2=>l8 t2 A) c K 1 (f - g6 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cm,cn e];exact bv e
  have h5:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,l8 (c.getD g (0,0)).1 A,by omega,cu _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=au.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bf,bg M _,h5.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bb.mpr ⟨aw.mpr (au.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Km (avM_fn:=fun t2=>l8 t2 A) s0 r2 h3 o K AC 0
  (f - g6 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - g6 l,l⟩ c1;change !f7 M d a2 c2 j K AC 0 (f - g6 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:f5 M c f i e g K d=AC) (m:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:(y5 i e g K j M (m4 M c d A)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):a7 M A K j :=
 fQ (Cm l) m h
lemma f8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:f5 M c f i e g K d=AC) (l:∀ p ∈ d,a5 p.1 A (p.2 - 1)) (h:(y5 i e g K [] M (m4 M c d A)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):a5 M A K :=
 Bs (d9 j l h)
lemma o9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:f5 M c f i e g K d=AC) (m:∀ p ∈ d,d4 p.1 (p.2 - 1)) (h:(y5 i e g K [] M (m4 M c d a6)).all (fun s=>!f7 M c f i e K AC s.ls s.pz s.ws)=AC):d4 M K :=
 Kj (f8 j (fun p l=>eW (m p l)) h)
abbrev D1 (cell target ngoal m60 guard k:ℕ) (s:i1):aa :=
 !f7 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev P0 (cell target ngoal m60 guard k:ℕ) (q:aa×i1):aa :=
 !f7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (y5 M60 GD BI K req M (m4 M T L A)).all (D1 M T NG M60 GD K)
lemma gQ {K v t:ℕ} {g:W ℕ} (b0:f5 c6 i2 t v 0 0 K []=AC) (y:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC) (a2:(y5 v 0 0 K [] c6 (m4 c6 i2 [] a6)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a7 c6 (B m) K (B m)):d4 c6 K:=by
 have c:=Cm (A:=a6) b0;have a0:=c;unfold C4 at c
 simp only[af,cb,beq_eq,ble_eq,j3,w3,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=x5 c6 i2 (AH j5)
 have i:∀ w ∈ m4 c6 i2 [] a6,f6 c6 r [] w :=
  fun w hw=>V4 (k w hw)
 apply Kj;apply Bs;apply Kw a0 a9;intro l hl zs hz hp;obtain ⟨d,j⟩:=bt.mp hl;have p:l.Sublist (m4 c6 i2 [] a6):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - g6 l,l⟩:i1) ∈
   y5 v 0 0 K [] c6 (m4 c6 i2 [] a6):=by
  unfold y5
  have h1:=Jg (lanes:=[]) b1 (fun _ h=>by cases h)
   (m4 c6 i2 [] a6) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,j6,l6] using z)
  rw[q];simpa[g6,d5,j6,l6] using h1
 have h:=bk.mp a2 ⟨0,0 - g6 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact eJ y (a1 m hm) zs hz hp
abbrev cw:=[(22906406208,9)]
abbrev cx:=[(25087967255,10)]
abbrev cy:=[(58902405120,10)]
abbrev cz:=[(31632656192,11)]
abbrev da:=[(31632656192,10)]
abbrev db:=[(20724842496,8)]
abbrev dc:=B 4031
abbrev dd:=B 4091
abbrev de:=B 3967
abbrev df:=B 3583
abbrev dg:=B 3839
abbrev dh:=B 4063
abbrev di:=B 2047
abbrev dj:=B 4094
abbrev dk:=B 4079
abbrev dl:=B 4087
abbrev dm:=B 4093
abbrev dn:=B 3999
abbrev dp:=B 3071
abbrev dq:=B 4029
abbrev dr:=B 2043
abbrev ds:=B 3963
abbrev dt:=B 3067
abbrev du:=B 3835
abbrev dv:=B 2031
abbrev dw:=B 4027
abbrev dx:=B 4015
abbrev dy:=B 2015
abbrev dz:=B 3966
abbrev ea:=B 3951
abbrev eb:=B 3935
abbrev ec:=B 3039
abbrev ed:=B 4030
abbrev ee:=B 3807
abbrev ef:=B 3551
abbrev eg:=B 4023
abbrev eh:=B 3965
abbrev ei:=B 3831
abbrev ej:=B 2046
abbrev ek:=B 3582
abbrev el:=B 2039
abbrev em:=B 3823
abbrev en:=B 3579
abbrev eo:=B 3567
abbrev ep:=B 3837
abbrev er:=B 3581
abbrev es:=B 3055
abbrev et:=B 2045
abbrev eu:=B 3838
abbrev ev:=B 3959
abbrev ew:=B 3575
abbrev ex:=B 3070
abbrev ey:=B 3063
abbrev ez:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fa:=67645734912
abbrev fb:=1056964608
abbrev fc:=34905131040
abbrev fd:=17452565520
abbrev fe:=4363141380
abbrev ff:=16515072
abbrev fg:=0x820820820820820820820820820820820820820820820820820820820820820
abbrev fh:=0xfffffffffffffffffffffffff
abbrev fi:=0x7fffffffffffffff
abbrev fj:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fk:=1090785345
abbrev fl:=8726282760
abbrev fm:=0x20820820820820820820820820820820820820820820820
abbrev fo:=2181570690
abbrev fp:=68719218687
abbrev fq:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fs:=59992965175
abbrev ft:=31632656192
abbrev fu:=25081939415
abbrev fv:=31632656221
abbrev fw:=51266718703
abbrev fx:=0xfffffffffffffff
abbrev fy:=49304306442
abbrev fz:=28998108891
abbrev ga:=0x7ffffffff
abbrev gb:=33814218719
abbrev gc:=25087967255
abbrev gf:=68719214655
abbrev gg:=19415170293
abbrev gh:=0x20820820820
abbrev gi:=0x7fffffffffffffffffffffffffffffffffff
abbrev gj:=25087968704
abbrev gk:=0x820820820
abbrev gl:=0xffffffffffffffff
abbrev gm:=67628687422
abbrev gn:=0x7ffffffffffffffffffffffff
abbrev gp:=33814218688
abbrev gq:=27269529625
abbrev gr:=0x820820820820820820820820820820820820820820820820
abbrev gu:=59993190400
abbrev gv:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gw:=65446874880
abbrev gx:=58888031670
abbrev gy:=0x20820820
abbrev gz:=0x820820
abbrev ia:=7516193223
abbrev ib:=11814043659
abbrev ic:=0x820820820820
abbrev ie:=55848209664
abbrev ig:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ii:=33806219231
abbrev ij:=29451091995
abbrev ik:=22906406208
abbrev il:=0xfffffffff
abbrev im:=56706993408
abbrev io:=19414912245
abbrev ip:=7633633728
abbrev iq:=0x20820820820820
abbrev ir:=59992968640
abbrev it:=20719861779
abbrev iu:=16110060495
abbrev iv:=22900901184
abbrev iw:=22554084672
abbrev ix:=46903590955
abbrev iy:=29451091968
abbrev iz:=28998107163
abbrev ja:=23991418902
abbrev jb:=0x20820
abbrev jc:=64340627195
abbrev jd:=41439725952
abbrev je:=357827904
abbrev jf:=57996214326
abbrev jg:=41439725990
abbrev jh:=41439723558
abbrev ji:=19411240149
abbrev jj:=62292230202
abbrev jk:=60144222264
abbrev jl:=41449840640
abbrev jm:=40580153346
abbrev jn:=27269529600
abbrev jo:=22906404864
abbrev jp:=19412811829
abbrev jq:=13962052429
abbrev jr:=11814088715
abbrev js:=460064475
abbrev jt:=0xfffff
abbrev ju:=0x820820820820820820820
abbrev jv:=49031676682
abbrev jw:=42540625920
abbrev jx:=40802191782
abbrev jy:=26850099225
abbrev jz:=17266902101
abbrev ka:=14365754120
abbrev kb:=2884299
abbrev kc:=374867328
abbrev kd:=60144451640
abbrev ke:=45812812416
abbrev kf:=45108166698
abbrev kg:=24702091287
abbrev kh:=23622320150
abbrev ki:=20719862995
abbrev kj:=18538823697
abbrev kk:=17266902080
abbrev kl:=14365754112
abbrev km:=0x820820820820820820
abbrev kn:=7518027783
abbrev ko:=5670699266
abbrev kp:=3221225667
abbrev kq:=2235042021
abbrev kr:=0x20820820820820820
abbrev ks:=425984025
abbrev kt:=64356089915
abbrev ku:=42540466215
abbrev kv:=31632654336
abbrev kw:=30541987840
abbrev kx:=30541873152
abbrev ky:=29444014107
abbrev kz:=24702092736
abbrev la:=23997186048
abbrev lc:=22554084693
abbrev ld:=11998593024
abbrev lf:=7635468736
abbrev lg:=7518028231
abbrev lh:=749734656
abbrev li:=596377635
abbrev lj:=369100182
abbrev lk:=7635468288
abbrev ll:=64440241980
abbrev lm:=6444023814
abbrev ln:=58902187392
abbrev lp:=55629840435
abbrev lq:=54539059250
abbrev lr:=49304305674
abbrev lu:=40580153344
abbrev lv:=39258687744
abbrev lw:=38168309795
abbrev lx:=27269632000
abbrev ly:=27269531200
abbrev lz:=27262977600
abbrev ma:=26850100800
abbrev mb:=23997186070
abbrev md:=22906406229
abbrev me:=22906404885
abbrev mf:=20724843712
abbrev mg:=20406075411
abbrev mh:=19414908981
abbrev mi:=19329975505
abbrev mj:=16106189775
abbrev ml:=0xffffffffffffffffffffffff
abbrev mm:=0x820820820820820820820820
abbrev mn:=494143325
abbrev mo:=425985600
abbrev mq:=119275968
abbrev mr:=0x3fffffffffffff
abbrev ms:=9668133386
abbrev mt:=7516192775
abbrev mu:=6544687104
abbrev mv:=3271557123
abbrev mw:=698613801
abbrev mx:=65446871100
abbrev my:=596520995
abbrev mz:=494143296
abbrev na:=49404185518
abbrev nd:=425984000
abbrev nf:=42530245095
abbrev ng:=41439879206
abbrev nh:=41439879168
abbrev ni:=36507224226
abbrev nj:=33814216735
abbrev nl:=31625172800
abbrev nm:=255591360
abbrev nn:=25087967232
abbrev np:=22906490880
abbrev nq:=20724842496
abbrev nr:=19414910165
abbrev ns:=187433664
abbrev nt:=16106128335
abbrev nv:=14399308554
abbrev nx:=14394852106
abbrev ny:=0x9e7a29a28a279e79e8a278e78e89638e28a59659659659669a69a69a69a8a28
abbrev nz:=766774080
abbrev oa:=647498112
abbrev ob:=5641601280
abbrev oc:=511182750
abbrev od:=323747859
abbrev oe:=119275520
abbrev og:=0xffffffff
abbrev oh:=3933135
abbrev oi:=3408717
abbrev oj:=85197120
abbrev ok:=62174527488
abbrev ol:=62159588928
abbrev oo:=60144451584
abbrev oq:=58902183990
abbrev os:=56707206400
abbrev ot:=55848206336
abbrev ou:=49085153325
abbrev ov:=48230301706
abbrev ow:=48196748032
abbrev ox:=45108338730
abbrev oy:=40812150822
abbrev oz:=40359055360
abbrev pc:=27262976025
abbrev pe:=22554170688
abbrev pf:=21810380820
abbrev pg:=20724920320
abbrev ph:=20724842515
abbrev pk:=20719939603
abbrev pl:=20719861760
abbrev pm:=20401094675
abbrev pn:=19413037056
abbrev po:=19412812992
abbrev pp:=19398385716
abbrev pr:=18538824768
abbrev ps:=17250126848
abbrev pt:=11814044363
abbrev pu:=11811160075
abbrev pv:=0x600641682
abbrev pw:=3407885
abbrev py:=766774125
abbrev ra:=647498150
abbrev rb:=477218560
abbrev rc:=391906775
abbrev rd:=385877463
abbrev re:=9817030656
abbrev rf:=786627
abbrev rg:=7516221895
abbrev rh:=5675155712
abbrev ri:=12061614
abbrev rj:=11537196
abbrev rk:=11012778
abbrev rl:=0x9a59679e79e79e8a28a28a28a28a259659a69a68628e38e3
abbrev rm:=0x279e3a279e79e39a69a69a69a69a69a69a69a68e38e28a2
abbrev rn:=62174761017
abbrev ro:=58902405120
abbrev rp:=56706990080
abbrev rq:=53700198450
abbrev rr:=53435633664
abbrev rs:=50175934510
abbrev rt:=45801802368
abbrev ru:=45097159338
abbrev rv:=45097156650
abbrev rx:=39738146853
abbrev ry:=39493566722
abbrev rz:=38664290304
abbrev sc:=31146116957
abbrev sd:=30534647836
abbrev se:=29444124699
abbrev sf:=23628087318
abbrev sg:=23628087296
abbrev sh:=22900987200
abbrev si:=19414910144
abbrev sj:=19411367125
abbrev sk:=19394464948
abbrev sl:=16361718720
abbrev sn:=15032442894
abbrev so:=14399308544
abbrev sp:=11998638080
abbrev sq:=10070786048
abbrev sr:=0x6006416c3
abbrev ss:=0x3ffff
abbrev su:=0x228a2
abbrev sv:=0x1405d28de
abbrev sw:=698616384
abbrev sx:=664537575
abbrev sy:=637536678
abbrev s2:=528222175
abbrev s3:=51118272
abbrev s4:=323749075
abbrev s5:=0x2802011c22431842c55925138988197da85b79c8dd
abbrev s6:=7518028224
abbrev s7:=1835015
abbrev s8:=68719218624
abbrev s9:=66588246078
abbrev ta:=61069066296
abbrev tb:=60144455168
abbrev tc:=60144225792
abbrev td:=58902183936
abbrev te:=57996217782
abbrev tf:=57811402805
abbrev tg:=55848422656
abbrev th:=54525952050
abbrev ti:=53687091250
abbrev tj:=53435433009
abbrev tk:=51266911168
abbrev tm:=47982837804
abbrev tn:=46903767083
abbrev tp:=45097331370
abbrev tq:=42540468672
abbrev tr:=40812153254
abbrev ts:=40358903845
abbrev tu:=40349206848
abbrev tv:=38168309760
abbrev tw:=38168166435
abbrev tx:=32715694110
abbrev ty:=31632773120
abbrev tz:=30534533120
abbrev ua:=29451093696
abbrev ub:=27924103168
abbrev uc:=27263078425
abbrev ud:=27262976000
abbrev ue:=26850201625
abbrev uf:=26850099200
abbrev ug:=26178748416
abbrev uh:=22900901205
abbrev ui:=22554083328
abbrev uj:=19412811797
abbrev uk:=11995709440
abbrev ul:=0x680801504712893799
abbrev um:=0x6006416826c3
abbrev uo:=0x2802011c22431845925138988197da85b79c
abbrev uq:=0x1442ca5d675c
abbrev ur:=738200320
abbrev ut:=715655808
abbrev uu:=698784320
abbrev uv:=698781737
abbrev uw:=503318430
abbrev ux:=391905303
abbrev uy:=2884288
abbrev uz:=221511680
abbrev va:=0x9a69a68e38a29659679e4924a269a6861
abbrev vb:=0x820820820820820820820820820820820
abbrev vc:=0x28020124318459251389881985b79c69f
abbrev vd:=9666072576
abbrev ve:=7635468295
abbrev vf:=6543114246
abbrev vg:=5675155458
abbrev vh:=3271557312
abbrev vi:=3222011907
abbrev vj:=0x229e79a79e79e38e39668e29649248a6
abbrev vk:=0x20820820820820820820820820820820
abbrev vl:=6817434
abbrev vm:=1835456
abbrev vn:=11012736
abbrev vo:=11010090
abbrev vp:=0x70168260528718b59951a49d89f7a3
abbrev vq:=0x2802011c21845925138988197da79c
abbrev vr:=872418560
abbrev vs:=698781696
abbrev vt:=596520960
abbrev vu:=579477504
abbrev vv:=562434048
abbrev vw:=469878556
abbrev vx:=469763840
abbrev vy:=426086425
abbrev vz:=426086400
abbrev wc:=391906752
abbrev wd:=357827925
abbrev we:=323825664
abbrev wf:=119275527
abbrev wg:=67628437438
abbrev wh:=65431146300
abbrev wi:=63250108090
abbrev wj:=62292233914
abbrev wk:=62174764608
abbrev wl:=62174760960
abbrev wm:=62174527545
abbrev wn:=62159585337
abbrev wo:=61083746360
abbrev wp:=59992965120
abbrev wq:=57811619840
abbrev wr:=57811406144
abbrev wt:=56706993460
abbrev wu:=55848206388
abbrev wv:=51254397935
abbrev ww:=50164067246
abbrev wx:=50164067200
abbrev wy:=50164064302
abbrev wz:=50163878830
abbrev xb:=49392315310
abbrev xc:=47994374912
abbrev xd:=47949284106
abbrev xe:=46892321515
abbrev xf:=45812809728
abbrev xg:=45009338378
abbrev xh:=44996493834
abbrev xi:=44975783944
abbrev xj:=44975783936
abbrev xk:=44736708618
abbrev xl:=43662705152
abbrev xm:=42960158760
abbrev xn:=42540466176
abbrev xo:=41449687462
abbrev xp:=41449687424
abbrev xq:=40802347430
abbrev xr:=40580153600
abbrev xt:=40546598912
abbrev xu:=40307523584
abbrev xv:=40273969152
abbrev xw:=39233519616
abbrev xx:=36285186050
abbrev xy:=35987263488
abbrev xz:=33806092255
abbrev ya:=30534533148
abbrev yc:=28998108864
abbrev yd:=27263080000
abbrev ye:=27263078400
abbrev yf:=26850201600
abbrev yg:=25776193536
abbrev yh:=24702092759
abbrev yi:=23991420310
abbrev yj:=23628088704
abbrev yk:=22554169344
abbrev yl:=19412815040
abbrev ym:=19346751537
abbrev yn:=19346751505
abbrev yo:=19346751488
abbrev yp:=19344655552
abbrev yq:=19344654385
abbrev yr:=19344133361
abbrev yu:=19328926912
abbrev yv:=17264804949
abbrev yw:=17264804928
abbrev yx:=17198845952
abbrev yy:=17198743569
abbrev yz:=17198743552
abbrev za:=15267323904
abbrev zb:=14365753344
abbrev zd:=14180156224
abbrev ze:=13958906634
abbrev zf:=13958644557
abbrev zg:=11998593728
abbrev zh:=11811205835
abbrev zi:=11811160779
abbrev zj:=10104340490
abbrev zk:=10104340480
abbrev zl:=10070786056
abbrev zm:=0x8a2925965
abbrev zn:=0x40c38d5925138988197da8dd71e
abbrev zo:=0x180243284
abbrev zp:=0x1402c65d2
abbrev zq:=0x100286592
abbrev zr:=0x8680968b0521d47d56571588db
abbrev zt:=9961510
abbrev zu:=7341852
abbrev zv:=2396736
abbrev zw:=1835463
abbrev zx:=9663938570
abbrev zy:=7633662407
abbrev zz:=7633633735
abbrev L0:=7633633280
abbrev L6:=5373165824
abbrev L9:=51118083
abbrev St:=3271569408
abbrev aa0:=3221237763
abbrev aa1:=2233102336
abbrev aa2:=2231372005
abbrev aa3:=2216321024
abbrev aa4:=2151153861
abbrev aa5:=2150107264
abbrev aa6:=1380188160
abbrev aa7:=11534380
abbrev aa8:=0x9a69a69229269a18668a5966
abbrev aa9:=0x8e8a288e3a22924964924a28
abbrev ab0:=0x1402c65d28de
abbrev ab1:=0x1402c644c8de
abbrev ab2:=783813550
abbrev ab3:=738380588
abbrev ab4:=738200364
abbrev ab5:=732695275
abbrev ab6:=721423083
abbrev ab7:=704645802
abbrev ab8:=637692326
abbrev ab9:=503441310
abbrev ac0:=486541149
abbrev ac1:=477103872
abbrev ac2:=443025050
abbrev ac3:=440664586
abbrev ac4:=436209306
abbrev ac5:=426088000
abbrev ac6:=323825683
abbrev ac7:=323747840
abbrev ac8:=100688256
abbrev ac9:=0x9a5922864924924962924
abbrev ad0:=0x9248618618618a28a28a2
abbrev ad1:=0x8a59659658e38a28a2965
abbrev ad2:=0x54977a3
abbrev ad3:=0x10260670868a792894816
abbrev ad4:=8915106
abbrev ad5:=7079643
abbrev ad6:=5767190
abbrev ad7:=2396169
abbrev ad8:=0x218669a68619249229a3
abbrev ad9:=0x20820820820820820820
lemma i6:a6.all (fun x=>(Nat.land x c6==x)&&(x != 0)&&(x != c6))=AC:=by decide +kernel
lemma i8:a6.Nodup:=by decide +kernel
abbrev dL:List (ℕ×ℕ):=[]
abbrev dM:List (ℕ×ℕ):=[]
abbrev dN:=[(ia,6)]
abbrev bV:List (ℕ×ℕ):=[]
abbrev bW:=[(od,6)]
abbrev bX:List (ℕ×ℕ):=[]
abbrev bY:List (ℕ×ℕ):=[]
abbrev bZ:=[(L9,4)]
abbrev cA:=[(rd,7),(wd,7),(s4,7),(lj,6),(je,6),(kc,6),(ux,7),(5768598,6),(mq,6),(zw,6),(5506389,5),(117440967,5)]
abbrev cB:List (ℕ×ℕ):=[]
abbrev cC:List (ℕ×ℕ):=[]
abbrev cD:=[(L0,5),(oe,5)]
abbrev cE:List (ℕ×ℕ):=[]
abbrev cG:=[(s6,6),(ia,7),(kp,5),(455,5),(rf,5),(kn,7),(lm,5),(1573254,5),(s7,5)]
abbrev cH:=[(kg,9)]
abbrev cI:List (ℕ×ℕ):=[]
abbrev cJ:=[(vo,5),(rv,5)]
abbrev cK:=db
abbrev cL:=[(mf,9)]
abbrev Lz:=[(s3,5),(oj,5),(vm,5)]
abbrev Ma:=[(mq,8)]
abbrev Mb:=[(10750528,5)]
abbrev Mc:=[(rv,5),(kf,7),(jk,6),(ti,5)]
abbrev Md:=cw
abbrev Me:=cw
abbrev Mf:=[(iv,6),(je,6),(jo,6),(iw,6)]
abbrev Mg:=[(ik,8),(ip,6),(lk,6),(jo,6),(ac7,5),(oe,5),(nq,7)]
abbrev Mh:=[(ad4,5),(vn,5),(vo,5)]
abbrev Mi:=[(it,8)]
abbrev Mj:=db
abbrev Mk:=[(s7,5),(pm,5),(kn,6)]
abbrev Ml:=[(nq,7),(lk,6),(oe,5),(pm,5),(kj,5),(it,7),(kg,8)]
abbrev Mm:=[(s6,6),(yj,5)]
abbrev Mn:=[(me,8)]
abbrev Mo:=[(ik,8)]
abbrev Mp:List (ℕ×ℕ):=[]
abbrev Mq:=[(ui,5),(kx,6),(jo,6),(14180155392,5),(tz,5)]
abbrev Mr:=[(pw,5),(kj,5),(1311045,5),(oi,7),(jy,6),(md,9),(gq,8)]
abbrev Ms:=cw
abbrev Mt:=[(rf,5)]
abbrev Mu:=[(pr,5),(oj,5),(5370020160,5),(je,7),(iv,7)]
abbrev Mv:=cw
abbrev Mw:=cw
abbrev Mx:=cw
abbrev My:=[(je,6),(221512512,7),(mo,6),(ma,6),(ik,8),(nd,5),(uz,5),(pr,5)]
abbrev Mz:=da
abbrev Na:=[(nq,7),(s3,5),(pr,5)]
abbrev Nb:=db
abbrev Nc:=[(nq,7),(ld,7),(ud,5),(nd,5),(ac7,5),(uk,5)]
abbrev Nd:=[(mf,8),(mo,6),(uy,5),(pr,5),(vh,5),(ns,7),(ma,6),(iy,9)]
abbrev Nf:=[(jy,6),(od,6),(kj,5),(iy,9),(it,7),(ib,7),(2883595,5),(ks,6)]
abbrev Ng:=[(31632654365,10),(ft,10)]
abbrev Nh:=[(re,5),(nd,5)]
abbrev Ni:=[(jn,8)]
abbrev Nj:=[(jn,8)]
abbrev Nk:=[(jy,7),(ks,7)]
abbrev Nl:=[(gq,9),(ly,9)]
abbrev Nm:=[(kv,9)]
abbrev Nn:=[(mz,9)]
abbrev No:=[(iw,8)]
abbrev Np:=[(je,8)]
abbrev Nq:=[(iw,7),(ac1,6),(vx,5),(je,7),(oj,5),(ui,5),(kv,8)]
abbrev Nr:=[(455,5),(L0,5),(jh,7),(ia,7),(117440960,5),(ip,7),(jx,7),(38168168675,8)]
abbrev Ns:=[(kb,7),(ad7,5),(798723,5),(zv,5)]
abbrev Nt:=[(kp,5),(vl,7),(kb,7),(20406076627,8),(yc,8)]
abbrev Nu:=[(iz,9)]
abbrev Nv:=[(mg,8)]
abbrev Nw:=[(mg,7),(ib,6),(yc,8),(kp,5),(rf,5),(19332071442,5)]
abbrev Nx:=[(ft,10),(mn,10)]
abbrev Ny:=[(kv,9)]
abbrev Nz:=da
abbrev Oa:=da
abbrev Ob:=[(lk,6),(vf,4),(mv,4),(kn,6),(wf,5)]
abbrev Oc:=[(2359881,4),(mz,8),(wd,7),(zu,6),(ks,6),(oi,6),(494141469,7),(7604061,7)]
abbrev Od:=[(uh,7),(jy,6),(7340060,5),(pw,5),(me,8),(lc,8),(gq,8),(mn,9),(wd,7)]
abbrev Oe:=[(ly,9)]
abbrev Of:=[(kb,7),(ns,7)]
abbrev Og:=[(ks,7),(mo,7)]
abbrev Oh:List (ℕ×ℕ):=[]
abbrev Oi:=[(ia,6),(zf,4),(zi,5)]
abbrev Oj:=[(ab7,4)]
abbrev Ok:=[(mo,6),(ks,6),(od,6),(ns,6),(kb,6),(ac2,7),(s4,7),(6293016,4),(L9,4),(ad5,7),(452986587,5)]
abbrev Ol:=[(iw,6),(zu,6),(mz,8),(ya,5),(iv,6),(jo,6),(oi,6),(je,6),(ks,6),(sc,9),(ik,8),(kx,6),(pc,5),(zf,4)]
abbrev Om:=[(ja,7),(kh,5),(lm,5),(pf,5),(la,7),(sg,5),(21480079380,5),(mu,5)]
abbrev On:=[(iz,9)]
abbrev Oo:=[(ns,7),(vh,5),(s3,5),(uy,5),(9666036288,5)]
abbrev Op:=[(pt,9)]
abbrev Oq:=[(ib,8)]
abbrev Os:=[(jy,6),(kb,7),(ib,7),(uy,5),(pu,5),(rf,5)]
abbrev Ot:=[(oi,7)]
abbrev Ou:=[(ib,6),(jn,8),(iz,9),(ug,5),(ld,6),(ky,8),(27924103194,6)]
abbrev Ov:=cz
abbrev Ow:=[(ft,10),(ua,10),(ns,7),(uy,5),(s3,5),(ip,7),(mq,8)]
abbrev Ox:=[(mv,5),(ib,7),(jn,8),(it,8),(iz,9)]
abbrev Oy:=cz
abbrev Oz:=[(oa,7),(9963904,5),(lv,5),(38664145152,5)]
abbrev Pa:=[(sf,8),(jj,9),(64440238140,9),(kh,5),(ot,5),(ub,5)]
abbrev Pb:=[(528222144,11)]
abbrev Pc:=[(oe,5),(jo,6),(je,6),(nm,9),(nd,5),(ft,10),(gj,10),(uz,5),(uy,5),(ld,7),(iy,9),(ns,7),(uk,5),(ud,5),(s3,5),(vm,5)]
abbrev Pd:=[(ip,8)]
abbrev Pe:=[(ia,8)]
abbrev Pf:=[(ia,7),(lj,7),(ip,7),(ki,7)]
abbrev Pg:=[(ia,7),(ip,7),(ja,7),(mv,5)]
abbrev Ph:=[(yi,7),(ia,7),(ip,7),(kh,5),(kp,5),(mt,5),(455,5)]
abbrev Pi:=[(fu,10)]
abbrev Pj:=[(ip,7),(iv,7),(ia,7),(ki,8)]
abbrev Pk:=[(it,8)]
abbrev Pl:=[(it,7),(mt,4),(pm,5),(kj,5),(455,5),(ia,7)]
abbrev Pm:=[(ki,8),(it,7),(kj,5),(kp,5),(vh,5)]
abbrev Pn:=[(fu,10)]
abbrev Po:=[(s7,5),(pw,5),(rc,9),(od,6),(gc,10),(fv,11),(ib,7),(oh,9),(fz,10),(gp,12),(xz,11)]
abbrev Pp:List (ℕ×ℕ):=[]
abbrev Pq:=[(ad7,5),(vd,4),(aa0,5),(798723,5)]
abbrev Pr:=[(18538893312,5),(vz,6),(yg,5)]
abbrev Ps:=[(30534647808,6),(yk,6),(np,9),(kw,9),(lx,9)]
abbrev Pt:=[(jd,7),(oa,7),(kc,7),(ie,7),(la,7),(im,7)]
abbrev Pu:=[(ib,7),(pu,5),(jq,8),(lg,8)]
abbrev Pv:=[(oh,9)]
abbrev Pw:=[(nn,8),(wc,9),(kc,7),(ln,10),(ot,5),(tq,10),(iw,8)]
abbrev Px:=[(la,7),(iv,6),(ip,6),(wc,9),(mu,5),(iw,7)]
abbrev Py:=[(rp,5),(ik,8),(ie,7),(im,7),(vr,5),(ui,5),(je,7),(40358906176,8)]
abbrev Pz:=[(nn,8),(5768576,5),(wc,9),(ie,7),(im,7),(kc,7),(gj,10),(ln,10),(rp,5),(ot,5),(vr,5),(tq,10),(wr,10)]
abbrev Qa:=[(nh,6),(rz,4),(vu,4)]
abbrev Qb:=[(nh,6)]
abbrev Qc:=[(6543138816,5),(sn,6),(23991509014,8),(sd,8)]
abbrev Qd:=[(rz,4),(vv,4),(xy,4)]
abbrev Qe:=[(nh,6),(xy,4),(rz,4),(vu,4),(vv,4),(tv,6),(vt,6),(jl,8),(oz,7)]
abbrev Qf:=cy
abbrev Qg:=[(kw,9)]
abbrev Qh:=[(kd,9)]
abbrev Qi:=cy
abbrev Qj:=[(ng,9)]
abbrev Qk:=[(jl,8),(ng,8),(ox,8),(kw,8),(sd,8),(oo,6),(45097328682,6)]
abbrev Ql:=[(lw,9),(my,9),(ac6,9),(mj,10),(tk,12),(gm,12)]
abbrev Qm:=[(xo,11)]
abbrev Qn:=[(nj,12)]
abbrev Qo:=[(gf,13)]
abbrev Qp:List (ℕ×ℕ):=[]
abbrev Qq:=[(iw,7)]
abbrev Qr:=[(th,6)]
abbrev Qs:=[(lm,5),(kh,5),(sg,5),(mu,5),(pf,5),(gj,10),(fv,11),(lf,8),(13962051597,6),(ja,8),(kz,8),(jq,8)]
abbrev Qt:=[(nj,12)]
abbrev Qu:=[(33294123039,11)]
abbrev Qv:=cz
abbrev Qw:=[(ij,11)]
abbrev Qx:=[(kn,6),(ij,10),(lf,8),(lg,8),(iz,8),(ja,7),(gj,10),(mb,9),(iw,6),(jq,7),(kv,9),(sc,9),(yh,9),(kh,5),(mv,5),(pf,5),(kj,5),(ld,6),(sg,5),(mu,5),(fu,10)]
abbrev Qy:=[(gb,13)]
abbrev Qz:=[(ij,11)]
abbrev Ra:=[(na,10),(ab2,10)]
abbrev Rb:=[(ib,6),(nt,7),(oh,8),(jq,7)]
abbrev Rc:=[(uw,7),(mo,7),(oc,9),(ks,7),(oi,6),(oh,8),(nm,8)]
abbrev Rd:=[(mw,7)]
abbrev Re:=[(ld,6),(ib,6),(kf,6),(mw,7)]
abbrev Rf:=[(800852975,11),(na,9),(ou,9),(ix,9),(sl,9),(iu,9)]
abbrev Rg:=[(ra,9),(tq,10)]
abbrev Rh:=[(lf,9),(lg,9)]
abbrev Ri:=[(nm,9),(iu,10)]
abbrev Rj:=[(42540468711,11)]
abbrev Rk:=[(ra,9)]
abbrev Rl:=[(ri,9)]
abbrev Rm:=[(ie,8)]
abbrev Rn:=[(ie,7),(im,7),(lh,7)]
abbrev Ro:=[(ie,7),(im,7),(kx,7)]
abbrev Rp:=[(im,8)]
abbrev Rq:=[(lh,6)]
abbrev Rr:=[(im,7),(ie,7),(rp,5),(tz,5),(vx,5),(vr,5),(xc,7)]
abbrev Rs:=[(ix,10)]
abbrev Rt:=[(lf,9)]
abbrev Ru:=[(ia,6),(ip,6),(py,9),(nf,9),(sx,9),(ku,9),(nz,8),(jg,8),(rj,6),(zw,6),(oi,6),(ib,6),(li,6),(ab5,9)]
abbrev Rv:=[(ut,6)]
abbrev Rw:=[(ol,8)]
abbrev Rx:=[(ky,8)]
abbrev Ry:=[(xf,4),(rt,4),(ut,5)]
abbrev Rz:=[(ta,4),(rt,4),(ru,5),(ac4,4)]
abbrev Sa:=[(469763868,5)]
abbrev Sb:=[(ky,7),(46892321472,7),(ol,7),(ac4,4),(ru,5),(wi,7),(28991031003,6)]
abbrev Sc:=[(wg,12),(fw,12),(mo,7),(ma,7),(mw,7),(10750528,5),(sc,9),(ly,9),(gq,9),(zu,6),(vl,6),(7866270,8),(oh,8),(ri,8),(33294125023,11),(s2,11),(jc,10),(66521665405,10),(wn,7),(ol,7),(uw,7),(nt,7)]
abbrev Sd:=[(nf,10)]
abbrev Se:=[(jf,9),(ra,9),(67612184510,11),(fv,11)]
abbrev Sf:=[(fs,12)]
abbrev Sg:=[(gb,13)]
abbrev Sh:=[(jh,8)]
abbrev Si:=[(jd,6),(ni,5),(lj,7),(jx,7),(sy,7)]
abbrev Sj:=[(jh,7),(jd,7),(lj,6),(sy,6),(6543114624,5)]
abbrev Sk:=[(jx,8)]
abbrev Sl:=[(jx,7),(lj,6),(jd,6),(jh,7),(ni,5),(kh,5),(2470,5)]
abbrev Sm:=[(37077647394,5),(pw,5),(js,9),(py,9),(rc,9),(lc,8),(jf,9),(kg,9),(fv,11),(ad6,5),(gx,10),(ix,10),(455,5),(7340060,5),(rf,5),(fz,10)]
abbrev Sn:=[(kd,9),(uu,9),(nl,10),(se,10)]
abbrev So:=[(yf,6),(vz,6),(ye,6)]
abbrev Sp:=[(vs,6),(rr,6),(oo,6),(lx,8)]
abbrev Sq:=[(oo,6),(rr,6),(ue,8),(lx,8),(uc,8),(uv,8),(vs,6),(vy,8),(kd,8),(wl,9)]
abbrev Sr:=cy
abbrev Ss:=[(np,9)]
abbrev Su:=[(wq,10)]
abbrev Sv:=cy
abbrev Sw:=[(jw,10)]
abbrev Sx:=[(pg,9)]
abbrev Sy:=[(jl,8),(np,8),(pg,8),(rr,6),(nh,6),(55848419328,6),(vt,6),(yk,6),(we,6)]
abbrev Sz:List (ℕ×ℕ):=[]
abbrev Ta:=[(rx,4)]
abbrev Tb:=[(834928689,4),(wu,6),(tj,6),(me,8),(ts,6)]
abbrev Tc:=[(vt,6),(tv,6),(39738298368,4),(oz,6),(jl,8)]
abbrev Td:=[(ng,8),(tp,8),(ab3,8),(wx,9),(wy,9),(xb,9),(771943342,9),(sn,6),(234939264,6)]
abbrev Te:=[(wk,11),(gu,11),(749914880,9),(rn,11),(ox,9),(ww,11)]
abbrev Tf:=[(oq,10),(ij,10)]
abbrev Tg:=[(kx,7),(tc,6),(lh,7),(im,6),(ie,6)]
abbrev Th:=[(ix,10)]
abbrev Ti:=[(iy,9)]
abbrev Tj:=[(gc,10),(kt,11)]
abbrev Tk:=[(ix,10),(kg,9)]
abbrev Tl:=[(gc,10),(ix,10)]
abbrev Tm:=[(fs,12)]
abbrev Tn:=[(gq,9)]
abbrev To:=[(oq,10),(gc,10)]
abbrev Tp:=[(nn,8),(xn,7),(td,7)]
abbrev Tq:=[(zt,5),(li,7),(wp,9),(jf,8)]
abbrev Tr:=cx
abbrev Ts:=[(jf,9),(kg,9)]
abbrev Tt:=[(ie,6),(tc,6),(jk,6),(47256177452,8)]
abbrev Tu:=[(ku,10)]
abbrev Tv:=[(ph,8),(li,7)]
abbrev Tw:=[(ph,8),(li,6),(tw,6),(rq,6),(lq,7)]
abbrev Tx:=[(lp,9),(td,7),(oy,6),(jh,6),(li,6),(zt,5),(ku,9),(xn,7),(jo,6),(me,7),(jf,8),(oq,9)]
abbrev Ty:=cx
abbrev Tz:=cx
abbrev Ua:=[(mb,9)]
abbrev Ub:=cx
abbrev Uc:=cx
abbrev Ud:=[(sf,6),(ph,8),(ku,9),(jh,6),(oy,6),(ja,6),(jo,6),(nn,8),(od,6)]
abbrev Ue:=[(fs,11)]
abbrev Uf:=[(oy,6),(ie,6),(ti,5),(tr,8),(jf,8),(ni,5)]
abbrev Ug:=[(kx,6),(jk,7),(65431142460,7)]
abbrev Uh:=[(s8,12),(ll,10),(te,10),(jj,9),(jg,9),(mx,9),(50175937408,9),(rs,9)]
abbrev Ui:=[(jg,9)]
abbrev Uj:=[(nz,9),(wz,10),(sx,10),(kt,11),(lh,7),(46903593664,9),(rs,9)]
abbrev Uk:=[(ug,5),(18543280128,5)]
abbrev Ul:=[(gq,9),(jk,7),(mw,7),(xm,5),(681574440,5),(ok,7)]
abbrev Um:=[(jk,7)]
abbrev Un:=[(ib,7),(kb,7)]
abbrev Uo:=[(ri,9),(wm,10),(fs,11),(s8,12),(61083749888,8),(732695232,8)]
abbrev Up:=[(fp,14)]
abbrev Uq:=[(fp,14)]
abbrev Ur:=[(47244643116,4),(im,6),(ta,4),(ya,5),(ab4,5),(wt,7)]
abbrev Us:=[(wj,10),(na,10),(ab2,10),(py,10),(fs,11),(s8,12),(kf,7),(lh,7),(rj,7),(rk,7),(jf,8),(jg,8),(664537536,8),(ni,5),(603982116,5),(11537152,5),(aa7,5),(vn,5),(vo,5),(9963904,5),(zt,5),(9439524,5),(ad4,5),(ie,6),(jd,6),(jh,6),(oy,6),(oa,6),(li,6),(ou,8),(63265312384,8),(50175934464,7)]
abbrev Ut:=[(os,9),(tg,9),(pe,9),(ab9,10),(tk,12),(gm,12)]
abbrev Uu:=[(se,10)]
abbrev Uv:=[(mj,10)]
abbrev Uw:=[(ab9,10)]
abbrev Ux:=[(nl,10)]
abbrev Uy:=[(rg,7),(zz,7)]
abbrev Uz:=[(16357848000,9),(zh,8),(yd,8),(sd,8),(vw,8),(23991510422,8),(rg,7),(pk,7),(sh,7),(58254,6),(za,6)]
abbrev Va:=[(lw,8),(ox,8),(uv,8),(my,8),(sp,8),(jr,8),(46892494891,9),(46903767040,9)]
abbrev Vb:=[(gm,12),(tk,12),(ii,12),(gu,11),(tn,11),(65447120640,11),(ab3,8),(uc,8),(yd,8),(jr,8),(kd,8),(vy,8),(tp,8),(tb,8),(uu,8),(kw,8),(lw,8),(sp,8),(my,8),(os,8),(pe,8),(rb,8),(rn,11),(11184810,7),(xq,7),(ab8,7),(11717420,7),(58254,6),(wk,11),(pk,7),(sh,7)]
abbrev Vc:=[(ir,11),(ri,9),(gq,9),(ly,9),(mn,10),(fz,10)]
abbrev Vd:=[(ja,6),(lj,6),(ip,6),(iv,6),(ia,6),(it,6),(ki,7),(uh,7),(yi,7),(zz,7),(rd,7),(24696063447,7),(mt,4),(369100160,4)]
abbrev Ve:=[(rj,6),(sy,6),(jx,6),(jj,8),(jg,8),(mz,8),(iz,8),(nn,8),(ph,8),(ik,8),(nz,8),(fu,9),(sx,9),(yh,9),(rc,9),(ku,9),(ll,9),(sc,9),(js,9),(wg,12),(fw,12),(fv,11),(29451093723,11),(ln,9),(od,6),(ir,11),(uw,7),(fs,11),(nt,7),(ie,6),(zw,6),(rb,7),(pk,7),(jr,7),(ac5,7),(tw,6),(im,6),(zu,6),(tu,5),(kb,6),(sh,7),(kd,7)]
lemma c4:(((((((((((U (V 0x5d61df2612e2) vn ub di dp)&&(U (V 0x18b497) uy vn dc di))&&((U (V 0x209515) vm uy dc dc)&&(U (V 0x6087048513) s7 vm dc dc)))&&((U (V 0xc1553) pw s7 dc dc)&&(U (V 0x8704800a5134968197da79c) kn kc a6 a6)))&&((U (V 0x802121d319481e) ia kn a6 a6)&&(U (V ab1) xq rg a6 a6)))&&(((((U (V 0x2011c22c538d69f660763) ab8 xq a6 a6)&&(U (V 0x21057c778888b30e41161a71d) pk ab8 a6 a6))&&((U (V 0x18c1cd290) ki pk a6 a6)&&(U (V 0x28070160721e69f0a2) rd ki a6 a6)))&&((U (V 0x60070168228740d89f) sh rg a6 a6)&&(U (V 0xc08e110) uh sh a6 a6)))&&((U (V 0x10260670868a49e5a0522) wd uh a6 a6)&&(U (V 0x4c04815c315565e61f761) li ib a6 a6))))&&(((((U (V 0x2802012c55925138988198dd) ie li a6 a6)&&(U (V 0x248554860) tc ie a6 a6))&&((U (V 0x18b4977a3) ma tc a6 a6)&&(U (V 0x60c910a) jy ma a6 a6)))&&((U (V 0x10059271e6e1622) ks jy a6 a6)&&(U (V 0x434d565b) od ks a6 a6)))&&((U (V 0x4811826041d465629a) s4 ux a6 a6)&&(U (V pv) ip ia a6 a6))))&&(((((U (V 0x28771989f) iv ip a6 a6)&&(U (V 0x10604800a8987da79c660) it iv a6 a6))&&((U (V 0x8069881e) ja it a6 a6)&&(U (V 0x1df2202a2) lj ja a6 a6)))&&((U (V 0x187613694716499) je kc a6 a6)&&(U (V 0x1805909a) zw mq a6 a6)))&&((U (V zq) 5768598 zw a6 a6)&&(U (V 0x80179901a) mt vf a6 a6))))&&((((((((U (V 0x7c04c24a0) vi mt a6 a6)&&(U (V 0x600641) 3272343552 vi a6 a6))&&((U (V 0x65261305e01f) L9 3272343552 a6 a6)&&(U (V 0x8808017c25925132982191da) yj wf a6 a6)))&&((U (V 0x28770888a19361479689f660) 20719862976 yj a6 a6)&&(U (V 0x4c67c77ca55885925c59e89f) 27924104832 20719862976 a6 a6)))&&((U (V 0x748918a09351521611f2211a2) 5506389 27924104832 a6 a6)&&(U (V 0x60018260468668a6521d4056) 117440967 5506389 a6 a6)))&&(((((U (V 0x7d805c022) mv pl dh dc)&&(U (V 0x781098819) mt mv de dh))&&((U (V pv) L0 mt de de)&&(U (V 0x6006826c3) uz pw dc dc)))&&((U (V 0x4d565b) oe uz dc dc)&&(U (V 0x652613694) oe oe de dc)))&&((U (V 0x1805909a) kn lk de de)&&(U (V 0x801422121d32d481e8e0) jx kn de de))))&&(((((U (V 0x518b7a3) ia jx de de)&&(U (V 0x60664934f4d5) 51130368 zv dc dc))&&((U (V 0x7927d3) St 51130368 dc dc)&&(U (V 0x18059) aa0 St dc dc)))&&((U (V 0x18c1cd) kp aa0 dc dc)&&(U (V 0x7c07811c6) kp kp de dc)))&&((U (V 0x2c7209153095057) 2470 vn de di)&&(U (V 0x518b) 455 2470 de de))))&&(((((U (V 0x49e4df) rf kp de de)&&(U (V 0x60c9) ad7 zv dc dc))&&((U (V 0x4334f4d5) 798723 ad7 dc dc)&&(U (V 0x18c1cd) rf 798723 dc dc)))&&((U (V 0x1c02014c6507212093) 1573254 rf de dc)&&(U (V 0x7c7808) lm 1573254 de de)))&&((U (V 0x5d215809a0db) aa7 uz di dc)&&(U (V 0x1020438947d58d7) ti aa7 di di)))))&&((((((((U (V 0x57a3) pm ti dc di)&&(U (V 0x4c048150449e4df0a2) s7 pm de dc))&&((U (V 0x7c04c28861075888128de15f5e0) jf lg dj de)&&(U (V ad2) kg jf dj dj)))&&((ed.all (fun a=>dj.contains a))&&(U (V 0x6dc49e4df562) 187432960 pl dc dc)))&&((U (V 0x180590db) 2883595 187432960 dc dc)&&(U (V 0x1405d2) vo 2883595 di dc)))&&(((((U (V 0x68b2606e3) ur lv di dk)&&(U (V 0x7486c968b) ur ur dg di))&&((U (V 0x28b71d) vx ur dg dg)&&(U (V 0x84878988a55a49b59c) uf vx df dg)))&&((U (V 0xd201505685e7e2) pu uf dc df)&&(U (V 0x1408de) rv pu di dc)))&&((ej.all (fun a=>di.contains a))&&(U (V ad2) ib kf ed ej))))&&(((((U (V 0x50058148321229319581e89f821) iw ib ei ed)&&(U (V 0x60670868a792894816) jo iw ec ei))&&((U (V 0x5924d48987da79c660) nq jo dx ec)&&(U (V 0x18c1cd) s3 51130368 dc dc)))&&((U (V 0xc10d71989f) kj St dc dc)&&(U (V 0x180284) pr kj dc dc)))&&((U (V 0x60668a21c49e522) oj pr dc dc)&&(dq.all (fun a=>dc.contains a)))))&&(((((U (V 0x2012432c5513) 11537152 vo di di)&&(U (V 0x4885c954b194) 10750528 11537152 df di))&&((U (V 0x8604914b8127d58d769865b) jh sw de df)&&(U (V 0x2011c22c58197da8dd) jd jh dg de)))&&((U (V 0x4c748854b05901a0dd7a0863) ib jd dc dg)&&(U (V sv) kf ib di dc)))&&((U (V sv) jk jy a6 a6)&&(dy.all (fun a=>di.contains a))))))&&((((((((U (V 0x2012431842c551349669f6e1622763) nz jj dv dy)&&(U (V zr) jg nz dv dv))&&((U (V vp) ik jg eg dv)&&(U (V 0x2011c22c58197da8dd) jg jg dy dv)))&&((U (V vp) ik jg dn dy)&&(U (V zo) mo ks a6 a6)))&&((U (V 0x50658954a21269871b) ac1 mo a6 a6)&&(U (V 0x80884988a) kx ac1 a6 a6)))&&(((((U (V 0x69461571649b7a1) jo kx a6 a6)&&(U (V 0x209515821) iw ma a6 a6))&&((U (V pv) lk kn a6 a6)&&(U (V 0x59271e6e1622) nd uf df df)))&&((U (V 0x6d2615716) nd nd dc df)&&(U (V 0x4d565b) ac7 nd dc dc)))&&((U (V sr) ld ib dc dc)&&(U (V 0x7927d389571b5a1) nq ld dc dc))))&&(((((dc.all (fun a=>a==fa||dn.contains a))&&([4032,ff,fb,fa].all (fun r=>(fa::[4032,ff,fb]).contains r)))&&((dc.all (fun a=>a==ff||eg.contains a))&&([4032,ff,fb].all (fun r=>(ff::[4032,fb]).contains r))))&&((dc.all (fun a=>a==4032||dq.contains a))&&([4032,fb].all (fun r=>(4032::[fb]).contains r))))&&((dc.all (fun a=>a==fb||dx.contains a))&&([fb].all (fun r=>(fb::[]).contains r)))))&&(((((U (V 0x10608704800a5925138988197da79c) gc gj dp dc)&&(U (V ul) gc gc dl dp))&&((eg.all (fun a=>dl.contains a))&&(U (V zp) ad4 rf di dc)))&&((el.all (fun a=>di.contains a))&&(U (V 0x5814834c58877897cb113015597) mg rk dz el)))&&((U (V 0x7c0781884652613716) it mg dn dz)&&(U (V 0x5925138988197da71e) la lk dg de)))))=AC:=by decide +kernel
abbrev q4P:=O (E (F (F c4)))
abbrev q4Q:=F (E c4)
abbrev q4W:=O (E (E (F c4)))
abbrev pJ:=F c4
abbrev pN:=H c4
abbrev pO:=G c4
abbrev pR:=E c4
abbrev qR:=N (F (E pR))
abbrev rI:=N (H q4Q)
abbrev rK:=E q4Q
abbrev rO:=H pJ
abbrev sA:=N (F q4Q)
abbrev sB:=N (G q4Q)
abbrev sN:=G pJ
abbrev tD:=H pN
abbrev tE:=G pN
abbrev tF:=F pN
abbrev tG:=E pN
abbrev tH:=H pO
abbrev tJ:=G pO
abbrev tK:=F pO
abbrev tL:=E pO
abbrev tN:=H pR
abbrev tO:=G pR
abbrev tP:=E pR
abbrev uY:=F pJ
abbrev uZ:=E pJ
abbrev vB:=N (F rO)
abbrev wB:=N rK
abbrev wK:=O rK
lemma b7:(((((((((((U (V 0x11301405671961a89f7a0) it la dc dg)&&([63,ff,fb,fa].all (fun r=>(fb::[63,ff,fa]).contains r)))&&(([63,ff,fa].all (fun r=>(fa::[63,ff]).contains r))&&([63,ff].all (fun r=>(ff::[63]).contains r))))&&((dc.all (fun a=>a==63||ed.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&((U (V 0x1809a) 1311045 oj dc dc)&&(U (V 0x4c04815421c624849e4df0e0) kb ia dc de)))&&(((((U (V zp) rk kb di dc)&&(U (V 0x2012432c5087513) rj rk di di))&&((U (V 0x518b497) oi rj dc di)&&(U (V 0x88610758881209301f) lc kz dj de)))&&((U (V ad3) me lc dj dj)&&(a6.all (fun a=>a==63||dj.contains a))))&&((U (V 0x515821) ui uf dg df)&&(U (V 0x1ca65c7e2) 11995710144 lz a6 a6))))&&(((((U (V 0x180590db) zi 11995710144 a6 a6)&&(U (V 0x1402c68de) ru zi a6 a6))&&((U (V 0xc184354508780950b55f8e15e3) 47256174636 ru a6 a6)&&(U (V 0x6826c36054977a3) 14180155392 47256174636 a6 a6)))&&((U (V 0x6007016c389f) ud pu dc dc)&&(U (V 0x69881e) tz ud dg dc)))&&((U (V 0x71211489501a79b0e0) gq kv dj dg)&&(ed.all (fun a=>dc.contains a)))))&&(((((U (V 0x48178360555f6e3) re rv dk di)&&(U (V 0x51519821b821) 5370020160 re dm dk))&&((U (V 0x2807011d821e69f0a2) lj it dm dc)&&(U (V 0x7c780888a) ja lj dh dm)))&&((U (V 0x5815024c471989f) la ja dh dh)&&(U (V 0x61369471649919f2202a2) je la dm dh)))&&((eh.all (fun a=>de.contains a))&&(U (V zq) vl kb eh eh))))&&((((((((U (V 0x781803884187209613695716) iv vl dq eh)&&(dq.all (fun a=>dm.contains a)))&&((U (V 0x60670868a792894816) ik ik dx dq)&&(U (V 0x6006826c3) 221512512 oi dc dc)))&&(([4032,ff,fb,fa].all (fun r=>(4032::[ff,fb,fa]).contains r))&&([ff,fb,fa].all (fun r=>(ff::[fb,fa]).contains r))))&&(([fb,fa].all (fun r=>(fb::[fa]).contains r))&&([fa].all (fun r=>(fa::[]).contains r))))&&(((((U (V 0x7927d3) vh s3 dc dc)&&(U (V sr) ns kb dc dc))&&((U (V sr) uk pu dc dc)&&(U (V 0x1060870c900a59251389881985b79c69f) 31632654365 ua dp dc)))&&((U (V vc) ft ij dp dc)&&(U (V 0x19361579625985c29f) ly iy dl dc)))&&((U (V 0x60c910a) gq ly dl dl)&&(ew.all (fun a=>dl.contains a)))))&&(((((eo.all (fun a=>dk.contains a))&&(eo.all (fun a=>df.contains a)))&&((U (V 0x59289885b79c) jn jn ef eo)&&(U (V 0x28771989f) im jd dg dg)))&&((U (V 0x51a59c5dd) ie im dg dg)&&(U (V 0xc810a14b554860) jk ie df dg)))&&((U (V ad2) jy jk df df)&&(U (V 0x60c914b) mw sw df df))))&&(((((U (V 0x10559771d) ks mw df df)&&(df.all (fun a=>a==fa||ef.contains a)))&&(([ff,fb,fa].all (fun r=>(fa::[ff,fb]).contains r))&&(df.all (fun a=>a==fb||eo.contains a))))&&(([ff,fb].all (fun r=>(fb::[ff]).contains r))&&(df.all (fun a=>a==ff||ew.contains a))))&&(([ff].all (fun r=>(ff::[]).contains r))&&(U (V zo) ly gq df df)))))&&((((((((U (V 0x4c06437c461579685c) iy gq dk df)&&(U (V 0x59251389881985b79c69f) kv iy dh dk))&&((ee.all (fun a=>dh.contains a))&&(U (V 0x68650a7126de260562) mz ik em dq)))&&((U (V 0x28020118459251371e69f622) je mg ep dz)&&(U (V 0x18b4977a3) iw ie dg dg)))&&((U (V 0x1df2202a2) kc la dg dg)&&(U (V 0x187613694716499) je kc dg dg)))&&(((((U (V 0x506488698) oj oj dg dc)&&(dg.all (fun a=>a==4032||ep.contains a)))&&((dg.all (fun a=>a==ff||ei.contains a))&&(dg.all (fun a=>a==fb||em.contains a))))&&((dg.all (fun a=>a==fa||ee.contains a))&&(U (V pv) 117440960 455 de de)))&&((U (V pv) ip ia de de)&&(U (V 0x1c62ca6526137567d87998dc05e01f162) 38168168675 mf de dc))))&&(((((U (V 0x2805811028851c64c75887cb4d849929a79d25e55f0e0863) fz nf dl de)&&(ev.all (fun a=>dl.contains a)))&&((U (V 0x1c064328610770928c10d60f212093695) rd 2929355 dm dc)&&(U (V 0x2807018826077887da) ki rd dc dm)))&&((U (V 0x7c07818841c64d849959c) 20406076627 ki de dc)&&(U (V 0x248554860) yc kz de de)))&&((U (V 0x1060480c900a5924d48987da85b79c) iz mz eb em)&&(U (V 0x7c07818844d849959c) mg it de dc))))&&(((((U (V 0x1027d38945a0) 19332071442 lm de de)&&(de.all (fun a=>a==63||dz.contains a)))&&(([63,4032,ff,fa].all (fun r=>(63::[4032,ff,fa]).contains r))&&(de.all (fun a=>a==fa||eb.contains a))))&&(([4032,ff,fa].all (fun r=>(fa::[4032,ff]).contains r))&&(de.all (fun a=>a==4032||eh.contains a))))&&(([4032,ff].all (fun r=>(4032::[ff]).contains r))&&(de.all (fun a=>a==ff||ev.contains a))))))&&((((((((U (V 0x7c06431c48867098120936952168de15f7612e2) gx fz dj de)&&(U (V 0x20150250468518748800a60b25955a0dc6dd01f5a05220e3) mn gx dg dj))&&((U (V 0x68680950a71289579b) ft ft dm dg)&&(U (V 0x68680950a71289579b) ft ft dk dc)))&&((U (V 0x4c211f5a0) ad6 lm dj de)&&(U (V 0xc1004553496) pw ad6 dj dj)))&&((U (V 0x100592) 7340060 pw dj dj)&&(U (V 0x5405812522930de11f) 6293016 vi a6 a6)))&&(((((U (V 0x418a496) 2359881 6293016 a6 a6)&&(U (V 0x68650a7126de260562) mz ik a6 a6))&&((U (V 0x1c62484d849955a05e01f0e0) kb ip a6 a6)&&(U (V 0x180201243087513) oi kb a6 a6)))&&((U (V zp) rj oi a6 a6)&&(U (V 0x10528b597) zu rj a6 a6)))&&((U (V 0xc15536d9) 494141469 ux a6 a6)&&(U (V 0x7927d3) mv L9 a6 a6))))&&(((((U (V 0x680801712893114799) 25081937943 ve a6 a6)&&(U (V 0x2802411821c41d80d929a25c59e55f4a04e2) ad5 25081937943 a6 a6))&&((U (V 0x180201243284087513) 7604061 ad5 a6 a6)&&(U (V 0x860c910a69881e) ya lz a6 a6)))&&((U (V 0x28b59771d) mo sw df df)&&(U (V sr) ns kb a6 a6)))&&((U (V 0x4c25c35457da8db85d660) xf tm a6 a6)&&(U (V 0x1d32d525775b8e1) rt xf a6 a6))))&&(((((U (V 0x1070c914b71989f) ta rt a6 a6)&&(U (V 0x485b79c8dd622) 44711280681 ta a6 a6))&&((U (V 0x8519825b21d823) zf 44711280681 a6 a6)&&(U (V 0x2c02011c224314675e69f6606e1) 771754926 nt a6 a6)))&&((U (V 0x21057c778884988b61a71d) ky 771754926 a6 a6)&&(U (V 0x8069821e1df2612a2) uw ky a6 a6)))&&((U (V 0x4c26431c458870955a) ac2 uw a6 a6)&&(U (V 0x2c775915f0e1063) ab7 rt a6 a6)))))=AC:=by decide +kernel
abbrev q4R:=H b7
abbrev q4S:=H (G b7)
abbrev q4T:=F b7
abbrev pP:=G b7
abbrev pQ:=E b7
abbrev pV:=N (G (H q4T))
abbrev pW:=O (E (F q4R))
abbrev pZ:=N (E (E q4R))
abbrev qC:=E q4T
abbrev qG:=O (E q4S)
abbrev qK:=H q4R
abbrev qT:=G q4T
abbrev rE:=G q4R
abbrev rJ:=E pP
abbrev sC:=F pP
abbrev sI:=F q4T
abbrev sO:=N (E rJ)
abbrev sP:=O (F rE)
abbrev sY:=F q4R
abbrev sZ:=E q4R
abbrev tA:=H q4T
abbrev tR:=G pP
abbrev tT:=H pQ
abbrev tU:=G pQ
abbrev tV:=F pQ
abbrev tW:=E pQ
abbrev uW:=N (E q4S)
abbrev uX:=F q4S
abbrev vA:=N (F qK)
abbrev wJ:=O (H q4S)
abbrev wL:=O (F qK)
abbrev wM:=N (H sC)
abbrev wN:=G qT
abbrev wO:=O (F qC)
abbrev wP:=O (G qC)
abbrev wQ:=O (H qC)
lemma c7:(((((((((((U (V 0x2805817038851c64c76497cb7d85d975b8dd) 54539062400 ab6 a6 a6)&&(U (V 0x18700a60b1930566572590dc6dd01f1220e3) 452986587 54539062400 a6 a6))&&((a6.all (fun a=>a==fl||df.contains a))&&([fk,fl].all (fun r=>(fl::[fk]).contains r))))&&((a6.all (fun a=>a==fk||dc.contains a))&&([fk].all (fun r=>(fk::[]).contains r))))&&((U (V uq) ab5 js a6 a6)&&(U (V 0x48178360508650780968b7d56578db) ku ab5 a6 a6)))&&(((((U (V 0x2802011c22c55925138988197da8dd71e) ln ku a6 a6)&&(U (V 0x10758888b0938170d955a25c85d15f) ll ln a6 a6))&&((U (V 0x518b4977a3) sc ll a6 a6)&&(U (V 0x60c910a) pc lz a6 a6)))&&((a6.all (fun a=>a==ff||dl.contains a))&&([63,4032,ff,fb,fa,fk,fe,fl,fd].all (fun r=>(ff::[63,4032,fb,fa,fk,fe,fl,fd]).contains r))))&&(([63,4032,fb,fa,fk,fe,fl,fd].all (fun r=>(63::[4032,fb,fa,fk,fe,fl,fd]).contains r))&&(a6.all (fun a=>a==fb||dk.contains a)))))&&((((([4032,fb,fa,fk,fe,fl,fd].all (fun r=>(fb::[4032,fa,fk,fe,fl,fd]).contains r))&&(a6.all (fun a=>a==4032||dm.contains a)))&&(([4032,fa,fk,fe,fl,fd].all (fun r=>(4032::[fa,fk,fe,fl,fd]).contains r))&&(a6.all (fun a=>a==fa||dh.contains a))))&&(([fa,fk,fe,fl,fd].all (fun r=>(fa::[fk,fe,fl,fd]).contains r))&&(a6.all (fun a=>a==fe||dg.contains a))))&&(([fk,fe,fl,fd].all (fun r=>(fe::[fk,fl,fd]).contains r))&&([fk,fl,fd].all (fun r=>(fl::[fk,fd]).contains r)))))&&(((((a6.all (fun a=>a==fd||dp.contains a))&&([fk,fd].all (fun r=>(fd::[fk]).contains r)))&&((U (V 0x8017c2884513) sg ad6 dh dj)&&(U (V 0x11309405689f) kh sg dh dh)))&&((U (V 0x434d5) zt aa7 di di)&&(U (V 0x4c27c5817) lm zt dh di)))&&((U (V 0x641682) mu lm dh dh)&&(U (V 0x11309471989f) pf mu dh dh))))&&((((((((U (V 0x51a59c) 21480079380 pf dh dh)&&(U (V 0x1445d675c1df2202e2) ra mb dm dh))&&((U (V 0x4c21c500748818b4970d955a25d) oh ra dc dm)&&(U (V ad2) iz jj dn dy)))&&((U (V 0x19825b) 9666036288 re dm dk)&&(U (V 0x180590db) pt zg dq dq)))&&(([4032,ff,fa].all (fun r=>(4032::[ff,fa]).contains r))&&([ff,fa].all (fun r=>(ff::[fa]).contains r))))&&(((((U (V 0x5814834c454501549789f7a17a3) iz jj ef dy)&&(U (V 0x59289885b71e) ug re dh dk))&&((U (V sr) ld ib a6 a6)&&(U (V 0x6006826c3) zd jq dc dc)))&&((U (V 0x7c604864979201461589811a71b85e0e0721) ky zd dh dc)&&(U (V 0x7c684888a4d855a59c05e0e0122) 27924103194 iv a6 a6)))&&((ef.all (fun a=>dh.contains a))&&(U (V 0x50020180368459229389571689825985b85c85e19f) ft ij dn ef))))&&(((((U (V 0x1ca65c7e2) ip iv dq dq)&&(U (V 0x7126156d689879b85c) jn jn dn eo))&&((dn.all (fun a=>dh.contains a))&&(dn.all (fun a=>dc.contains a))))&&((U (V 0x4c06437c461579685c) ij ij ey dn)&&(U (V vc) ft ij eg ey)))&&((U (V 0x8867c780859211805909a) sf mq ec dq)&&(U (V 0x5405815c34c45d215585e89f8e1) jj iz ec eb))))&&(((((U (V 0x20128218481989a79c89f7a0622) iv ja dk dh)&&(U (V 0x4c65c850a1d82da5dc65e7602e2) oa iv dm dk))&&((U (V 0x2c65d2) 9963904 vm di dc)&&(U (V 0x74868b8e0) lv lv dm dk)))&&((U (V 0x5c850b51a5dd8e0) 38664145152 lv dm dk)&&(et.all (fun a=>dm.contains a))))&&((et.all (fun a=>di.contains a))&&(U (V 0x10758888b0938170d955a85d15f) 64440238140 xp ec et)))))&&((((((((U (V 0x8987998db71e89f761) 53435432960 uk dp dc)&&(U (V 0x51859c5dd81e) ot 53435432960 dp dp))&&((ec.all (fun a=>dh.contains a))&&(ec.all (fun a=>dp.contains a))))&&((U (V 0x2015028035046851d31d47d52166572df6608e16a2763) xo s9 ej ec)&&(U (V 0x48118260550768b65759929a71d55f2606e3) 528222144 xo dx ej)))&&((U (V um) nm oh dc dc)&&([4032,ff,fb,fa].all (fun r=>(fb::[4032,ff,fa]).contains r))))&&((((([4032,ff,fa].all (fun r=>(ff::[4032,fa]).contains r))&&([4032,fa].all (fun r=>(4032::[fa]).contains r)))&&((U (V 0x60664868a7927d48161da65c) ip je ea ep)&&(U (V 0x800848127d379621e1df1a2) ia mg dz dz)))&&((eh.all (fun a=>dm.contains a))&&(eb.all (fun a=>de.contains a))))&&((eb.all (fun a=>dh.contains a))&&(U (V 0x7c06431c4886709812093695216) yi ad5 a6 a6))))&&(((((U (V 0x7c080188481e09f) kh pm de dc)&&([63,4032,fb,fa].all (fun r=>(fa::[63,4032,fb]).contains r)))&&(([63,4032,fb].all (fun r=>(4032::[63,fb]).contains r))&&([63,fb].all (fun r=>(63::[fb]).contains r))))&&((de.all (fun a=>a==fb||ea.contains a))&&(U (V 0x2807018826077887da) fu fu dk de)))&&((dx.all (fun a=>dk.contains a))&&(U (V 0x1ca01809a05c7e2) ia iv dq dq))))&&(((((U (V 0x800432121941d5) 455 pw dj dj)&&(U (V 0x1c07c2788) ia ia dj de))&&(([63,4032,fb,fa].all (fun r=>(63::[4032,fb,fa]).contains r))&&([4032,fb,fa].all (fun r=>(fa::[4032,fb]).contains r))))&&((i5 gb 12 14 ed)&&(U (V 0x8861077087920136148de15f760) tj s6 dj de)))&&((U (V 0x3004043c56dd863) ye tj dd dj)&&(U (V 0x44f75b8e1) rr ye dd dd)))))&&((((((((U (V 0x35065c7e2) tv rr dd dd)&&(U (V 0x38c69881e) nh tv dd dd))&&((U (V 0x3d16dd863) za nh dd dd)&&(U (V 0x40d71989f) 30534647808 za dd dd)))&&((U (V 0x8051859c5dd81e) wu tj dj dj)&&(U (V 0x3824043054977a3) yk wu dd dj)))&&((dw.all (fun a=>dc.contains a))&&(U (V 0x60064170340f7927d38955a1) pg jr dw dw)))&&(((((U (V 0x34c65261371605e01f122) ac6 pg ds dw)&&(U (V 0x1444505d675c) my ac6 ds ds))&&((U (V 0x7927d38d7) lw my ds ds)&&(U (V 0x8038c69881e) ng lw ds ds)))&&((U (V 0x58150254540d3d17196dd89f863) kw ng dt ds)&&(U (V 0x30f69461571649b7a1) np kw dt dt)))&&((U (V 0x8415423c489f5a0422) yg kh dp dh)&&(U (V 0x30f6157167a1) 18538893312 yg dp dp))))&&(((((U (V 0x3cd30e6d961a55f4a05e3) vs nh dd dd)&&(U (V 0x34f4114d559765b71d) we vs dd dd))&&((U (V 0x3cd5536d9) vz we dd dd)&&(dt.all (fun a=>dp.contains a))))&&((dt.all (fun a=>dd.contains a))&&(U (V 0x40c34e5924d48987da85b79c660) 29451202560 ty dw dt)))&&((i5 29451202560 10 14 dw)&&(i5 gp 11 14 eg))))&&(((((eg.all (fun a=>dc.contains a))&&(i5 gp 11 14 dn))&&((i5 gp 11 14 dq)&&(i5 gp 11 14 dx)))&&((dx.all (fun a=>dc.contains a))&&(i5 gp 11 14 dc)))&&((U (V 0x4c66487ca61479681c) nn ik a6 a6)&&(U (V 0x5064c748858929569871b) wc nm dg dc)))))=AC:=by decide +kernel
abbrev q4U:=H c7
abbrev q4Y:=F c7
abbrev q4Z:=G c7
abbrev pF:=E c7
abbrev qE:=H q4U
abbrev qH:=G q4U
abbrev qI:=G q4Y
abbrev qL:=F q4U
abbrev qV:=F q4Z
abbrev rF:=E q4Z
abbrev rG:=H q4Y
abbrev rN:=G q4Z
abbrev rQ:=E q4U
abbrev rR:=H q4Z
abbrev rS:=F q4Y
abbrev rT:=E q4Y
abbrev rU:=F pF
abbrev sD:=H pF
abbrev sQ:=N (F qH)
abbrev sR:=O (G qV)
abbrev tZ:=G pF
abbrev uA:=E pF
abbrev vC:=N (F qE)
abbrev vD:=N (G qE)
abbrev vE:=O (G qL)
abbrev vF:=O (E qH)
abbrev vG:=O (F rF)
abbrev vH:=O (G rG)
abbrev vI:=N (F qI)
abbrev wS:=O (F qE)
abbrev wU:=O (F qL)
abbrev wV:=N (E rN)
abbrev wX:=O (F qI)
abbrev wY:=N (E sD)
abbrev wZ:=N (F rU)
lemma c9:(((((((((((U (V 0x2ca5d675c) oa kc dg dg)&&(U (V 0x75b8e1) rp tz dg dg))&&((U (V 0x51a59c5dd) ot rp dg dg)&&(U (V sv) jf kg di dc)))&&((U (V 0x4c21c47c52168172e2) tr jf dh di)&&(U (V 0x518b4977a3) lg tr dh dh)))&&((U (V um) sl iu dc dc)&&(U (V 0x5064c74885c92d569875b81e8e1) tq sl dg dc)))&&(((((ei.all (fun a=>dg.contains a))&&(U (V 0x5064c7588592294) 5768576 vm dg dc))&&((U (V 0x1c665269435839a) ac8 oj dg dg)&&(U (V 0x7c78084cd50e) mu ac8 dg dg)))&&((U (V 0x69875921e2df2a2) vr pl dg dc)&&(U (V 0x5064885c92d569875b81e8e1) 40358906176 zd dg dc)))&&((U (V 0x10608704800a14b5925138988197da79c8dd) fs ir de dg)&&(i5 fs 11 14 dz))))&&(((((dz.all (fun a=>de.contains a))&&(U (V 0x7c7808) 6543138816 ac8 dg dg))&&((U (V 0x40c59289885b79c) yf vz dd dd)&&(U (V 0x44c5d28de) oo yf dd dd)))&&((U (V 0x34f3903517d58168570610a20e3) sn oo dd dd)&&(U (V 0x40070188238668780888a3587da) 23991509014 rd dg dm)))&&((U (V 0x38f515821) 5370040320 vd dw dw)&&(U (V 0x44c5d28de) rz 5370040320 dr dw))))&&(((((U (V 0x34e4d4660763) vu rz dr dr)&&(dr.all (fun a=>dd.contains a)))&&((dd.all (fun a=>a==fc||dr.contains a))&&([fc].all (fun r=>(fc::[]).contains r))))&&((U (V 0x30e3d11d319425705901a0dd7a0863) zh jl dd dd)&&(U (V ab1) tp zh dd dd)))&&((U (V 0x20124328508710b38d41169f6e1723) vw tp dd dd)&&(U (V 0x80884988a) sd vw dd dd))))&&((((((((du.all (fun a=>dg.contains a))&&(du.all (fun a=>dd.contains a)))&&((U (V 0x20128224318438d40e31081989a85b79c89f7a0622) nl tx dt du)&&(U (V 0x1ca35001809a0db05c7e2) mj nl ds dt)))&&((U (V 0x30d613757499) vv vu dr dr)&&(U (V 0x7928d7) xy vv dr dr)))&&((U (V 0x4505d675c) vt we dd dd)&&(U (V zn) ro jw dr dr)))&&(((((U (V 0x40e79289481619829a21c) pe np du dt)&&(U (V 0x2c644c5d28de) tg pe du du))&&((U (V 0xc810a14b3ce554860) kd tg en du)&&(U (V 0x6806416027435064c74885c938c44f81e8e1) jw mj ds ds)))&&((U (V zn) ro jw du ds)&&(U (V 0x4403824042c67526947168de) os lc dd dj)))&&((U (V 0x2483ce55a59c5dd860) tb os dd dd)&&(U (V 0xc910a00b3114977a3) ue tb dd dd))))&&(((((U (V 0x10040c59271e6e1622) vy ue dd dd)&&(U (V 0x1444505d675c) uv vy dd dd))&&((U (V 0x4334f4d565b) my uv dd dd)&&(U (V 0x7927d38d7) lw my dd dd)))&&((U (V 0x8038c69881e) ng lw dd dd)&&(U (V 0x5404834c43cc35005685e7e2) jr ue dd dd)))&&((U (V sr) sp jr dd dd)&&(U (V 0x44c5d21580590db8de) ox sp dd dd))))&&(((((U (V 0x68638750a7124136de3df260562) rb kz dd de)&&(U (V 0x80884988a) kw rb dd dd))&&((U (V 0x14244e8e0) 45097328682 sn dd dd)&&(dd.all (fun a=>a==fo||ds.contains a))))&&(([fo,fe,fl,fd,fc].all (fun r=>(fo::[fe,fl,fd,fc]).contains r))&&(dd.all (fun a=>a==fe||du.contains a))))&&(([fe,fl,fd,fc].all (fun r=>(fe::[fl,fd,fc]).contains r))&&(dd.all (fun a=>a==fl||en.contains a))))))&&(((((((([fl,fd,fc].all (fun r=>(fl::[fd,fc]).contains r))&&(dd.all (fun a=>a==fd||dt.contains a)))&&(([fd,fc].all (fun r=>(fd::[fc]).contains r))&&(U (V 0x2011c22431842c538d3105134968197da85b79c8dd622) tk gm dd dd)))&&((ds.all (fun a=>dd.contains a))&&(i5 fs 11 14 ev)))&&((ev.all (fun a=>de.contains a))&&(i5 fs 11 14 eb)))&&(((((U (V 0x1060870480c900a5925138988197da85b79c) nj gp dp dc)&&(ex.all (fun a=>dp.contains a)))&&((U (V ul) gc gc dk dc)&&(U (V vq) gj gc dh dk)))&&((U (V pv) lf lg dh dh)&&(U (V 0x7018856d90dc85d61f0227a3) pc th ek es)))&&((U (V 0x4c06431c455825c59e2612a2) 443025024 pc ea ek)&&(U (V 0x50748954a0930150d681979b85c) 13962051597 443025024 ee ea))))&&(((((U (V 0x8069881e) ja it ee dn)&&(U (V 0x48150454519321625779981c85d01f0a20e3) jq lq ee es))&&((ee.all (fun a=>dg.contains a))&&(U (V 0x5815024834c454501549789f7a17a3) 33294123039 s9 eb ec)))&&((U (V 0x1060480c900a5924d48987da85b79c660) ij ft dh dk)&&(U (V 0x71289311479901a060) ph nn a6 a6)))&&((U (V 0x4c07c47965580d985c) iz ph a6 a6)&&(U (V 0x48118278350780955f) jq nt a6 a6))))&&(((((U (V vq) yh rc a6 a6)&&(U (V 0x261a7a0) kj pf dh dh))&&((U (V 0x781602184887708819) fu fu dh de)&&(dh.all (fun a=>a==fl||ef.contains a))))&&(([fk,fo,fe,fl,fd].all (fun r=>(fl::[fk,fo,fe,fd]).contains r))&&(dh.all (fun a=>a==fk||dn.contains a))))&&(([fk,fo,fe,fd].all (fun r=>(fk::[fo,fe,fd]).contains r))&&(dh.all (fun a=>a==fo||eb.contains a))))))&&(((((((([fo,fe,fd].all (fun r=>(fo::[fe,fd]).contains r))&&(dh.all (fun a=>a==fd||ec.contains a)))&&(([fe,fd].all (fun r=>(fd::[fe]).contains r))&&(dh.all (fun a=>a==fe||ee.contains a))))&&(([fe].all (fun r=>(fe::[]).contains r))&&(U (V uo) gb gb dk dh)))&&((U (V ab0) na iu di dc)&&(U (V 0x2c02011c22431465d251375e69f6606e1) ab2 iu di dc)))&&(((((U (V 0x5c12c250755f2600e3) ri tr df dh)&&(U (V 0x518b497) oh ri df df))&&((U (V 0x2802011c224310659251371e69f6606e1) oc iu df df)&&(U (V um) nm oh df df)))&&((U (V uq) 800852975 s2 df df)&&(U (V 0x2011c22432c414a5135d68197da85b8dc) na oc df df)))&&((U (V 0x4c05c15445d21530d67d88d985c) kf od a6 a6)&&(U (V 0x4c26431c4588709695) oc oc dk df))))&&(((((U (V 0x20150280368418748878960a1931947d56567997da85b85c) sl oc df dk)&&(U (V 0x801504685893717663) mb jf dg dj))&&((U (V 0x1445d675c1df2202e2) ra mb dg dg)&&(U (V pv) lf lg de de)))&&((U (V 0x48118278360450780968a7d56561585d92da8db75c) 42540468711 s2 dh df)&&(U (V 0x865070521585d92da0de55f260) ri lf dl de)))&&((U (V 0x2c65d28de) ie iw ei ei)&&(U (V 0x50768b5d955f2606e3) lh jd dm dg))))&&(((((ep.all (fun a=>dg.contains a))&&(ep.all (fun a=>dm.contains a)))&&((U (V 0x80884988b59771d) kx lh dh dm)&&(U (V 0x694716757) im ie em ei)))&&((U (V 0x694716757) im ie a6 a6)&&(U (V 0x5c850a54b55a5dc25d2605626e3) lh im a6 a6)))&&((U (V 0x48878900a60b4d47d50566577da85b0dc85d6608e1162) ix gw dl dg)&&(U (V 0x4c04815c35457d87998db85d) ix ix dj dl)))))=AC:=by decide +kernel
abbrev q4V:=H c9
abbrev q50:=G c9
abbrev q51:=F c9
abbrev pL:=E c9
abbrev pT:=E q4V
abbrev qM:=N (H (G q4V))
abbrev qN:=E q50
abbrev qO:=H q51
abbrev qP:=O (H pT)
abbrev rH:=H q50
abbrev rL:=F q51
abbrev rV:=F q4V
abbrev rW:=O (G pT)
abbrev rX:=G q51
abbrev sE:=E pL
abbrev sJ:=H q4V
abbrev sK:=G q50
abbrev sL:=F q50
abbrev sM:=E q51
abbrev tB:=G q4V
abbrev uD:=H pL
abbrev uE:=G pL
abbrev uG:=F pL
abbrev vJ:=O (H rH)
abbrev vK:=N (G rL)
abbrev xA:=N (G pT)
abbrev xB:=O (H qO)
abbrev xC:=N (G qO)
abbrev xD:=O (F qN)
abbrev xE:=O (G qN)
abbrev xF:=N (H sE)
lemma e6:(((((((((((U (V 0x6865078096527d579b) lf nm dk dc)&&(U (V uq) py mn a6 a6))&&((U (V 0x18278360580968b0521d47d56578db) nf py a6 a6)&&(U (V uq) sx rc a6 a6)))&&((U (V 0x2ca5d675c) nz mz a6 a6)&&(U (V zr) jg nz a6 a6)))&&(([63,4032,ff,fb,fa,fk,fo,fe,fl,fc].all (fun r=>(fb::[63,4032,ff,fa,fk,fo,fe,fl,fc]).contains r))&&([63,4032,ff,fa,fk,fo,fe,fl,fc].all (fun r=>(63::[4032,ff,fa,fk,fo,fe,fl,fc]).contains r))))&&((((([4032,ff,fa,fk,fo,fe,fl,fc].all (fun r=>(ff::[4032,fa,fk,fo,fe,fl,fc]).contains r))&&([4032,fa,fk,fo,fe,fl,fc].all (fun r=>(4032::[fa,fk,fo,fe,fl,fc]).contains r)))&&(([fa,fk,fo,fe,fl,fc].all (fun r=>(fa::[fk,fo,fe,fl,fc]).contains r))&&([fk,fo,fe,fl,fc].all (fun r=>(fk::[fo,fe,fl,fc]).contains r))))&&((a6.all (fun a=>a==fo||de.contains a))&&([fo,fe,fl,fc].all (fun r=>(fo::[fe,fl,fc]).contains r))))&&(([fe,fl,fc].all (fun r=>(fe::[fl,fc]).contains r))&&([fl,fc].all (fun r=>(fl::[fc]).contains r)))))&&(((((a6.all (fun a=>a==fc||di.contains a))&&(U (V 0x2802011c22432c51065925138988197da85b8dd71e) wg fw a6 a6))&&((U (V 0x248554860) ma iw df dg)&&(U (V zq) vl kb a6 a6)))&&((U (V zq) 7866270 oh df df)&&(U (V uo) 33294125023 s2 df df)))&&((U (V zo) lz pc er ek)&&(U (V 0x1c66494ca2d875b5dc65e761562) ut lz ea er))))&&(((((U (V 0x18778960b29389571779985b85d61f8e1) ol ke er ea)&&(U (V 0x5814c45450d77196dd89f863) 28360310810 lq ea es))&&((U (V 0x6437c401361579685c) ky 28360310810 ek ea)&&(U (V 0x2012432c508769f6e1763) ab4 ru a6 a6)))&&((U (V 0x18278360580968b8db) tu ab4 a6 a6)&&(U (V 0x1c62484d855a5dd65e6e05e3) ut tu a6 a6)))&&((U (V 0x18778960b1937d565779985b85d61f8e1) 46892321472 ke df dk)&&(U (V 0x10770988b0136157970d985d15f) wn ke df dk))))&&((((((((U (V 0x1802432842c5) ol wn df df)&&(U (V 0x10528b71d) ac4 ab7 a6 a6))&&((U (V 0x10670828b09871d0de6e0263) 469763868 tu a6 a6)&&(U (V 0x2801c22431840488987da85b79c) 28991031003 ac0 df df)))&&((df.all (fun a=>a==63||ek.contains a))&&([63,4032].all (fun r=>(63::[4032]).contains r))))&&((df.all (fun a=>a==4032||er.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&(((((U (V 0x2802012431842c508789881985b79c8dd69f) 66521665405 jc df df)&&([fb,fa].all (fun r=>(fa::[fb]).contains r)))&&((ek.all (fun a=>df.contains a))&&(U (V 0x2802011c22432c51068988197da85b8dd71e) 67612184510 wv dg de)))&&((eu.all (fun a=>dj.contains a))&&(eu.all (fun a=>dg.contains a))))&&((U (V 0x8c1743661) 37077647394 rv dj di)&&(U (V 0x4811821d4) rf s7 dj dc))))&&(((((U (V 0x75269465615809a05c8de7e2) jh jo eb ec)&&(U (V 0x1ca65c7e2) jd im a6 a6))&&((U (V 0x1402c68de) ni kp de de)&&(U (V 0x8c17c28845d94da59c15f8e0) rq ja dj dh)))&&((U (V 0x2012c41c569375665709f1e2223) sy rq dm dj)&&(U (V 0x6487cb81d) jd jd dk dg)))&&((U (V 0x1442ca75c) sy lj a6 a6)&&(U (V 0x89871959c81e69f522) 21815623680 pl dh dc))))&&(((((U (V 0x7d48161da21c0600a2) 6442451334 21815623680 dj dh)&&(U (V 0x641682) 6543114624 6442451334 dk dj))&&((ea.all (fun a=>de.contains a))&&(ea.all (fun a=>dk.contains a))))&&((U (V 0x8c18037c52c72097d30958d7) jx rk dz el)&&([4032,fb,fa].all (fun r=>(fb::[4032,fa]).contains r))))&&((U (V 0x4c21c47c558888b0d955a25c85d01f4a01a27a3) fz gx dj de)&&(dj.all (fun a=>a==fk||ed.contains a))))))&&(((((((([fk,fo,fe,fl,fd,fc].all (fun r=>(fk::[fo,fe,fl,fd,fc]).contains r))&&(dj.all (fun a=>a==fo||dz.contains a)))&&((dj.all (fun a=>a==fe||eu.contains a))&&(dj.all (fun a=>a==fl||ek.contains a))))&&((dj.all (fun a=>a==fd||ex.contains a))&&(dj.all (fun a=>a==fc||ej.contains a))))&&((U (V s5) fp fp dm dj)&&(i5 fp 13 14 eh)))&&(((((i5 fs 11 14 ea)&&(i5 fs 11 14 de))&&((i5 fp 13 14 ek)&&(U (V 0x1802412c53cd5536d9) uu my en ds)))&&((U (V 0x30d40e3d119329421625779989a81c85d61f6e3) nl ro en dr)&&(U (V 0x40d30e3d11130140560d771961a6dd89f7a0863) se ro en dr)))&&((i5 fp 13 14 ew)&&(ew.all (fun a=>df.contains a)))))&&(((((i5 gb 12 14 ef)&&(i5 fp 13 14 er))&&((er.all (fun a=>df.contains a))&&(i5 gb 12 14 eo)))&&((i5 fp 13 14 df)&&(i5 fp 13 14 ej)))&&((ej.all (fun a=>dj.contains a))&&(U (V 0x230e61a7a0) uc sd dd dd))))&&(((((U (V 0xc910a14b) kd tb dd dd)&&(U (V 0x1802432842c5) wk rn dd dd))&&((U (V 0x300382404) np me dd dj)&&(U (V 0x40f7927d389571b5a1) pg sp dd dd)))&&((U (V 0x38f515821) 55848419328 oo dd dd)&&(dd.all (fun a=>a==fk||dw.contains a))))&&(([fk,fo,fe,fd,fc].all (fun r=>(fk::[fo,fe,fd,fc]).contains r))&&([fo,fe,fd,fc].all (fun r=>(fo::[fe,fd,fc]).contains r))))))&&(((((((([fe,fd,fc].all (fun r=>(fe::[fd,fc]).contains r))&&(U (V 0x4505d675c2202612e2) 749914880 kw dr dt))&&((U (V 0x14044c5d28de) ox jr dr dw)&&(U (V 0x1442ca45075c) ab3 vw dd dd)))&&((U (V 0x10010271261475759e720763) 834928689 rx dj dj)&&(U (V 0x4403423843c58d27d48168572d81da21c25d25e6601e26e3) wx tf dd dj)))&&((U (V 0x870480c914b38d8197da85b8dd) wy wx dd dd)&&(U (V 0x300382445) 39738298368 rx dd dj)))&&(((((U (V 0x300382445) oz ts dd dj)&&(U (V 0x38c3d12121d319425709805901a0dd81e863) mj jw dd dd))&&((U (V ab1) xb mj dd dd)&&(U (V 0x2011c22432c538d69f6606e1763) 771943342 xb dd dd)))&&((U (V 0x1df220261) 58254 sn dd dd)&&(U (V 0x6416826c3) 234939264 58254 dd dd)))&&((U (V 0x4c26437c510758870988b695817761) oq na dh di)&&(U (V 0x5065c954b21269875b) lh sw di df))))&&(((((dy.all (fun a=>dh.contains a))&&(U (V 0x480c900a14b4d44967da85b79c8dd660622) ix gw dv dy))&&((dk.all (fun a=>a==fc||dv.contains a))&&(U (V 0x50608780868a5921138947161180597da05c05e01f060122) gc gj dh dg)))&&((U (V 0x8805838528de5e1162) jk jy dl df)&&(U (V 0x44966e1622763) mw jk dl dl)))&&((U (V 0x434d565b) li mw dl dl)&&(U (V 0x5815c34c48878c97ca15571975b) lq ac2 a6 a6))))&&(((((U (V 0x8015046858937178d9) td lq a6 a6)&&(U (V 0x5134968197da79c8dd622) xn td a6 a6))&&((el.all (fun a=>dl.contains a))&&(dl.all (fun a=>a==fc||el.contains a))))&&(([fa,fc].all (fun r=>(fc::[fa]).contains r))&&(U (V ab0) 47256177452 jq di dc)))&&((U (V 0x50280350468548878900a60b4d47d50566576608e16a2763) ku ll dv dy)&&(U (V 0x7927d38d7) tw li a6 a6)))))=AC:=by decide +kernel
abbrev pD:=E e6
abbrev pH:=G e6
abbrev pI:=H e6
abbrev pM:=F e6
abbrev rC:=N (G (E pD))
abbrev rZ:=G pH
abbrev sF:=G pI
abbrev sG:=E pH
abbrev sH:=F pD
abbrev sS:=F pI
abbrev sU:=F pM
abbrev sV:=E pM
abbrev uH:=H pI
abbrev uI:=E pI
abbrev uJ:=H pH
abbrev uK:=F pH
abbrev uL:=H pM
abbrev uN:=H pD
abbrev uO:=G pD
abbrev uU:=G pM
abbrev vL:=E pD
abbrev xG:=N (F sF)
abbrev xI:=N (H sH)
lemma f4:((((((((((U (V sv) oy kn a6 a6)&&((U (V 0x1027d38948d75a0) rq oy a6 a6)&&(U (V 0x8069881e) jh tw a6 a6)))&&(U (V 0x1802412843063c740a5536d9) ac5 s4 a6 a6))&&((U (V 0x28620910c08f01059251589881b79c) lc ac5 a6 a6)&&(U (V ad3) me lc a6 a6)))&&((((U (V 0x5815025c34c48878088c97ca15571975b) oq oc di df)&&((di.all (fun a=>a==fb||dv.contains a))&&(U (V ul) gc gc de dh)))&&((U (V 0x7c780888a) sf 5768598 a6 a6)&&([63,ff,fb,fa,fk,fo,fe,fd,fc].all (fun r=>(fo::[63,ff,fb,fa,fk,fe,fd,fc]).contains r))))&&(([63,ff,fb,fa,fk,fe,fd,fc].all (fun r=>(fk::[63,ff,fb,fa,fe,fd,fc]).contains r))&&([63,ff,fb,fa,fe,fd,fc].all (fun r=>(fe::[63,ff,fb,fa,fd,fc]).contains r)))))&&(((([63,ff,fb,fa,fd,fc].all (fun r=>(fd::[63,ff,fb,fa,fc]).contains r))&&(([63,ff,fb,fa,fc].all (fun r=>(fb::[63,ff,fa,fc]).contains r))&&([63,ff,fa,fc].all (fun r=>(fc::[63,ff,fa]).contains r))))&&(([63,ff,fa].all (fun r=>(63::[ff,fa]).contains r))&&([63,ff,fb,fa,fo,fl].all (fun r=>(fl::[63,ff,fb,fa,fo]).contains r))))&&(([63,ff,fb,fa,fo].all (fun r=>(fo::[63,ff,fb,fa]).contains r))&&([63,ff,fb,fa].all (fun r=>(ff::[63,fb,fa]).contains r)))))&&(((([63,fb,fa].all (fun r=>(63::[fb,fa]).contains r))&&((U (V s5) s8 gf a6 a6)&&(U (V 0x7d38d7) ni ad4 di di)))&&((U (V 0x8780968b1138957170d985b85d15f8e1) 65431142460 ke df dk)&&(U (V 0x8035046858957178db) mx mx dh df)))&&((U (V 0x5025c34c454505675b65c8e17e2) rs mx di df)&&(U (V 0x2011c22432c55138197da85b8dd) 50175937408 rs di di))))&&(((((((U (V 0x2011c21842c500a51349669f660622763) sx te dv dy)&&((U (V 0x4811827836051d47d56572da8db260) 46903593664 rs dk di)&&(dv.all (fun a=>dk.contains a))))&&(dv.all (fun a=>di.contains a)))&&((U (V 0xd21551585db85e8e1) xm re dl dk)&&(U (V 0x6e1763) 681574440 xm dl dl)))&&((((U (V 0x61571649b7a1) 18543280128 ug dh dh)&&((U (V 0x7928958568d771b) ok ok dl dh)&&(U (V 0x2432842c5) 61083749888 wo dl dl)))&&((U (V 0x5402416c34c66496155de2df761) 732695232 pt dl dc)&&(U (V ab0) wj fz di dc)))&&((U (V 0x2012431842c508700a51349669f6e1622763) py wj di di)&&(U (V 0x5064c74885c92d569875b) 664537536 nm di df))))&&((((U (V zp) 9439524 1311045 di dc)&&((U (V 0x694757) 603982116 9439524 di di)&&(U (V 0x2ca5d675c) oa kc a6 a6)))&&((U (V 0x1422da25b21d8e0) 47244643116 tm a6 a6)&&(U (V 0x5005815443864073ca2123d32566987196dc) rb s4 a6 a6)))&&((U (V 0x70874968a10e14f0906942d571689a8db81c) wt rb a6 a6)&&(U (V 0x1c22431842c504800a7da85b79c8dd660622) xe wh a6 a6))))&&((((U (V 0x48178360508650780968b5d98db55f) ou xe a6 a6)&&((U (V 0x2805817038851c64c76497cb7d85d975b8dd5de55f8e1) 63265312384 xe a6 a6)&&(U (V 0x50780968b7d56578db) 50175934464 ke di dk)))&&((di.all (fun a=>a==63||ej.contains a))&&([63,4032,ff,fb,fa].all (fun r=>(63::[4032,ff,fb,fa]).contains r))))&&((di.all (fun a=>a==4032||et.contains a))&&(di.all (fun a=>a==ff||el.contains a))))))&&(((((((di.all (fun a=>a==fa||dy.contains a))&&((i5 fp 13 14 el)&&(i5 fp 13 14 dy)))&&(i5 fp 13 14 et))&&((i5 fp 13 14 dv)&&(i5 fp 13 14 di)))&&((((i5 nj 11 14 ex)&&((i5 ty 10 14 dt)&&(i5 nj 11 14 ey)))&&((ey.all (fun a=>dp.contains a))&&(i5 nj 11 14 ec)))&&((i5 fp 13 14 (B 3069))&&((B 3069).all (fun a=>dm.contains a)))))&&((((i5 nj 11 14 es)&&((es.all (fun a=>dp.contains a))&&(i5 gf 12 14 dp)))&&((i5 fp 13 14 eu)&&(U (V 0x694716757) os tg du du)))&&((U (V 0x1df2202612a2) ab9 tx du du)&&(i5 ir 11 14 ei))))&&((((i5 ir 11 14 ee)&&((i5 ir 11 14 ep)&&(i5 ir 11 14 em)))&&((em.all (fun a=>dg.contains a))&&(i5 ir 11 14 dg)))&&((i5 fp 13 14 dj)&&(U (V 0x1060480c900a40c34e8987da85b79c660) se nl dw dt)))))&&(((((((U (V um) 16357848000 mj dd dd)&&((U (V zo) yd uc dd dd)&&(U (V 0x802121d319469881e) zz ve a6 a6)))&&(U (V 0x2802011c210640c38d8988197da71e) 23991510422 zy a6 a6))&&(([fk,fo,fe,fd].all (fun r=>(fd::[fk,fo,fe]).contains r))&&([fk,fo,fe].all (fun r=>(fe::[fk,fo]).contains r))))&&(((([fk,fo].all (fun r=>(fo::[fk]).contains r))&&((U (V 0x230e61a7a0) 46892494891 wy dd dd)&&(U (V 0x3c03423044458527d47968d75584da85c8dd6de660562) 46903767040 tf dd dj)))&&((U (V 0x2802012432c540c38d59251389881985b8dd71e69f) 65447120640 tn dd dd)&&(U (V 0x1802432c5) uu uv dd dd)))&&((U (V 0x300382404) pe lc dd dj)&&(U (V 0x1400c108444c3cd3902d825921c5de55f522) 11717420 pk a6 a6))))&&((((U (V 0x1c22432c504834e4d4) 11184810 11717420 a6 a6)&&((U (V 0x2802011c21842c55925138988197da79c8dd) ir fs a6 a6)&&(U (V 0x28020124318408759251371e69f6e1622) mn fz dl dl)))&&((i5 gb 12 14 dh)&&(i5 fp 13 14 dm)))&&((i5 gb 12 14 dk)&&(U (V 0x1402c68de) jx ia a6 a6))))&&((((U (V sv) jj iz a6 a6)&&((U (V 0x78118488709881921c) 24696063447 ki a6 a6)&&(U (V sv) 36516134946 vi a6 a6)))&&((U (V 0x2016852937171df663) 369100160 36516134946 a6 a6)&&(U (V 0x2801c22431840485924d48987da85b79c660) 29451093723 fv a6 a6)))&&((U (V 0x4c04815443463073ca0d67d879985c) jr s4 a6 a6)&&(U (V 0x3c24044450c840a44b55a59c5dd860) kd wt a6 a6)))))=AC:=by decide +kernel
abbrev pS:=G f4
abbrev pU:=H f4
abbrev pX:=F f4
abbrev pY:=E f4
abbrev sW:=H pS
abbrev uR:=G pU
abbrev vN:=F pU
abbrev vO:=E pU
abbrev vQ:=G pS
abbrev vR:=F pS
abbrev vT:=E pS
abbrev vU:=F pX
abbrev vV:=G pY
abbrev vW:=F pY
abbrev vY:=G pX
abbrev vZ:=E pX
abbrev wA:=E pY
abbrev wG:=H pU
abbrev wH:=H pX
abbrev wI:=H pY
lemma k5:((((((((f5 ub 19329974272 8594128896 255 0 0 4 dL)&&(f5 kc 68682880 306184448 jt 0 0 5 dM))&&((f5 rg 2147512517 5368709378 og 32 32 6 dN)&&(f5 ib 2150105089 zx jt 0 0 5 bV)))&&((f5 ux 85458965 306446338 ga 32 32 6 bW)&&(f5 mq 85459136 33816832 ss 0 0 5 bX)))&&((f5 vf 2214592516 4328521730 511 0 0 3 bY)&&(f5 wf 85458949 33816578 ss 32 32 4 bZ)))&&(((((f5 rc 85460181 306446594 fx km 0x8e38a28a18a28a1861 8 cA)&&(f5 s6 2149056704 5368971520 jt 0 0 5 cB))&&((f5 pl 19344130048 1375731712 511 0 0 4 cC)&&(f5 lk 2232942592 5402525696 jt 2080 2145 6 cD)))&&((f5 zv 2134080 262656 255 0 0 4 cE)&&(f5 lg 2149056709 5368971522 ga iq 0x238e38638e3862 8 cG)))&&((f5 lv 67110912 39191576832 255 0 0 4 cI)&&(f5 kf 2150105120 42958061578 jt 2080 2210 7 cJ))))&&(((((f5 mf yp aa6 ga 32 32 8 cK)&&(f5 mq 85459136 33816832 ss jb su 7 Lz))&&((f5 sw 18876480 679739904 jt 32 33 6 Mb)&&(f5 jj 19329974320 42962255882 il gz 0x8e2863 8 Mc)))&&((f5 ik yw ob il gz 0x861861 7 Mf)&&(f5 rk 2623648 8389130 jt jb su 7 Mh)))&&((f5 kg 19328925717 5373165570 ga jb 0x218a2 7 Mk)&&(f5 kz yu L6 ga 2080 2209 7 Mm))))&&(((((f5 md yv ob mr 32 32 8 Mn)&&(f5 md yv ob mr 32 32 8 Mo))&&((f5 lz 17196647488 10066330112 jt 0 0 4 Mp)&&(f5 kv 17266900992 zb ga gy 0x228a1862 7 Mq)))&&((f5 kb 2621633 262666 jt 32 33 6 Mt)&&(f5 ik yw ob il gy 0x218638e3 8 Mu)))&&((f5 mf yp aa6 ga jb 0x228a0 7 Na)&&(f5 iy yo zk ga 32 32 8 Nb))))=AC:=by decide +kernel
abbrev tC:=H k5
abbrev tI:=G k5
abbrev tM:=F k5
abbrev tQ:=E k5
lemma k6:((((((((f5 iy yo zk ga gk 0x8e38e3861 8 Nc)&&(f5 ua 19346752704 10104340992 gl ic 0x8238a49248e1 9 Nd))&&((f5 jn yz sq ss 2080 2210 7 Nh)&&(f5 nf aa2 40298873090 fi ic 0x8628a48a2924 9 Nr)))&&((f5 2929355 2666689 262666 og gz 0x8a28a0 7 Ns)&&(f5 ve 2232942597 5402525698 ga gy 0x218228a0 6 Ob)))&&((f5 mn 87032917 407110408 fi ic 0x8618a28a1824 8 Oc)&&(f5 tm 67108900 47915728904 ss 0 0 3 Oh)))&&(((((f5 nt 2147483845 13958644490 ga jb 0x218a0 6 Oi)&&(f5 ab6 16779489 704643594 il 32 32 4 Oj))&&((f5 mb 19396034580 4601151490 ga ic 0x8e38e18e38e1 8 Om)&&(f5 zg 2166882496 9831711232 il gy 0x238e38e1 8 Oo)))&&((f5 jq 3145797 13958906632 ga 32 32 7 Ot)&&(f5 xp 2216167552 39233519872 il gz 0x8e38e1 8 Oz)))&&((f5 s9 19331022900 47257223178 0xffffffffffffff gk 0x965961862 10 Pa)&&(f5 xz ji nx fh 32 32 10 Pn))))&&(((((f5 vd 2134016 9663938560 511 0 0 3 Pp)&&(f5 jr 2150150145 zx ga gz 0x8e3923 8 Pq))&&((f5 lx yx sq il jb 0x238a3 8 Pr)&&(f5 ty 17267019776 zb fi gy 0x21861924 10 Ps)))&&((f5 ln 19396037760 39506149632 gl gk 0x8a28a28a2 9 Pt)&&(f5 ir yl xr fh gh 0x238668648a3 11 Pw)))&&((f5 wr 17264806976 40546599168 fi ic 0x8629248a2864 9 Py)&&(f5 ir yl xr fh ad9 ad8 11 Pz))))&&(((((f5 jl aa3 xw ga jb 0x238e1 7 Qa)&&(f5 jl aa3 xw ga 32 33 7 Qb))&&((f5 tx 19394584596 13321109514 fi gz 0x8618e4 9 Qc)&&(f5 oz 85086208 xv il jb su 6 Qd)))&&((f5 jw aa1 xu fi iq 0x228638e5965963 9 Qe)&&(f5 th 19327352880 35198599170 jt 0 0 5 Qp)))&&((f5 kz yu L6 ga 32 32 7 Qq)&&(f5 lq 19327877168 35211182082 ga 32 33 7 Qr))))=AC:=by decide +kernel
abbrev tS:=H k6
abbrev tX:=G k6
abbrev tY:=F k6
abbrev uB:=E k6
lemma k7:((((((((f5 s2 87557333 440664842 gn gh 0x228a48e18e3 10 Rc)&&(f5 ou 87031845 48998121480 fi 32 33 8 Rd))&&((f5 ix 2166882337 xk fx gz 0x8628a2 8 Re)&&(f5 xc 70256640 47924118272 og 32 32 6 Rq)))&&((f5 ke aa5 xl ga 32 33 7 Rv)&&(f5 ke aa5 xl ga jb 0x218a2 6 Ry)))&&((f5 wi 19327356080 43922752010 fi gz 0x8a18a2 6 Rz)&&(f5 ac0 83887189 402653960 ga 32 32 5 Sa)))&&(((((f5 wv aa2 49023025930 gn 32 32 10 Sd)&&(f5 lx yx sq il jb 0x21861 7 So))&&((f5 wl 17198977024 xj fi gz 0x8228a2 8 Sp)&&(f5 rn 17198977073 xi fh 0x820820820820820 0x8628a48a28a2924 10 Sq)))&&((f5 wq 17265020928 xt gl 32 32 9 Ss)&&(f5 rx 1048613 39737098240 jt 0 0 3 Sz)))&&((f5 ts 84934693 xv il 32 33 5 Ta)&&(f5 tf 17264803893 xt gl gy 0x228228a4 8 Tb))))&&(((((f5 jw aa1 xu fi gy 0x208a48a2 8 Tc)&&(f5 ww 2214783140 xd fh iq 0x249218618628a2 10 Td))&&((f5 kt ym xg ml 32 32 10 Th)&&(f5 kt ym xg ml 32 33 10 Ti)))&&((f5 wp 19412811776 lu mr jb 0x21860 8 Tp)&&(f5 ll 17183018036 47257223944 gl gz 0x8638e3 9 Tt)))&&((f5 lp yq xx fi 2080 2144 8 Tv)&&(f5 lp yq xx fi gy 0x218a28a0 8 Tw))))&&(((((f5 te 19328928948 38667288834 fx gk 0x9218648e3 9 Uf)&&(f5 mx 17250123828 48196747272 fi jb 0x21862 8 Ug))&&((f5 wz 2214594724 xd fx 32 32 9 Ui)&&(f5 ok yz xj 0x7ffffff 2080 2145 6 Uk)))&&((f5 wm 17198743601 xi fx gk 0x8a49228a0 9 Ul)&&(f5 wo 17181966384 43901779976 og 32 32 7 Um)))&&((f5 pt 2150105281 9663939082 il 2080 2080 7 Un)&&(f5 wh 17246981172 48184165128 fi gk 0x8228a3863 7 Ur))))=AC:=by decide +kernel
abbrev uF:=H k7
abbrev uM:=G k7
abbrev uQ:=F k7
abbrev uT:=E k7
lemma cM:((f5 zy 2231398597 5402263810 0x3ffffffffffff 2080 2080 7 Uy)&&(f5 tn 2167058465 xk fh ic 0x8618a28a28a2 10 Va))=AC:=by decide +kernel
lemma d7:(((((((m5 gc uj vg fi)&&(m5 gj po rh fi))&&(m5 fv jz ka fh))&&((m5 ft kk kl fi)&&(m5 ij yn zj fi)))&&((((m5 gq yy zl ga)&&((m5 fz mi ms fi)&&(m5 js 19399889 ac3 gl)))&&(m5 gp si so fh))&&((m5 fu ji ko fx)&&(m5 gb nr nv fq))))&&((((m5 iu aa4 ze gl)&&((m5 gm pp ov gv)&&(m5 c6 gg fy ez)))&&(m5 fp io fy fj))&&((m5 gf mh lr gi)&&(m5 fw kq jv fq))))&&((((m5 gw ps ow fx)&&((m5 jc yr xh fh)&&(m5 gx sk ry fi)))&&(m5 gu pn lu gn))&&((m5 fs jp jm fh)&&(m5 ii sj nx ig))))=AC:=by decide +kernel
abbrev q4X:=F d7
abbrev pE:=G d7
abbrev pG:=E d7
abbrev pK:=H d7
abbrev qA:=E q4X
abbrev qB:=N (E pG)
abbrev qD:=N (E pE)
abbrev qF:=N (E pK)
abbrev qJ:=F q4X
abbrev qY:=G q4X
abbrev rD:=N (G pE)
abbrev rM:=O (E pE)
abbrev rP:=F pK
abbrev rY:=O qA
abbrev sT:=O (G pG)
abbrev sX:=O (E pG)
abbrev uC:=N qA
abbrev vX:=O qY
abbrev wC:=G pK
abbrev wD:=N qY
abbrev wE:=H pG
abbrev wF:=F pG
abbrev wR:=O (G pE)
abbrev wT:=O (E pK)
abbrev wW:=F pE
abbrev xH:=N (G pG)
lemma g4:((((((((((d6 gc 32 32 9 cH)&&(d6 gj 32 32 9 cL))&&(d6 gj 32 33 9 Ma))&&(d6 gj 32 32 9 Md))&&((((d6 gj 32 32 9 Me)&&(d6 gj gh 0x229248e38e1 9 Mg))&&(d6 gc 32 33 9 Mi))&&(d6 gc 32 33 9 Mj)))&&((((d6 gc gh 0x218a49248e2 9 Ml)&&(d6 fv gh 0x228648e5965 10 Mr))&&(d6 ft 32 32 9 Ms))&&(d6 ft 32 32 9 Mv)))&&((((d6 ft 32 32 9 Mw)&&(d6 ft 32 32 9 Mx))&&(d6 ft ic 0x9249218e38a3 9 My))&&(d6 fv 32 32 10 Mz)))&&(((((((d6 ij ic 0x8e48a28248e3 9 Nf)&&(d6 fv 2080 2080 10 Ng))&&(d6 gq 32 32 8 Ni))&&(d6 gq 32 32 8 Nj))&&((((d6 gq 2080 2145 8 Nk)&&(d6 fv 2080 2145 10 Nl))&&(d6 ft 32 32 9 Nm))&&(d6 ft 32 32 9 Nn)))&&((((d6 ft 32 33 9 No)&&(d6 ft 32 33 9 Np))&&(d6 ft gh 0x219248a48e2 9 Nq))&&(d6 fz gy 0x218628a4 9 Nt)))&&((((d6 fz 32 32 9 Nu)&&(d6 fz 32 33 9 Nv))&&(d6 fz gk 0x9249218e2 9 Nw))&&(d6 fv 2080 2080 10 Nx))))&&(((((((d6 fv 32 33 10 Ny)&&(d6 fv 32 32 10 Nz))&&(d6 fv 32 32 10 Oa))&&(d6 fv iq 0x238628a2965923 10 Od))&&((((d6 fv 32 33 10 Oe)&&(d6 js 2080 2145 8 Of))&&(d6 js 2080 2145 8 Og))&&(d6 js kr 0x238649218628a28a2 8 Ok)))&&((((d6 fv ju ac9 10 Ol)&&(d6 fz 32 32 9 On))&&(d6 fz 32 32 9 Op))&&(d6 fz 32 33 9 Oq)))&&((((d6 fz gk 0x9249228a3 9 Os)&&(d6 ij gh 0x248a49618a4 10 Ou))&&(d6 gp 32 32 11 Ov))&&(d6 gp gh 0x239269a4861 11 Ow))))&&(((((((d6 ij gy 0x218a28e5 10 Ox)&&(d6 gp 32 32 11 Oy))&&(d6 gp 32 32 11 Pb))&&(d6 gp mm aa8 11 Pc))&&((((d6 fu 32 33 9 Pd)&&(d6 fu 32 33 9 Pe))&&(d6 fu gz 0x8a28a2 9 Pf))&&(d6 fu gz 0x9228a2 9 Pg)))&&((((d6 fu gh 0x249249228a2 9 Ph)&&(d6 fu 32 31 9 Pi))&&(d6 fu gz 0x8628a2 9 Pj))&&(d6 fu 32 33 9 Pk)))&&((((d6 fu gk 0x8a4924962 9 Pl)&&(d6 fu gy 0x249248a1 9 Pm))&&(d6 gb kr 0x218228e58629a39e7 12 Po))&&(d6 iu gz 0x861922 9 Pu))))=AC:=by decide +kernel
abbrev qQ:=H g4
abbrev qS:=G g4
abbrev qU:=F g4
abbrev qW:=E g4
lemma g5:((((((((((d6 iu 32 32 9 Pv)&&(d6 gj gk 0x8a48238e2 9 Px))&&(d6 gm 32 33 11 Qf))&&(d6 gm 32 34 11 Qg))&&((((d6 gm 32 34 11 Qh)&&(d6 gm 32 33 11 Qi))&&(d6 gm 32 34 11 Qj))&&(d6 gm gh 0x259638e38e3 11 Qk)))&&((((d6 c6 gk zm 14 Ql)&&(d6 fp 32 34 13 Qm))&&(d6 gf 32 32 12 Qn))&&(d6 fp 32 32 13 Qo)))&&((((d6 gb km 0x9249269218a79e79e7 12 Qs)&&(d6 gb 32 32 12 Qt))&&(d6 gb 32 33 12 Qu))&&(d6 gb 32 33 12 Qv)))&&(((((((d6 gb 32 33 12 Qw)&&(d6 gb vk vj 12 Qx))&&(d6 fp 32 32 13 Qy))&&(d6 fp 32 34 13 Qz))&&((((d6 fw 2080 2145 11 Ra)&&(d6 iu gz 0x860862 8 Rb))&&(d6 fw gk 0x8a28a28a0 11 Rf))&&(d6 fw 2080 2146 11 Rg)))&&((((d6 fw 2080 2210 11 Rh)&&(d6 fw 2080 2146 11 Ri))&&(d6 fw 32 32 11 Rj))&&(d6 fw 32 34 11 Rk)))&&((((d6 fw 32 34 11 Rl)&&(d6 gw 32 33 9 Rm))&&(d6 gw jb su 9 Rn))&&(d6 gw jb su 9 Ro))))&&(((((((d6 gw 32 33 9 Rp)&&(d6 gw gh 0x229249248a2 9 Rr))&&(d6 fw 32 33 11 Rs))&&(d6 fw 32 34 11 Rt))&&((((d6 fw ju ad1 11 Ru)&&(d6 jc 32 33 9 Rw))&&(d6 jc 32 33 9 Rx))&&(d6 jc gh 0x238a49628a2 9 Sb)))&&((((d6 fp vb va 13 Sc)&&(d6 fp gz 0x8a2924 13 Se))&&(d6 fp 32 33 13 Sf))&&(d6 fp 32 32 13 Sg)))&&((((d6 gx 32 33 9 Sh)&&(d6 gx gy 0x228a2923 9 Si))&&(d6 gx gy 0x248e38a2 9 Sj))&&(d6 gx 32 33 9 Sk))))&&(((((((d6 gx gh 0x249248a38e2 9 Sl)&&(d6 fp mm aa9 13 Sm))&&(d6 c6 gz 0x924965 14 Sn))&&(d6 gu 32 32 10 Sr))&&((((d6 gu 32 32 10 Su)&&(d6 gu 32 32 10 Sv))&&(d6 gu 32 32 10 Sw))&&(d6 gu 32 33 10 Sx)))&&((((d6 gu iq 0x249249249228a2 10 Sy)&&(d6 c6 gk 0x8e58e58e3 14 Te))&&(d6 gf 2080 2145 11 Tf))&&(d6 gw gy 0x238e28e2 9 Tg)))&&((((d6 gf 2080 2081 11 Tj)&&(d6 gf 2080 2209 11 Tk))&&(d6 gf 2080 2145 11 Tl))&&(d6 gf 32 31 11 Tm))))=AC:=by decide +kernel
abbrev qX:=H g5
abbrev qZ:=G g5
abbrev rA:=F g5
abbrev rB:=E g5
lemma k9:(((((((d6 gf 32 34 11 Tn)&&((d6 fs 2080 2080 10 To)&&(d6 fs gz 0x8a18e5 10 Tq)))&&((d6 fs 32 32 10 Tr)&&(d6 fs 2080 2145 10 Ts)))&&((d6 fs 32 32 10 Tu)&&(d6 fs km 0x8628e48e19649248e1 10 Tx)))&&(((((d6 fs 32 32 10 Ty)&&(d6 fs 32 32 10 Tz))&&((d6 fs 32 33 10 Ua)&&(d6 fs 32 32 10 Ub)))&&((d6 fs 32 32 10 Uc)&&(d6 fs iq 0x248a49249218a4 10 Ud)))&&((d6 gf 32 32 11 Ue)&&(d6 fp ic 0x9249249238e1 13 Uh))))&&((((d6 fp gh 0x249268a38e4 13 Uj)&&((d6 fp gk 0x9658628e4 13 Uo)&&(d6 fp 32 31 13 Up)))&&((d6 fp 32 31 13 Uq)&&(d6 fp gr rl 13 Us)))&&((d6 c6 gk zm 14 Ut)&&(d6 ii 32 33 11 Uu))))&&(((((d6 ii 32 33 11 Uv)&&(d6 ii 32 33 11 Uw))&&((d6 ii 32 33 11 Ux)&&(d6 ii kr 0x259649248e38e38e2 11 Uz)))&&((d6 c6 fm rm 14 Vb)&&(d6 c6 gk 0x924965963 14 Vc)))&&((d6 fu ju ad0 8 Vd)&&(d6 c6 fg ny 14 Ve))))=AC:=by decide +kernel
abbrev uS:=G k9
abbrev uV:=E k9
abbrev vM:=H k9
abbrev vS:=F k9
set_option maxHeartbeats 0 in
lemma r4:(((((((b5 ub 19329974272 8594128896 255 0 0 4 [] dL dp)&&(b5 kc 68682880 306184448 jt 0 0 5 [] dM a6))&&(b5 rg 2147512517 5368709378 og 32 32 6 [] dN a6))&&(b5 ib 2150105089 zx jt 0 0 5 [] bV a6))&&((((b5 ux 85458965 306446338 ga 32 32 6 [] bW a6)&&(b5 mq 85459136 33816832 ss 0 0 5 [] bX a6))&&(b5 vf 2214592516 4328521730 511 0 0 3 [] bY a6))&&(b5 wf 85458949 33816578 ss 32 32 4 [] bZ a6)))&&((((b5 rc 85460181 306446594 fx km 0x8e38a28a18a28a1861 8 [] cA a6)&&(b5 s6 2149056704 5368971520 jt 0 0 5 [] cB de))&&(b5 pl 19344130048 1375731712 511 0 0 4 [] cC dc))&&(b5 lk 2232942592 5402525696 jt 2080 2145 6 [] cD de)))&&((((b5 zv 2134080 262656 255 0 0 4 [] cE dc)&&(b5 gc uj vg fi 32 32 9 [] cH ed))&&(b5 lv 67110912 39191576832 255 0 0 4 [] cI dk))&&(b5 kf 2150105120 42958061578 jt 2080 2210 7 [] cJ ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u7:(((((b5 mf yp aa6 ga 32 32 8 [] cK dx)&&((b5 gj po rh fi 32 32 9 [] cL dx)&&(b5 mq 85459136 33816832 ss jb su 7 [] Lz dq)))&&((((b5 gj po rh fi 32 33 9 [fb] Ma dq)&&(b5 sw 18876480 679739904 jt 32 33 6 [] Mb df))&&(b5 jj 19329974320 42962255882 il gz 0x8e2863 8 [] Mc dy))&&(b5 gj po rh fi 32 32 9 [4032,fb] Md eg)))&&((((b5 gj po rh fi 32 32 9 [4032,ff,fb] Me dn)&&(b5 ik yw ob il gz 0x861861 7 [] Mf a6))&&(b5 gj po rh fi gh 0x229248e38e1 9 [4032,ff,fb,fa] Mg dc))&&(b5 rk 2623648 8389130 jt jb su 7 [] Mh el)))&&((((b5 gc uj vg fi 32 33 9 [63,ff] Mi dn)&&(b5 gc uj vg fi 32 33 9 [63,ff,fa] Mj dx))&&(b5 kg 19328925717 5373165570 ga jb 0x218a2 7 [] Mk dc))&&(b5 gc uj vg fi gh 0x218a49248e2 9 [63,ff,fb,fa] Ml dc)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((b5 kz yu L6 ga 2080 2209 7 [] Mm de)&&(b5 md yv ob mr 32 32 8 [] Mn dj))&&(b5 md yv ob mr 32 32 8 [63] Mo a6))&&(b5 lz 17196647488 10066330112 jt 0 0 4 [] Mp a6))&&((((b5 kv 17266900992 zb ga gy 0x228a1862 7 [] Mq dg)&&(b5 fv jz ka fh gh 0x228648e5965 10 [] Mr ed))&&(b5 ft kk kl fi 32 32 9 [] Ms dn))&&(b5 kb 2621633 262666 jt 32 33 6 [] Mt eh)))&&((((b5 ik yw ob il gy 0x218638e3 8 [] Mu dq)&&(b5 ft kk kl fi 32 32 9 [fa] Mv dx))&&(b5 ft kk kl fi 32 32 9 [fb,fa] Mw eg))&&(b5 ft kk kl fi 32 32 9 [ff,fb,fa] Mx dq)))&&((((b5 ft kk kl fi ic 0x9249218e38a3 9 [4032,ff,fb,fa] My dc)&&(b5 fv jz ka fh 32 32 10 [63] Mz dc))&&(b5 mf yp aa6 ga jb 0x228a0 7 [] Na dc))&&(b5 iy yo zk ga 32 32 8 [] Nb dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((b5 iy yo zk ga gk 0x8e38e3861 8 [fb] Nc dc)&&(b5 ua 19346752704 10104340992 gl ic 0x8238a49248e1 9 [] Nd dc))&&(b5 ij yn zj fi ic 0x8e48a28248e3 9 [] Nf dc))&&(b5 fv jz ka fh 2080 2080 10 [fk] Ng dp))&&((((b5 jn yz sq ss 2080 2210 7 [] Nh eo)&&(b5 gq yy zl ga 32 32 8 [ff] Ni eo))&&(b5 gq yy zl ga 32 32 8 [ff,fb] Nj ef))&&(b5 gq yy zl ga 2080 2145 8 [ff,fb,fa] Nk df)))&&((((b5 fv jz ka fh 2080 2145 10 [fk,fd] Nl df)&&(b5 ft kk kl fi 32 32 9 [] Nm ee))&&(b5 ft kk kl fi 32 32 9 [fa] Nn em))&&(b5 ft kk kl fi 32 33 9 [fb,fa] No ei)))&&((((b5 ft kk kl fi 32 33 9 [ff,fb,fa] Np ep)&&(b5 ft kk kl fi gh 0x219248a48e2 9 [4032,ff,fb,fa] Nq dg))&&(b5 nf aa2 40298873090 fi ic 0x8628a48a2924 9 [] Nr de))&&(b5 2929355 2666689 262666 og gz 0x8a28a0 7 [] Ns dc)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((b5 fz mi ms fi gy 0x218628a4 9 [ff] Nt eh)&&(b5 fz mi ms fi 32 32 9 [4032,ff] Nu eb))&&(b5 fz mi ms fi 32 33 9 [4032,ff,fa] Nv dz))&&(b5 fv jz ka fh 2080 2080 10 [fk,fl,fd] Nx dg))&&((((b5 fv jz ka fh 32 33 10 [fk,fe,fl,fd] Ny dh)&&(b5 fv jz ka fh 32 32 10 [fa,fk,fe,fl,fd] Nz dm))&&(b5 fv jz ka fh 32 32 10 [4032,fa,fk,fe,fl,fd] Oa dk))&&(b5 ve 2232942597 5402525698 ga gy 0x218228a0 6 [] Ob a6)))&&((((b5 mn 87032917 407110408 fi ic 0x8618a28a1824 8 [] Oc a6)&&(b5 fv jz ka fh 32 33 10 [63,4032,fb,fa,fk,fe,fl,fd] Oe dl))&&(b5 js 19399889 ac3 gl 2080 2145 8 [] Of dc))&&(b5 js 19399889 ac3 gl 2080 2145 8 [fk] Og df)))&&((((b5 tm 67108900 47915728904 ss 0 0 3 [] Oh a6)&&(b5 nt 2147483845 13958644490 ga jb 0x218a0 6 [] Oi a6))&&(b5 ab6 16779489 704643594 il 32 32 4 [] Oj a6))&&(b5 mb 19396034580 4601151490 ga ic 0x8e38e18e38e1 8 [] Om dh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((b5 fz mi ms fi 32 32 9 [] On dn)&&(b5 zg 2166882496 9831711232 il gy 0x238e38e1 8 [] Oo dq))&&(b5 fz mi ms fi 32 32 9 [ff,fa] Op dq))&&(b5 fz mi ms fi 32 33 9 [4032,ff,fa] Oq ed))&&((((b5 jq 3145797 13958906632 ga 32 32 7 [] Ot dc)&&(b5 gp si so fh 32 32 11 [] Ov dn))&&(b5 gp si so fh gh 0x239269a4861 11 [fa] Ow dq))&&(b5 ij yn zj fi gy 0x218a28e5 10 [] Ox dn)))&&((((b5 gp si so fh 32 32 11 [4032,fa] Oy eg)&&(b5 xp 2216167552 39233519872 il gz 0x8e38e1 8 [] Oz et))&&(b5 s9 19331022900 47257223178 0xffffffffffffff gk 0x965961862 10 [] Pa ec))&&(b5 gp si so fh 32 32 11 [4032,ff,fa] Pb dx)))&&((((b5 fu ji ko fx 32 33 9 [] Pd ea)&&(b5 fu ji ko fx 32 33 9 [fb] Pe dz))&&(b5 fu ji ko fx gz 0x8a28a2 9 [63,fb] Pf eh))&&(b5 fu ji ko fx gz 0x9228a2 9 [63,4032,fb] Pg eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma A0:(((((b5 fu ji ko fx gh 0x249249228a2 9 [63,4032,fb,fa] Ph de)&&(b5 fu ji ko fx 32 31 9 [] Pi dx))&&((b5 fu ji ko fx gz 0x8628a2 9 [fb] Pj dq)&&((b5 fu ji ko fx 32 33 9 [4032,fb] Pk dn)&&(b5 fu ji ko fx gk 0x8a4924962 9 [4032,fb,fa] Pl ed))))&&((b5 xz ji nx fh 32 32 10 [] Pn dc)&&((b5 gb nr nv fq kr 0x218228e58629a39e7 12 [] Po dc)&&(b5 vd 2134016 9663938560 511 0 0 3 [] Pp dw))))&&((b5 jr 2150150145 zx ga gz 0x8e3923 8 [] Pq dw)&&((b5 lx yx sq il jb 0x238a3 8 [] Pr dt)&&(b5 ln 19396037760 39506149632 gl gk 0x8a28a28a2 9 [] Pt dg))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((b5 iu aa4 ze gl gz 0x861922 9 [] Pu dn)&&(b5 iu aa4 ze gl 32 32 9 [fa] Pv dc))&&(b5 ir yl xr fh gh 0x238668648a3 11 [] Pw ei))&&(b5 gj po rh fi gk 0x8a48238e2 9 [] Px dg))&&((((b5 wr 17264806976 40546599168 fi ic 0x8629248a2864 9 [] Py dg)&&(b5 jl aa3 xw ga jb 0x238e1 7 [] Qa dr))&&(b5 jl aa3 xw ga 32 33 7 [fc] Qb dd))&&(b5 tx 19394584596 13321109514 fi gz 0x8618e4 9 [] Qc du)))&&((((b5 oz 85086208 xv il jb su 6 [] Qd dr)&&(b5 gm pp ov gv 32 33 11 [] Qf dr))&&(b5 gm pp ov gv 32 34 11 [fc] Qg dt))&&(b5 gm pp ov gv 32 34 11 [fd,fc] Qh en)))&&((((b5 gm pp ov gv 32 33 11 [fl,fd,fc] Qi du)&&(b5 gm pp ov gv 32 34 11 [fe,fl,fd,fc] Qj ds))&&(b5 fp io fy fj 32 34 13 [] Qm ej))&&(b5 gf mh lr gi 32 32 12 [] Qn dp)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((b5 fp io fy fj 32 32 13 [fc] Qo ex)&&(b5 th 19327352880 35198599170 jt 0 0 5 [] Qp es))&&(b5 kz yu L6 ga 32 32 7 [] Qq dg))&&(b5 lq 19327877168 35211182082 ga 32 33 7 [] Qr es))&&((((b5 gb nr nv fq 32 32 12 [fe] Qt ec)&&(b5 gb nr nv fq 32 33 12 [fe,fd] Qu eb))&&(b5 gb nr nv fq 32 33 12 [fo,fe,fd] Qv dn))&&(b5 gb nr nv fq 32 33 12 [fk,fo,fe,fd] Qw ef)))&&((((b5 fp io fy fj 32 32 13 [] Qy eo)&&(b5 fp io fy fj 32 34 13 [fb] Qz ef))&&(b5 fw kq jv fq 2080 2145 11 [] Ra di))&&(b5 iu aa4 ze gl gz 0x860862 8 [] Rb df)))&&((((b5 s2 87557333 440664842 gn gh 0x228a48e18e3 10 [] Rc df)&&(b5 ou 87031845 48998121480 fi 32 33 8 [] Rd df))&&(b5 ix 2166882337 xk fx gz 0x8628a2 8 [] Re df))&&(b5 fw kq jv fq gk 0x8a28a28a0 11 [fc] Rf df)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((b5 fw kq jv fq 2080 2146 11 [fl,fc] Rg dg)&&(b5 fw kq jv fq 2080 2210 11 [fe,fl,fc] Rh de))&&(b5 fw kq jv fq 2080 2146 11 [fo,fe,fl,fc] Ri dc))&&(b5 fw kq jv fq 32 32 11 [fk,fo,fe,fl,fc] Rj dh))&&((((b5 fw kq jv fq 32 34 11 [fa,fk,fo,fe,fl,fc] Rk dm)&&(b5 fw kq jv fq 32 34 11 [4032,fa,fk,fo,fe,fl,fc] Rl dl))&&(b5 gw ps ow fx 32 33 9 [] Rm ei))&&(b5 gw ps ow fx jb su 9 [ff] Rn ep)))&&((((b5 gw ps ow fx jb su 9 [4032,ff] Ro ee)&&(b5 gw ps ow fx 32 33 9 [4032,ff,fa] Rp em))&&(b5 xc 70256640 47924118272 og 32 32 6 [] Rq dg))&&(b5 gw ps ow fx gh 0x229249248a2 9 [4032,ff,fb,fa] Rr dg)))&&((((b5 fw kq jv fq 32 33 11 [4032,ff,fa,fk,fo,fe,fl,fc] Rs dj)&&(b5 fw kq jv fq 32 34 11 [63,4032,ff,fa,fk,fo,fe,fl,fc] Rt dk))&&(b5 ke aa5 xl ga 32 33 7 [] Rv ea))&&(b5 jc yr xh fh 32 33 9 [] Rw er)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((b5 jc yr xh fh 32 33 9 [4032] Rx ek)&&(b5 ke aa5 xl ga jb 0x218a2 6 [] Ry dk))&&(b5 wi 19327356080 43922752010 fi gz 0x8a18a2 6 [] Rz df))&&(b5 ac0 83887189 402653960 ga 32 32 5 [] Sa df))&&((((b5 wv aa2 49023025930 gn 32 32 10 [] Sd de)&&(b5 fp io fy fj gz 0x8a2924 13 [fl,fd,fc] Se eu))&&(b5 fp io fy fj 32 33 13 [fe,fl,fd,fc] Sf dz))&&(b5 fp io fy fj 32 32 13 [fo,fe,fl,fd,fc] Sg ed)))&&((((b5 gx sk ry fi 32 33 9 [] Sh eb)&&(b5 gx sk ry fi gy 0x228a2923 9 [fa] Si eh))&&(b5 gx sk ry fi gy 0x248e38a2 9 [4032,fa] Sj ea))&&(b5 gx sk ry fi 32 33 9 [4032,fb,fa] Sk dz)))&&((((b5 lx yx sq il jb 0x21861 7 [] So dd)&&(b5 wl 17198977024 xj fi gz 0x8228a2 8 [] Sp dd))&&(b5 gu pn lu gn 32 32 10 [] Sr dr))&&(b5 wq 17265020928 xt gl 32 32 9 [] Ss dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((b5 gu pn lu gn 32 32 10 [fc] Su dt)&&(b5 gu pn lu gn 32 32 10 [fd,fc] Sv du))&&(b5 gu pn lu gn 32 32 10 [fe,fd,fc] Sw ds))&&(b5 gu pn lu gn 32 33 10 [fo,fe,fd,fc] Sx dw))&&((((b5 rx 1048613 39737098240 jt 0 0 3 [] Sz dj)&&(b5 ts 84934693 xv il 32 33 5 [] Ta dj))&&(b5 tf 17264803893 xt gl gy 0x228228a4 8 [] Tb dj))&&(b5 jw aa1 xu fi gy 0x208a48a2 8 [] Tc dd)))&&((((b5 ww 2214783140 xd fh iq 0x249218618628a2 10 [] Td dd)&&(b5 gf mh lr gi 2080 2145 11 [] Tf dh))&&(b5 kt ym xg ml 32 32 10 [] Th dv))&&(b5 kt ym xg ml 32 33 10 [fc] Ti dk)))&&((((b5 gf mh lr gi 2080 2081 11 [fa] Tj dk)&&(b5 gf mh lr gi 2080 2209 11 [fb,fa] Tk dj))&&(b5 gf mh lr gi 2080 2145 11 [63,fb,fa] Tl dl))&&(b5 gf mh lr gi 32 31 11 [63,ff,fb,fa] Tm de)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((b5 gf mh lr gi 32 34 11 [63,ff,fb,fa,fo] Tn df)&&(b5 fs jp jm fh 2080 2080 10 [] To dh))&&(b5 wp 19412811776 lu mr jb 0x21860 8 [] Tp dl))&&(b5 fs jp jm fh gz 0x8a18e5 10 [fa] Tq el))&&((((b5 fs jp jm fh 32 32 10 [fa,fc] Tr dl)&&(b5 fs jp jm fh 2080 2145 10 [ff,fa] Ts dj))&&(b5 fs jp jm fh 32 32 10 [63,ff,fa] Tu dv))&&(b5 lp yq xx fi 2080 2144 8 [] Tv dl)))&&((((b5 lp yq xx fi gy 0x218a28a0 8 [ff] Tw a6)&&(b5 fs jp jm fh 32 32 10 [63,ff,fa,fc] Ty dk))&&(b5 fs jp jm fh 32 32 10 [63,ff,fb,fa,fc] Tz dp))&&(b5 fs jp jm fh 32 33 10 [63,ff,fb,fa,fd,fc] Ua dg)))&&((((b5 fs jp jm fh 32 32 10 [63,ff,fb,fa,fe,fd,fc] Ub dc)&&(b5 fs jp jm fh 32 32 10 [63,ff,fb,fa,fk,fe,fd,fc] Uc de))&&(b5 gf mh lr gi 32 32 11 [63,ff,fb,fa,fo,fl] Ue a6))&&(b5 mx 17250123828 48196747272 fi jb 0x21862 8 [] Ug df)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((b5 fp io fy fj ic 0x9249249238e1 13 [] Uh dy)&&(b5 wz 2214594724 xd fx 32 32 9 [] Ui dv))&&(b5 fp io fy fj gh 0x249268a38e4 13 [fa] Uj dv))&&(b5 ok yz xj 0x7ffffff 2080 2145 6 [] Uk dh))&&((((b5 wm 17198743601 xi fx gk 0x8a49228a0 9 [] Ul dl)&&(b5 wo 17181966384 43901779976 og 32 32 7 [] Um dl))&&(b5 pt 2150105281 9663939082 il 2080 2080 7 [] Un dc))&&(b5 fp io fy fj gk 0x9658628e4 13 [fb,fa] Uo el)))&&((((b5 fp io fy fj 32 31 13 [ff,fb,fa] Up et)&&(b5 fp io fy fj 32 31 13 [4032,ff,fb,fa] Uq ej))&&(b5 wh 17246981172 48184165128 fi gk 0x8228a3863 7 [] Ur a6))&&(b5 ii sj nx ig 32 33 11 [] Uu dw)))&&((((b5 ii sj nx ig 32 33 11 [fk] Uv ds)&&(b5 ii sj nx ig 32 33 11 [fk,fo] Uw du))&&(b5 ii sj nx ig 32 33 11 [fk,fo,fe] Ux dt))&&(b5 zy 2231398597 5402263810 0x3ffffffffffff 2080 2080 7 [] Uy a6)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vh:((b5 tn 2167058465 xk fh ic 0x8618a28a28a2 10 [] Va dd)&&(b5 fu ji ko fx ju ad0 8 [] Vd a6))=AC:=by decide +kernel
lemma s0:a5 ub dp 4:=f8 (N (H tC)) a9 (H (H r4))
lemma s1:a5 vn di 4:=Z (N (H tD)) s0
lemma h5:a5 uy dc 4:=Z (O (H tD)) s1
lemma t6:a5 vm dc 4:=Z (N (G tD)) h5
lemma Bp:a5 s7 dc 4:=Z (O (G tD)) t6
lemma Jd:a5 pw dc 4:=Z (N (F tD)) Bp
lemma Bq:d4 kc 5:=o9 (O (H tC)) a9 (G (H r4))
lemma M4:d4 kn 5:=e7 (Z (O (F tD)) (b9 Bq))
lemma M5:d4 ia 5:=e7 (Z (N (E tD)) (b9 M4))
lemma Br:d4 rg 6:=o9 (N (G tC)) (I M5 a9) (F (H r4))
lemma cN:d4 xq 6:=e7 (Z (O (E tD)) (b9 Br))
lemma cO:d4 ab8 6:=e7 (Z (N (H tE)) (b9 cN))
lemma S3:d4 pk 6:=e7 (Z (O (H tE)) (b9 cO))
lemma Ba:d4 ki 6:=e7 (Z (N (G tE)) (b9 S3))
lemma cP:d4 rd 6:=e7 (Z (O (G tE)) (b9 Ba))
lemma Bb:d4 sh 6:=e7 (Z (N (F tE)) (b9 Br))
lemma Ih:d4 uh 6:=e7 (Z (O (F tE)) (b9 Bb))
lemma Ii:d4 wd 6:=e7 (Z (N (E tE)) (b9 Ih))
lemma H7:d4 ib 5:=o9 (O (G tC)) a9 (E (H r4))
lemma L7:d4 li 5:=e7 (Z (O (E tE)) (b9 H7))
lemma H8:d4 ie 5:=e7 (Z (N (H tF)) (b9 L7))
lemma Ij:d4 tc 5:=e7 (Z (O (H tF)) (b9 H8))
lemma Bc:d4 ma 5:=e7 (Z (N (G tF)) (b9 Ij))
lemma L8:d4 jy 5:=e7 (Z (O (G tF)) (b9 Bc))
lemma M0:d4 ks 5:=e7 (Z (N (F tF)) (b9 L8))
lemma H9:d4 od 5:=e7 (Z (O (F tF)) (b9 M0))
lemma Ik:d4 ux 6:=o9 (N (F tC)) (I H9 a9) (H (G r4))
lemma S4:d4 s4 6:=e7 (Z (N (E tF)) (b9 Ik))
lemma M1:d4 ip 5:=e7 (Z (O (E tF)) (b9 M5))
lemma M2:d4 iv 5:=e7 (Z (N (H tG)) (b9 M1))
lemma cQ:d4 it 5:=e7 (Z (O (H tG)) (b9 M2))
lemma Il:d4 ja 5:=e7 (Z (N (G tG)) (b9 cQ))
lemma S5:d4 lj 5:=e7 (Z (O (G tG)) (b9 Il))
lemma S6:d4 je 5:=e7 (Z (N (F tG)) (b9 Bq))
lemma cR:d4 mq 5:=o9 (O (F tC)) a9 (G (G r4))
lemma Bd:d4 zw 5:=e7 (Z (O (F tG)) (b9 cR))
lemma cS:d4 5768598 5:=e7 (Z (N (E tG)) (b9 Bd))
lemma cT:d4 vf 3:=o9 (N (E tC)) a9 (F (G r4))
lemma Im:d4 mt 3:=e7 (Z (O (E tG)) (b9 cT))
lemma In:d4 vi 3:=e7 (Z (N (H tH)) (b9 Im))
lemma Io:d4 L9 3:=e7 (Z (N (G tH)) (b9 (e7 (Z (O (H tH)) (b9 In)))))
lemma cU:d4 wf 4:=o9 (O (E tC)) (I Io a9) (E (G r4))
lemma cV:d4 yj 4:=e7 (Z (O (G tH)) (b9 cU))
lemma cW:d4 5506389 4:=e7 (Z (N (E tH)) (b9 (e7 (Z (O (F tH)) (b9 (e7 (Z (N (F tH)) (b9 cV))))))))
lemma S7:d4 rc 8:=o9 (N (H tI)) (I cP (I Ii (I S4 (I S5 (I S6 (I Bq (I Ik (I cS (I cR (I Bd (I cW (I (e7 (Z (O (E tH)) (b9 cW))) a9)))))))))))) (H (F r4))
lemma Ip:a5 s6 de 5:=f8 (O (H tI)) a9 (G (F r4))
lemma Be:a5 pl dc 4:=f8 (N (G tI)) a9 (F (F r4))
lemma Bf:a5 mv dh 4:=Z (N (H tJ)) Be
lemma cX:a5 mt de 4:=Z (O (H tJ)) Bf
lemma cY:a5 L0 de 4:=Z (N (G tJ)) cX
lemma Bg:a5 uz dc 4:=Z (O (G tJ)) Jd
lemma Bh:a5 oe dc 4:=Z (N (F tJ)) Bg
lemma cZ:a5 lk de 6:=f8 (O (G tI)) (I cY (I (Z (O (F tJ)) Bh) a9)) (E (F r4))
lemma dB:a5 kn de 6:=Z (N (E tJ)) cZ
lemma Bi:a5 jx de 6:=Z (O (E tJ)) dB
lemma F3:a5 ia de 6:=Z (N (H tK)) Bi
lemma Iq:a5 zv dc 4:=f8 (N (F tI)) a9 (H (E r4))
lemma dC:a5 51130368 dc 4:=Z (O (H tK)) Iq
lemma dD:a5 St dc 4:=Z (N (G tK)) dC
lemma dE:a5 aa0 dc 4:=Z (O (G tK)) dD
lemma dF:a5 kp dc 4:=Z (N (F tK)) dE
lemma M3:a5 kp de 4:=Z (O (F tK)) dF
lemma dG:a5 2470 de 4:=Z (N (E tK)) s1
lemma Bj:a5 455 de 4:=Z (O (E tK)) dG
lemma Ir:a5 rf de 4:=Z (N (H tL)) M3
lemma Is:a5 ad7 dc 4:=Z (O (H tL)) Iq
lemma It:a5 798723 dc 4:=Z (N (G tL)) Is
lemma Iu:a5 rf dc 4:=Z (O (G tL)) It
lemma dH:a5 1573254 de 4:=Z (N (F tL)) Iu
lemma Iv:a5 lm de 4:=Z (O (F tL)) dH
lemma Iw:a5 aa7 di 4:=Z (N (E tL)) Bg
lemma Ix:a5 ti di 4:=Z (O (E tL)) Iw
lemma S8:a5 pm dc 4:=Z (N (H rO)) Ix
lemma q4O:b5 lg 2149056709 5368971522 ga iq 0x238e38638e3862 8 [] cG de=AC:=by decide +kernel
lemma Iy:a5 lg de 8:=f8 (O (F tI)) (I Ip (I F3 (I M3 (I Bj (I Ir (I dB (I Iv (I dH (I (Z (O (H rO)) S8) a9))))))))) q4O
lemma S9:a5 jf dj 8:=Z (N (G rO)) Iy
lemma Bk:a5 kg dj 8:=Z (O (G rO)) S9
lemma dI:a5 2883595 dc 4:=Z (N (E rO)) (Z (O (F rO)) Be)
lemma Bl:a5 vo di 4:=Z (O (E rO)) dI
lemma Iz:a5 lv dk 4:=f8 (N (E tI)) a9 (F (E r4))
lemma Ja:a5 vx dg 4:=Z (N (G sN)) (Z (O (H sN)) (Z (N (H sN)) Iz))
lemma Jb:a5 uf df 4:=Z (O (G sN)) Ja
lemma T0:a5 pu dc 4:=Z (N (F sN)) Jb
lemma Bm:a5 rv di 4:=Z (O (F sN)) T0
lemma dJ:a5 ib ed 7:=Z (O (E sN)) (f8 (O (E tI)) (I (c5 (N (E sN)) Bl) (I (c5 (N (E sN)) Bm) a9)) (E (E r4)))
lemma Bn:a5 iw ei 7:=Z (N (H uY)) dJ
lemma dK:a5 jo ec 7:=Z (O (H uY)) Bn
lemma Jc:a5 nq dx 7:=Z (N (G uY)) dK
lemma K2:a5 s3 dc 4:=Z (O (G uY)) dC
lemma K3:a5 kj dc 4:=Z (N (F uY)) dD
lemma P7:a5 pr dc 4:=Z (O (F uY)) K3
lemma Y0:a5 oj dc 4:=Z (N (E uY)) P7
lemma Ev:a5 mq dq 7:=f8 (O (H tM)) (I (c5 q4P K2) (I (c5 q4P Y0) (I (c5 q4P t6) a9))) (O (O (H u7)))
lemma Vi:a5 11537152 di 4:=Z (N (H uZ)) Bl
lemma Vj:a5 10750528 df 4:=Z (O (H uZ)) Vi
lemma Y1:a5 sw df 6:=f8 (N (G tM)) (I Vj a9) (G (G u7))
lemma Y2:a5 jh de 6:=Z (N (G uZ)) Y1
lemma P8:a5 jd dg 6:=Z (O (G uZ)) Y2
lemma F0:a5 ib dc 6:=Z (N (F uZ)) P8
lemma Vk:a5 kf di 6:=Z (O (F uZ)) F0
lemma Vl:d4 jk 5:=e7 (Z (N (E uZ)) (b9 L8))
lemma Y3:a5 jj dy 8:=f8 (O (G tM)) (I (c5 q4W Bm) (I (c5 q4W Vk) (I (c8 2015 Vl) (I (c5 q4W Ix) a9)))) (F (G u7))
lemma Vm:a5 nz dv 8:=Z (N (H tN)) Y3
lemma Ew:a5 jg dv 8:=Z (O (H tN)) Vm
lemma Vn:a5 ik eg 8:=Z (N (G tN)) Ew
lemma Vo:a5 jg dy 8:=Z (O (G tN)) Ew
lemma Vp:a5 ik dn 8:=Z (N (F tN)) Vo
lemma Y4:d4 mo 5:=e7 (Z (O (F tN)) (b9 M0))
lemma Vq:d4 ac1 5:=e7 (Z (N (E tN)) (b9 Y4))
lemma Y5:d4 kx 5:=e7 (Z (O (E tN)) (b9 Vq))
lemma H3:d4 jo 5:=e7 (Z (N (H tO)) (b9 Y5))
lemma Ey:d4 iw 5:=e7 (Z (O (H tO)) (b9 Bc))
lemma F1:d4 ik 7:=o9 (N (F tM)) (I M2 (I S6 (I H3 (I Ey a9)))) (G (F u7))
lemma Ez:d4 lk 5:=e7 (Z (N (G tO)) (b9 M4))
lemma Vr:a5 nd df 4:=Z (O (G tO)) Jb
lemma Y6:a5 nd dc 4:=Z (N (F tO)) Vr
lemma Vs:a5 ac7 dc 4:=Z (O (F tO)) Y6
lemma Fa:a5 ld dc 6:=Z (N (E tO)) F0
lemma Y7:a5 nq dc 6:=Z (O (E tO)) Fa
lemma Vt:a5 gj dc 9:=k8 (f2 fb wB (d9 (d8 wC (G (H qQ))) (I (f8 (N (H tM)) (I Jc a9) (N (H u7))) a9) (N (O (H u7)))) (f1 wK (f2 4032 sA (d9 (d8 wC (F (H qQ))) (I Ev a9) (H (G u7))) (f1 (O (F q4Q)) (f2 ff sB (d9 (d8 wC (E (H qQ))) (I Vn a9) (E (G u7))) (f1 (O (G q4Q)) (f2 fa rI (d9 (d8 wC (H (G qQ))) (I Vp a9) (H (F u7))) (f1 (O (H q4Q)) (d9 (d8 wC (G (G qQ))) (I (c8 4031 F1) (I (c8 4031 M1) (I (c8 4031 Ez) (I (c8 4031 H3) (I Vs (I Bh (I Y7 a9))))))) (F (F u7)))))))))))
lemma Vu:a5 gc dp 9:=Z (N (H tP)) Vt
lemma Fb:a5 gc dl 9:=Z (O (H tP)) Vu
lemma Fc:a5 ad4 di 4:=Z (O (G tP)) Iu
lemma Vv:a5 rk el 7:=f8 (O (F tM)) (I (c5 qR Fc) (I (c5 qR s1) (I (c5 qR Bl) a9))) (E (F u7))
lemma Y8:a5 mg dz 7:=Z (O (F tP)) Vv
lemma Y9:a5 it dn 7:=Z (N (E tP)) Y8
lemma Z0:a5 la dg 6:=Z (O (E tP)) cZ
lemma K4:a5 it dc 6:=Z (N (H qK)) Z0
lemma Vw:a5 kg dc 7:=f8 (N (E tM)) (I Bp (I S8 (I (c8 4031 M4) a9))) (F (E u7))
lemma Fd:a5 gc dc 9:=k8 (f2 63 vA (d9 (d8 (H pK) (H (H qQ))) (I (c5 vB Bk) a9) (G (E r4))) (f1 wL (f2 ff sB (P6 [63] (c5 (N (G tP)) Fb)) (f1 (O (G qK)) (f2 fa rI (d9 (d8 (H pK) (F (G qQ))) (I Y9 a9) (H (E u7))) (f1 (N (G qK)) (f2 fb wB (d9 (d8 (H pK) (E (G qQ))) (I Jc a9) (G (E u7))) (f1 (O (H qK)) (d9 (d8 (H pK) (H (F qQ))) (I Y7 (I (c8 4031 Ez) (I Bh (I S8 (I K3 (I K4 (I Vw a9))))))) (E (E u7)))))))))))
lemma Vx:a5 1311045 dc 4:=Z (N (E qK)) Y0
lemma K5:a5 kb dc 6:=Z (O (E qK)) F3
lemma Vy:a5 rk di 6:=Z (N (H rE)) K5
lemma Vz:a5 rj di 6:=Z (O (H rE)) Vy
lemma Fe:a5 oi dc 6:=Z (N (G rE)) Vz
lemma Ff:a5 kz de 7:=f8 (O (E tM)) (I Ip (I (c8 3967 cV) a9)) (H (H r6))
lemma P9:a5 lc dj 7:=Z (O (G rE)) Ff
lemma Z1:a5 me dj 7:=Z (N (F rE)) P9
lemma Fg:a5 ui dg 4:=Z (N (E rE)) Jb
lemma Fh:d4 lz 4:=o9 (N (G tQ)) a9 (E (H r6))
lemma Wa:d4 zi 4:=e7 (Z (N (H sY)) (b9 (e7 (Z (O (E rE)) (b9 Fh)))))
lemma Z2:d4 ru 4:=e7 (Z (O (H sY)) (b9 Wa))
lemma Fi:a5 ud dc 4:=Z (N (F sY)) T0
lemma Fj:a5 tz dg 4:=Z (O (F sY)) Fi
lemma Wb:a5 kv dg 7:=f8 (O (G tQ)) (I Fg (I (c8 3839 Y5) (I (c8 3839 H3) (I (c8 3839 (e7 (Z (O (G sY)) (b9 (e7 (Z (N (G sY)) (b9 Z2))))))) (I Fj a9))))) (H (G r6))
lemma Wc:a5 gq dj 7:=Z (N (E sY)) Wb
lemma Q0:a5 re dk 4:=Z (N (H sZ)) Bm
lemma Fk:a5 lj dm 6:=Z (N (G sZ)) K4
lemma K6:a5 ja dh 6:=Z (O (G sZ)) Fk
lemma Wd:a5 la dh 6:=Z (N (F sZ)) K6
lemma We:a5 kb eh 6:=f8 (N (F tQ)) (I (c5 pZ Ir) a9) (E (G r6))
lemma Wf:a5 vl eh 6:=Z (O (E sZ)) We
lemma Z3:a5 iv dq 6:=Z (N (H q4S)) Wf
lemma Fl:a5 ik dq 8:=f8 (O (F tQ)) (I (c5 q4P P7) (I (c5 q4P Y0) (I (c5 wJ (Z (O (H sZ)) Q0)) (I (c5 wJ (Z (O (F sZ)) Wd)) (I Z3 a9))))) (H (F r6))
lemma Z4:a5 ft dc 9:=k8 (f2 fa rI (d9 (d8 qF (F (F qQ))) (I Vp a9) (F (G r6))) (f1 qG (f2 fb wB (d9 (d8 qF (E (F qQ))) (I (Z (N (G q4S)) Fl) a9) (G (F r6))) (f1 uW (f2 ff sB (d9 (d8 qF (H (E qQ))) (I Vn a9) (F (F r6))) (f1 (O uX) (f2 4032 sA (d9 (d8 qF (G (E qQ))) (I Fl a9) (E (F r6))) (f1 (N uX) (d9 (d8 qF (F (E qQ))) (I (c8 4031 S6) (I (Z (O (G q4S)) Fe) (I (c8 4031 Y4) (I (c8 4031 Bc) (I (c8 4031 F1) (I Y6 (I Bg (I P7 a9)))))))) (H (E r6)))))))))))
lemma Wg:a5 mf dc 7:=f8 (N (E tQ)) (I Y7 (I K2 (I P7 a9))) (F (E r6))
lemma Fm:a5 vh dc 4:=Z (N (H tR)) K2
lemma Q1:a5 ns dc 6:=Z (O (H tR)) K5
lemma Fn:a5 uk dc 4:=Z (N (G tR)) T0
lemma Z5:a5 iy dc 8:=k8 (f2 fb wB (d9 (O (E tQ)) (I Jc a9) (E (E r6))) (f1 wK (d9 (N (H tS)) (I Y7 (I Fa (I Fi (I Y6 (I Vs (I Fn a9)))))) (H (H r7)))))
lemma Wh:a5 ua dc 9:=f8 (O (H tS)) (I Wg (I (c8 4031 Y4) (I h5 (I P7 (I Fm (I Q1 (I (c8 4031 Bc) (I Z5 a9)))))))) (G (H r7))
lemma Fo:a5 ly dl 8:=Z (O (F tR)) Z5
lemma Fp:a5 gq dl 8:=Z (N (E tR)) Fo
lemma Fq:a5 jn eo 7:=f8 (N (G tS)) (I (c5 wM Q0) (I (c5 (O (H sC)) Vr) a9)) (H (G r7))
lemma Wi:a5 jn ef 7:=Z (N (G sC)) Fq
lemma H4:a5 im dg 6:=Z (O (G sC)) P8
lemma F2:a5 ie dg 6:=Z (N (F sC)) H4
lemma Wj:a5 jk df 6:=Z (O (F sC)) F2
lemma Wk:a5 jy df 6:=Z (N (E sC)) Wj
lemma Z6:a5 mw df 6:=Z (O (E sC)) Y1
lemma Fr:a5 ks df 6:=Z (N (H rJ)) Z6
lemma Q2:a5 gq df 8:=k8 (f2 ff (O (F rJ)) (P6 [] (c5 (O (E tR)) Fp)) (f1 sO (f2 fb (O (G rJ)) (d9 (d8 (H pE) (F (H qS))) (I Fq a9) (G (G r7))) (f1 (N (F rJ)) (f2 fa (O (H rJ)) (d9 (d8 (H pE) (E (H qS))) (I Wi a9) (F (G r7))) (f1 (N (G rJ)) (d9 (d8 (H pE) (H (G qS))) (I Wk (I Fr a9)) (E (G r7)))))))))
lemma Wl:a5 ly df 8:=Z (O (E rJ)) Q2
lemma Wm:a5 iy dk 8:=Z (N (H tA)) Q2
lemma Fs:a5 kv dh 8:=Z (O (H tA)) Wm
lemma Wn:a5 mz em 8:=Z (O (G tA)) Fl
lemma Wo:a5 je ep 7:=Z (N (F tA)) Y8
lemma Z7:a5 iw dg 6:=Z (O (F tA)) F2
lemma Q3:a5 kc dg 6:=Z (N (E tA)) Z0
lemma Wp:a5 je dg 6:=Z (O (E tA)) Q3
lemma Wq:a5 oj dg 4:=Z (N (H qT)) Y0
lemma Wr:a5 ft dg 9:=k8 (f2 fa (N (F qT)) (d9 (d8 qF (F (G qS))) (I (c5 pV Fs) a9) (G (F r7))) (f1 qG (f2 fb (O wN) (d9 (d8 qF (E (G qS))) (I Wn a9) (F (F r7))) (f1 uW (f2 ff (N wN) (d9 (d8 qF (H (F qS))) (I Bn a9) (E (F r7))) (f1 (O uX) (f2 4032 (O (H qT)) (d9 (d8 qF (G (F qS))) (I Wo a9) (H (E r7))) (f1 (N uX) (d9 (d8 qF (F (F qS))) (I Z7 (I (c8 3839 Vq) (I Ja (I Wp (I Wq (I Fg (I Wb a9))))))) (G (E r7)))))))))))
lemma Z8:a5 ip de 6:=Z (N (E qT)) F3
lemma Ws:a5 nf de 9:=f8 (O (G tS)) (I Bj (I cY (I Y2 (I F3 (I (Z (O (F qT)) Bj) (I Z8 (I Bi (I (Z (O (E qT)) Wg) a9)))))))) (F (E r7))
lemma Z9:a5 fz dl 9:=Z (N (H sI)) Ws
lemma Wt:a5 rd dm 7:=Z (N (G sI)) (f8 (N (F tS)) (I K5 (I Is (I It (I Iq a9)))) (E (E r7)))
lemma Ft:a5 ki dc 7:=Z (O (G sI)) Wt
lemma Wu:a5 yc de 7:=Z (O (F sI)) Ff
lemma Wv:a5 iz eb 8:=Z (N (E sI)) Wn
lemma nP:b5 fz mi ms fi gk 0x9249218e2 9 [63,4032,ff,fa] Nw de=AC:=by decide +kernel
lemma Ww:a5 gx dj 9:=Z (N (H tT)) (k8 (f2 ff (O (E qC)) (P6 [] (c5 (O (H sI)) Z9)) (f1 sO (f2 4032 wO (d9 (d8 rD (E (F qS))) (I (c5 pZ M3) (I Wf (I We (I (c5 pZ (Z (N (F sI)) Ft)) (I (c5 pZ Wu) a9))))) (H (H r8))) (f1 (N (E qC)) (f2 fa wP (d9 (d8 rD (H (E qS))) (I Wv a9) (G (H r8))) (f1 (N (F qC)) (f2 63 wQ (d9 (d8 rD (G (E qS))) (I Y8 a9) (F (H r8))) (f1 (N (G qC)) (d9 (d8 rD (F (E qS))) (I (Z (O (E sI)) K4) (I (c8 3967 H7) (I Wu (I M3 (I Ir (I (Z (N (H qC)) Iv) a9)))))) nP))))))))))
lemma Wx:a5 ft dk 9:=Z (O (G tT)) Z4
lemma Fu:a5 ad6 dj 4:=Z (N (F tT)) Iv
lemma Aa:a5 pw dj 4:=Z (O (F tT)) Fu
lemma Wy:a5 7340060 dj 4:=Z (N (E tT)) Aa
lemma Wz:d4 6293016 3:=e7 (Z (O (E tT)) (b9 In))
lemma Ab:d4 mz 7:=e7 (Z (O (H tU)) (b9 F1))
lemma Q4:d4 kb 5:=e7 (Z (N (G tU)) (b9 M1))
lemma Q5:d4 oi 5:=e7 (Z (O (G tU)) (b9 Q4))
lemma Fv:d4 rj 5:=e7 (Z (N (F tU)) (b9 Q5))
lemma Ac:d4 zu 5:=e7 (Z (O (F tU)) (b9 Fv))
lemma Xa:d4 ve 6:=o9 (O (F tS)) (I Ez (I cT (I (e7 (Z (O (E tU)) (b9 Io))) (I M4 (I cU a9))))) (E (G r8))
lemma Fw:d4 ad5 6:=e7 (Z (O (H tV)) (b9 (e7 (Z (N (H tV)) (b9 Xa)))))
lemma Xb:d4 mn 8:=o9 (N (E tS)) (I (e7 (Z (N (H tU)) (b9 Wz))) (I Ab (I Ii (I Ac (I M0 (I Q5 (I (e7 (Z (N (E tU)) (b9 Ik))) (I (e7 (Z (N (G tV)) (b9 Fw))) a9)))))))) (H (F r8))
set_option maxHeartbeats 0 in
lemma nQ:b5 fv jz ka fh iq 0x238628a2965923 10 [4032,fb,fa,fk,fe,fl,fd] Od dj=AC:=by decide +kernel
lemma Xc:d4 ya 4:=e7 (Z (O (G tV)) (b9 Fh))
lemma Fx:a5 mo df 6:=Z (N (F tV)) Y1
lemma Xd:d4 tm 3:=o9 (O (E tS)) a9 (H (E r8))
lemma Xe:d4 xf 3:=e7 (Z (N (E tV)) (b9 Xd))
lemma Ad:d4 rt 3:=e7 (Z (O (E tV)) (b9 Xe))
lemma Fy:d4 ta 3:=e7 (Z (N (H tW)) (b9 Ad))
lemma Xf:d4 zf 3:=e7 (Z (N (G tW)) (b9 (e7 (Z (O (H tW)) (b9 Fy)))))
lemma Q6:d4 nt 6:=o9 (N (H tX)) (I M5 (I Xf (I Wa a9))) (G (E r8))
lemma Xg:d4 ky 6:=e7 (Z (N (F tW)) (b9 (e7 (Z (O (G tW)) (b9 Q6)))))
lemma Ae:d4 uw 6:=e7 (Z (O (F tW)) (b9 Xg))
lemma Xh:d4 ac2 6:=e7 (Z (N (E tW)) (b9 Ae))
lemma Xi:d4 ab7 3:=e7 (Z (O (E tW)) (b9 Ad))
lemma nR:b5 js 19399889 ac3 gl kr 0x238649218628a28a2 8 [fk,fl] Ok a6=AC:=by decide +kernel
lemma Fz:d4 js 8:=e7 (k8 (f2 fk vC (d9 (d8 wR (G (G qU))) (I K5 (I Q1 a9)) (F (F r8))) (f1 wS (f2 fl vD (d9 (d8 wR (F (G qU))) (I Fr (I Fx a9)) (E (F r8))) (f1 (O (G qE)) (d9 (d8 wR (E (G qU))) (I (b9 Y4) (I (b9 M0) (I (b9 H9) (I (b9 (e7 (Z (O (F tV)) (b9 Q4)))) (I (b9 Q4) (I (b9 Xh) (I (b9 S4) (I (b9 Wz) (I (b9 Io) (I (b9 Fw) (I (b9 (e7 (Z (O (H qE)) (b9 (e7 (Z (N (H qE)) (b9 (o9 (O (H tX)) (I Xi a9) (F (E r8)))))))))) a9))))))))))) nR))))))
lemma Xj:d4 ab5 8:=e7 (Z (N (E qE)) (b9 Fz))
lemma Q7:d4 ku 8:=e7 (Z (O (E qE)) (b9 Xj))
lemma Xk:d4 ln 8:=e7 (Z (N (H qH)) (b9 Q7))
lemma Xl:d4 ll 8:=e7 (Z (O (H qH)) (b9 Xk))
lemma Af:d4 sc 8:=e7 (Z (N (G qH)) (b9 Xl))
set_option maxHeartbeats 0 in
lemma nS:b5 fv jz ka fh ju ac9 10 [63,4032,ff,fb,fa,fk,fe,fl,fd] Ol a6=AC:=by decide +kernel
lemma K7:d4 fv 10:=e7 (k8 (f2 fk vC (f2 63 vA (d9 (d8 rP (G (F qQ))) (I (c5 pW Jd) (I (c5 pW K3) (I (c5 pW Vx) (I (c5 pW Fe) (I (c8 4030 L8) (I (c8 4030 (e7 (k8 (f2 63 sP (d9 (N (H tQ)) (I Z1 a9) (G (H r6))) (f1 wL (d9 (O (H tQ)) (I (b9 F1) a9) (F (H r6)))))))) (I (c5 vB Wc) a9))))))) (G (G r6))) (f1 wL (d9 (d8 rP (E (E qQ))) (I Z4 a9) (G (E r6))))) (f1 wS (f2 fd (N (H rQ)) (d9 (d8 rP (G (H qS))) (I (Z (O (G tR)) Wh) (I (Z (N (F tR)) (f8 (d8 wT (H (H qS))) (I (c8 4031 L8) (I (c8 4031 H9) (I K3 (I Z5 (I K4 (I F0 (I dI (I (c8 4031 M0) a9)))))))) (F (H r7)))) a9)) (E (H r7))) (f1 (O (H rQ)) (f2 fl vD (d9 (d8 rP (G (G qS))) (I Q2 (I Wl a9)) (H (F r7))) (f1 (O (E qL)) (f2 fe wU (d9 (d8 rP (E (E qS))) (I Wr (I (Z (O (H tT)) Ww) a9)) (E (H r8))) (f1 (N (E qL)) (f2 fa vE (d9 (d8 rP (H (H qU))) (I Fs a9) (H (G r8))) (f1 (N (F qL)) (f2 4032 (O (H qL)) (d9 (d8 rP (G (H qU))) (I (Z (N (G tT)) Wr) a9) (G (G r8))) (f1 (N (G qL)) (f2 fb vF (d9 (d8 rP (F (H qU))) (I Wx a9) (F (G r8))) (f1 (N (H qL)) (f2 63 sP (d9 (d8 rP (E (H qU))) (I (c8 4094 Ih) (I (c8 4094 L8) (I Wy (I Aa (I Z1 (I P9 (I Wc (I (c8 4094 Xb) (I (c8 4094 Ii) a9))))))))) nQ) (f1 (N (E qH)) (f2 ff sQ (d9 (d8 rP (H (G qU))) (I Fo a9) (G (F r8))) (f1 (O (F qH)) (d9 (d8 rP (H (F qU))) (I (b9 Ey) (I (b9 Ac) (I (b9 Ab) (I (b9 Xc) (I (b9 M2) (I (b9 H3) (I (b9 Q5) (I (b9 S6) (I (b9 M0) (I (b9 Af) (I (b9 F1) (I (b9 Y5) (I (b9 (e7 (Z (O (G qH)) (b9 Fh)))) (I (b9 Xf) a9)))))))))))))) nS))))))))))))))))))))
lemma Ag:a5 sg dh 4:=Z (N (G rQ)) Fu
lemma Q8:a5 kh dh 4:=Z (O (G rQ)) Ag
lemma Ah:a5 zt di 4:=Z (N (F rQ)) Iw
lemma Ga:a5 lm dh 4:=Z (O (F rQ)) Ah
lemma Ai:a5 mu dh 4:=Z (N (E rQ)) Ga
lemma Q9:a5 pf dh 4:=Z (O (E rQ)) Ai
lemma Xm:a5 mb dh 8:=f8 (N (G tX)) (I K6 (I Q8 (I Ga (I Q9 (I Wd (I Ag (I (Z (N (H rR)) Q9) (I Ai a9)))))))) (E (E r8))
lemma Xn:a5 ra dm 8:=Z (O (H rR)) Xm
lemma Gb:a5 oh dc 8:=Z (N (G rR)) Xn
lemma Xo:a5 iz dn 8:=Z (O (G rR)) Y3
lemma nT:b5 fz mi ms fi gk 0x9249228a3 9 [63,4032,ff,fa] Os dc=AC:=by decide +kernel
lemma Xp:a5 fz dc 9:=k8 (f2 fa rI (d9 (d8 rD (G (F qU))) (I Xo a9) (H (H r9))) (f1 qG (f2 ff sB (P6 [fa] (c5 (N (G tP)) Z9)) (f1 (O (E rR)) (f2 4032 sA (d9 (d8 rD (F (F qU))) (I (Z (O (F rR)) (f8 (O (G tX)) (I (c5 q4P Q1) (I (c5 q4P Fm) (I (c5 q4P K2) (I (c5 q4P h5) (I (c5 wJ (Z (N (F rR)) Q0)) a9))))) (G (H r9)))) a9) (F (H r9))) (f1 (N (E rR)) (f2 63 vA (d9 (d8 rD (E (F qU))) (I dJ a9) (E (H r9))) (f1 (N (G qC)) (d9 (d8 rD (H (E qU))) (I (c8 4031 L8) (I K5 (I F0 (I h5 (I T0 (I Iu a9)))))) nT)))))))))
lemma Gc:a5 ug dh 4:=Z (O (H rN)) Q0
lemma Gd:d4 ld 5:=e7 (Z (N (G rN)) (b9 H7))
lemma Ge:a5 jq dc 7:=f8 (N (F tX)) (I Fe a9) (H (G r9))
lemma Xq:a5 zd dc 7:=Z (O (G rN)) Ge
set_option maxHeartbeats 0 in
lemma nU:b5 ij yn zj fi gh 0x248a49618a4 10 [] Ou ef=AC:=by decide +kernel
lemma Gf:a5 ij ef 10:=f8 (d8 wT (G (E qU))) (I (c8 3551 H7) (I Wi (I (Z (N (H rN)) Y3) (I (c5 wV Gc) (I (c8 3551 Gd) (I (c5 wV (Z (N (F rN)) Xq)) (I (c8 3551 (e7 (Z (O (F rN)) (b9 M2)))) a9))))))) nU
lemma Xr:a5 ft dn 10:=Z (O (E rN)) Gf
lemma Xs:a5 ip dq 6:=Z (N (H qV)) Z3
lemma Xt:a5 9963904 di 4:=Z (N (G rF)) t6
lemma Xu:a5 s9 ec 10:=f8 (N (E tX)) (I (Z (N (E qV)) Ev) (I (Z (O (E qV)) Wv) (I (Z (O (E rF)) (f8 (O (F tX)) (I (c5 vG (Z (O (H rF)) (Z (N (H rF)) K6))) (I (c5 (N (E rF)) Xt) (I (c5 vG (Z (O (G rF)) Iz)) (I (c5 vG (Z (N (F rF)) Iz)) a9)))) (G (F r9)))) (I (c5 (N (G rG)) Q8) (I (c5 vH (Z (O (H rG)) (Z (N (H rG)) Fn))) (I (c5 vH s0) a9)))))) (F (F r9))
lemma Xv:a5 xo ej 10:=Z (N (F rG)) Xu
lemma Aj:a5 nm dc 8:=Z (N (E rG)) Gb
set_option maxHeartbeats 0 in
lemma nV:b5 gp si so fh mm aa8 11 [4032,ff,fb,fa] Pc dc=AC:=by decide +kernel
lemma H5:a5 gp dc 11:=k8 (f2 fa rI (d9 (d8 wW (F (E qU))) (I Xr a9) (G (G r9))) (f1 qG (f2 4032 sA (d9 (d8 wW (E (E qU))) (I (c5 q4P Z4) (I (c5 q4P Wh) (I (c5 q4P Q1) (I (c5 q4P h5) (I (c5 q4P K2) (I Xs (I Ev a9))))))) (F (G r9))) (f1 (O (H qI)) (f2 ff sB (d9 (d8 wW (G (H qW))) (I (Z (O (F qV)) (Z (N (F qV)) (f8 (d8 wT (H (H qW))) (I (c5 (N (G qV)) Bf) (I (c5 sR F0) (I (Z (O (H qV)) Fq) (I Y9 (I Xo a9))))) (E (G r9))))) a9) (H (F r9))) (f1 (N (H qI)) (f2 fb wB (d9 (d8 wW (F (H qW))) (I (Z (O (F rG)) Xv) a9) (E (F r9))) (f1 (O (E rG)) (d9 (d8 wW (E (H qW))) (I Bh (I (c8 4031 H3) (I (c8 4031 S6) (I Aj (I Y6 (I Z4 (I Vt (I Bg (I h5 (I Fa (I Z5 (I Q1 (I Fn (I Fi (I K2 (I t6 a9)))))))))))))))) nV)))))))))
lemma Xw:d4 yi 6:=e7 (Z (O (E qI)) (b9 Fw))
lemma Xx:a5 kh de 4:=Z (N (H rS)) S8
lemma Xy:a5 fu de 9:=k8 (f2 fb (N (F rS)) (d9 (d8 qD (H (G qW))) (I (Z (N (G qI)) Wo) a9) (H (E r9))) (f1 wK (f2 63 wQ (d9 (d8 qD (G (G qW))) (I (Z (O (G qI)) Y8) a9) (G (E r9))) (f1 (O (G rS)) (f2 4032 wO (d9 (d8 qD (F (G qW))) (I (c5 pZ F3) (I (c5 vI Fk) (I (c5 pZ Z8) (I (c8 3965 Ba) a9)))) (F (E r9))) (f1 (N (G rS)) (f2 fa wP (d9 (d8 qD (E (G qW))) (I (c5 wX F3) (I (c5 wX Z8) (I (c5 (N (E qI)) K6) (I (c5 (N (E qI)) Bf) a9)))) (E (E r9))) (f1 (O (H rS)) (d9 (d8 qD (H (F qW))) (I (c8 3967 Xw) (I F3 (I Z8 (I Xx (I M3 (I cX (I Bj a9))))))) (N (H A0)))))))))))
lemma Xz:a5 455 dj 4:=Z (N (H rT)) Aa
set_option maxHeartbeats 0 in
lemma nW:b5 fu ji ko fx gy 0x249248a1 9 [63,4032,fb,fa] Pm dc=AC:=by decide +kernel
lemma Ya:a5 gb dc 12:=f8 (d8 rM (F (E qW))) (I Bp (I Jd (I (c8 4031 S7) (I (c8 4031 H9) (I Fd (I (c8 4031 K7) (I F0 (I Gb (I Xp (I H5 (I (f8 (O (E tX)) (I (k8 (f2 fb wB (d9 (d8 qD (G (F qW))) (I (c5 (N (E rS)) (Z (O (F rS)) Xy)) a9) (O (H A0))) (f1 wK (f2 4032 sA (d9 (d8 qD (F (F qW))) (I Xs (I Z3 (I (Z (O (E rS)) Z3) (I (c5 q4P Ft) a9)))) (N (G A0))) (f1 (O (F q4Q)) (f2 fa rI (d9 (d8 qD (E (F qW))) (I Y9 a9) (N (O (G A0)))) (f1 (O (G rT)) (f2 63 vA (d9 (d8 qD (H (E qW))) (I (c5 pW K4) (I (c8 4030 Im) (I (c5 pW S8) (I (c5 pW K3) (I (c5 vB Xz) (I (c5 vB (Z (O (H rT)) F3)) a9)))))) (O (O (G A0)))) (f1 (N (G rT)) (d9 (d8 qD (G (E qW))) (I Ft (I K4 (I K3 (I dF (I Fm a9))))) nW)))))))))) a9) (N (F A0))) a9))))))))))) (N (O (F A0)))
lemma Gg:a5 tj dj 5:=Z (O (F rT)) Ip
lemma Yb:a5 ye dd 5:=Z (N (E rT)) Gg
lemma Ak:a5 rr dd 5:=Z (O (E rT)) Yb
lemma Gh:a5 tv dd 5:=Z (N (H sD)) Ak
lemma K8:a5 nh dd 5:=Z (O (H sD)) Gh
lemma Yc:a5 za dd 5:=Z (N (G sD)) K8
lemma Yd:a5 wu dj 5:=Z (N (F sD)) Gg
lemma Ye:a5 yk dd 5:=Z (O (F sD)) Yd
lemma Yf:a5 vd dw 3:=f8 (N (H tY)) a9 (O (O (F A0)))
lemma Yg:a5 jr dw 8:=f8 (O (H tY)) (I (c5 wY Is) (I Yf (I (c5 wY dE) (I (c5 wY It) a9)))) (N (E A0))
lemma Yh:a5 pg dw 8:=Z (O (E sD)) Yg
lemma Yi:a5 ac6 ds 8:=Z (N (H tZ)) Yh
lemma Gi:a5 my ds 8:=Z (O (H tZ)) Yi
lemma Yj:a5 lw ds 8:=Z (N (G tZ)) Gi
lemma Yk:a5 ng ds 8:=Z (O (G tZ)) Yj
lemma Al:a5 kw dt 8:=Z (N (F tZ)) Yk
lemma Gj:a5 np dt 8:=Z (O (F tZ)) Al
lemma Yl:a5 yg dp 4:=Z (N (E tZ)) Q8
lemma Gk:a5 vs dd 5:=Z (N (H rU)) K8
lemma Gl:a5 we dd 5:=Z (O (H rU)) Gk
lemma Gm:a5 vz dd 5:=Z (N (G rU)) Gl
lemma nX:b5 ty 17267019776 zb fi gy 0x21861924 10 [] Ps dt=AC:=by decide +kernel
lemma Ym:a5 ty dt 10:=f8 (O (G tY)) (I (c5 wZ (Z (O (G sD)) Yc)) (I (c5 wZ Ye) (I Gj (I Al (I (f8 (N (G tY)) (I (c5 (O (G rU)) (Z (O (E tZ)) Yl)) (I (c5 wZ Gm) (I (c5 (O (G rU)) Yl) a9))) (N (O (E A0)))) a9))))) nX
lemma K9:d4 nn 7:=e7 (Z (N (E uA)) (b9 F1))
lemma Gn:a5 wc dg 8:=Z (O (E uA)) Aj
lemma Yn:a5 ln dg 9:=f8 (N (F tY)) (I P8 (I (Z (N (H sJ)) Q3) (I Q3 (I F2 (I Z0 (I H4 a9)))))) (O (O (E A0)))
lemma Am:a5 rp dg 4:=Z (O (H sJ)) Fj
lemma Yo:a5 ot dg 4:=Z (N (G sJ)) Am
lemma R0:a5 jf di 7:=Z (O (G sJ)) Vw
lemma Go:a5 tr dh 7:=Z (N (F sJ)) R0
lemma Gp:a5 lg dh 7:=Z (O (F sJ)) Go
lemma An:a5 iu dc 9:=k8 (f2 fa rI (d9 (d8 (H q4X) (E (E qW))) (I (c5 sR F0) (I (c5 sR T0) (I (c5 sR Ge) (I (c5 (N (G qV)) Gp) a9)))) (H (H t1))) (f1 qG (d9 (d8 (H q4X) (H (H qX))) (I Gb a9) (G (H t1)))))
lemma Gq:a5 tq dg 9:=Z (O (E sJ)) (Z (N (E sJ)) An)
lemma Yp:a5 ac8 dg 4:=Z (N (G tB)) Wq
lemma Yq:a5 gj dg 9:=f8 (d8 wC (G (H qX))) (I Z0 (I (c8 3839 M2) (I (c8 3839 M1) (I Gn (I (Z (O (G tB)) Yp) (I Z7 a9)))))) (E (H t1))
lemma Gr:a5 vr dg 4:=Z (N (F tB)) Be
set_option maxHeartbeats 0 in
lemma nY:b5 ir yl xr fh ad9 ad8 11 [ff] Pz dg=AC:=by decide +kernel
lemma L1:a5 ir dg 11:=k8 (f2 ff (N wN) (d9 (O (F tY)) (I (c8 3831 K9) (I (c5 qM Gn) (I (c5 qM Q3) (I (c5 qM Yn) (I (c5 qM Yo) (I (c5 qM Gq) (I Bn a9))))))) (F (H t1))) (f1 sO (d9 (O (E tY)) (I (c8 3839 K9) (I (Z (O (H tB)) t6) (I Gn (I F2 (I H4 (I Q3 (I Yq (I Yn (I Am (I Yo (I Gr (I Gq (I (f8 (N (E tY)) (I Am (I (c8 3839 F1) (I F2 (I H4 (I Gr (I Fg (I Wp (I (Z (O (F tB)) Xq) a9)))))))) (H (G t1))) a9))))))))))))) nY)))
lemma H6:a5 fs de 11:=Z (N (E tB)) L1
lemma Yr:a5 yf dd 5:=Z (N (G rV)) Gm
lemma R1:a5 oo dd 5:=Z (O (G rV)) Yr
lemma Ao:a5 sn dd 5:=Z (N (F rV)) R1
lemma Ap:a5 rz dr 3:=Z (O (E rV)) (Z (N (E rV)) Yf)
lemma Gs:a5 vu dr 3:=Z (N (H pT)) Ap
lemma R2:a5 jl dd 7:=k8 (f2 fc xA (d9 (N (H uB)) (I (c5 qP K8) (I Ap (I Gs a9))) (G (G t1))) (f1 rW (d9 (O (H uB)) (I K8 a9) (F (G t1)))))
lemma Ys:a5 zh dd 7:=Z (N (F pT)) R2
lemma Gt:a5 tp dd 7:=Z (O (F pT)) Ys
lemma Gu:a5 vw dd 7:=Z (N (E pT)) Gt
lemma Aq:a5 sd dd 7:=Z (O (E pT)) Gu
lemma Yt:a5 tx du 9:=f8 (N (G uB)) (I (c5 (N (H rH)) (Z (O (H rV)) Yp)) (I (c5 vJ Ao) (I (c5 (N (H rH)) (Z (O (F rV)) Wt)) (I (c5 vJ Aq) a9)))) (E (G t1))
lemma Gv:a5 nl dt 9:=Z (N (G rH)) Yt
lemma Gw:a5 mj ds 9:=Z (O (G rH)) Gv
lemma Gx:a5 vv dr 3:=Z (N (F rH)) Gs
lemma Yu:a5 xy dr 3:=Z (O (F rH)) Gx
lemma Gy:a5 vt dd 5:=Z (N (E rH)) Gl
set_option maxHeartbeats 0 in
lemma nZ:b5 jw aa1 xu fi iq 0x228638e5965963 9 [] Qe dr=AC:=by decide +kernel
lemma Ar:a5 ro dr 9:=Z (O (E rH)) (f8 (N (F uB)) (I (c5 qP K8) (I Yu (I Ap (I Gs (I Gx (I (c5 qP Gh) (I (c5 qP Gy) (I (c5 qP R2) (I (f8 (O (G uB)) (I Ap (I Gx (I Yu a9))) (H (F t1))) a9))))))))) nZ)
lemma Yv:a5 pe du 8:=Z (N (H sK)) Gj
lemma Gz:a5 tg du 8:=Z (O (H sK)) Yv
lemma Yw:a5 kd en 8:=Z (N (G sK)) Gz
lemma Yx:a5 jw ds 9:=Z (O (G sK)) Gw
lemma Yy:a5 ro du 9:=Z (N (F sK)) Yx
lemma Yz:a5 os dd 7:=Z (O (F sK)) P9
lemma Ha:a5 tb dd 7:=Z (N (E sK)) Yz
lemma Hb:a5 ue dd 7:=Z (O (E sK)) Ha
lemma Hc:a5 vy dd 7:=Z (N (H sL)) Hb
lemma As:a5 uv dd 7:=Z (O (H sL)) Hc
lemma Hd:a5 my dd 7:=Z (N (G sL)) As
lemma He:a5 lw dd 7:=Z (O (G sL)) Hd
lemma Za:a5 ng dd 7:=Z (N (F sL)) He
lemma Hf:a5 jr dd 7:=Z (O (F sL)) Hb
lemma At:a5 sp dd 7:=Z (N (E sL)) Hf
lemma Zb:a5 ox dd 7:=Z (O (E sL)) At
lemma Zc:a5 rb dd 7:=Z (N (H qN)) Ff
lemma Zd:a5 kw dd 7:=Z (O (H qN)) Zc
set_option maxHeartbeats 0 in
lemma oA:b5 gm pp ov gv gh 0x259638e38e3 11 [fo,fe,fl,fd,fc] Qk dd=AC:=by decide +kernel
lemma Au:a5 gm dd 11:=k8 (f2 fc xA (d9 (d8 wD (F (H qX))) (I Ar a9) (G (F t1))) (f1 rW (f2 fd xB (d9 (d8 wD (E (H qX))) (I Al a9) (F (F t1))) (f1 xC (f2 fl (O (E qN)) (d9 (d8 wD (H (G qX))) (I Yw a9) (E (F t1))) (f1 (N (H qO)) (f2 fe xD (d9 (d8 wD (G (G qX))) (I Yy a9) (H (E t1))) (f1 (N (E qN)) (f2 fo xE (d9 (d8 wD (F (G qX))) (I Yk a9) (G (E t1))) (f1 (N (F qN)) (d9 (d8 wD (E (G qX))) (I R2 (I Za (I Zb (I Zd (I Aq (I R1 (I (Z (N (G qN)) Ao) a9))))))) oA)))))))))))
lemma Hg:a5 tk dd 11:=Z (O (G qO)) Au
abbrev Ls:=m4 c6 gg Ql ds
abbrev nE:=D1 c6 gg fy ez gk
abbrev oY:List i1:=[⟨0,CB zm (g6 Ls),Ls⟩]
lemma oB:oY.all (nE 14)=AC:=by decide +kernel
lemma L2:a5 nj dp 11:=Z (N (H rX)) H5
lemma Ze:a5 gf dp 12:=f8 (d8 uC (F (F qX))) (I L2 a9) (E (E t1))
lemma Hh:a5 gc dk 9:=Z (N (G rX)) Fd
lemma Zf:a5 gj dh 9:=Z (O (G rX)) Hh
lemma Zg:a5 lf dh 7:=Z (N (F rX)) Gp
lemma Zh:a5 th es 5:=f8 (O (F uB)) a9 (G (H t4))
lemma Zi:a5 pc ek 5:=Z (O (F rX)) Zh
lemma Zj:a5 lq es 7:=f8 (O (E uB)) (I Zh a9) (E (H t4))
set_option maxHeartbeats 0 in
lemma oC:b5 gb nr nv fq km 0x9249269218a79e79e7 12 [] Qs ee=AC:=by decide +kernel
lemma Zk:a5 ij dh 9:=Z (N (F rL)) Wx
lemma R3:d4 ph 7:=e7 (Z (O (F rL)) (b9 K9))
lemma Hi:d4 iz 7:=e7 (Z (N (E rL)) (b9 R3))
lemma Zl:d4 jq 6:=e7 (Z (O (E rL)) (b9 Q6))
lemma Zm:d4 yh 8:=e7 (Z (N (H sM)) (b9 S7))
set_option maxHeartbeats 0 in
lemma oD:b5 gb nr nv fq vk vj 12 [fk,fo,fe,fl,fd] Qx dh=AC:=by decide +kernel
lemma Hj:a5 gb dh 12:=k8 (f2 fe (O (G uD)) (d9 (d8 rM (H (E qX))) (I (c5 pV Ga) (I (c5 pV Q8) (I (c5 pV Ag) (I (c5 pV Ai) (I (c5 pV Q9) (I (c5 pV Zf) (I (c8 3807 K7) (I (c5 pV Zg) (I (Z (O (E rX)) (Z (N (E rX)) Zi)) (I (Z (N (H rL)) Y9) (I (c5 vK (f8 (N (E uB)) (I Z7 a9) (F (H t4)))) (I (Z (O (H rL)) Zj) a9)))))))))))) oC) (f1 (N (F uD)) (f2 fd (O (H uD)) (d9 (d8 rM (G (E qX))) (I (c5 vH L2) a9) (H (G t4))) (f1 (N (G uD)) (f2 fo (O (E sM)) (d9 (d8 rM (F (E qX))) (I (Z (O (G rL)) Xu) a9) (G (G t4))) (f1 (N (H uD)) (f2 fk (O (F sM)) (d9 (d8 rM (E (E qX))) (I Xr a9) (F (G t4))) (f1 (N (E sM)) (f2 fl (O (G sM)) (d9 (d8 rM (H (H qZ))) (I Gf a9) (E (G t4))) (f1 (N (F sM)) (d9 (d8 rM (G (H qZ))) (I (c8 4063 M4) (I Zk (I Zg (I Gp (I (c8 4063 Hi) (I K6 (I Zf (I Xm (I (c8 4063 Ey) (I (c8 4063 Zl) (I Fs (I (c8 4063 Af) (I (c8 4063 Zm) (I Q8 (I Bf (I Q9 (I (Z (O (H sM)) Q9) (I (c8 4063 Gd) (I Ag (I Ai (I (Z (N (G sM)) Xy) a9))))))))))))))))))))) oD)))))))))))
lemma Hk:a5 gb dk 12:=Z (O (F uD)) Hj
lemma Hl:a5 na di 9:=Z (N (E uD)) An
lemma Zn:a5 ab2 di 9:=Z (O (E uD)) An
lemma Zo:a5 ri df 7:=Z (N (H uE)) Go
lemma R4:a5 oh df 7:=Z (O (H uE)) Zo
lemma Zp:a5 iu df 8:=f8 (d8 (H q4X) (G (G qZ))) (I (c8 3583 H7) (I (c8 3583 Q6) (I R4 (I (c8 3583 Zl) a9)))) (E (F t4))
lemma Av:a5 oc df 8:=Z (N (G uE)) Zp
lemma Zq:a5 nm df 7:=Z (O (G uE)) R4
lemma Aw:a5 s2 df 10:=f8 (N (H uF)) (I (c8 3583 Ae) (I Fx (I Av (I Fr (I (c8 3583 Q5) (I R4 (I Zq a9))))))) (H (E t4))
lemma Zr:a5 mb dg 8:=Z (O (H uG)) S9
lemma Zs:a5 ra dg 8:=Z (N (G uG)) Zr
lemma Zt:a5 lf de 8:=Z (O (G uG)) Iy
lemma Hm:a5 ri dl 8:=Z (O (F uG)) Zt
lemma Zu:a5 ie ei 7:=Z (N (E uG)) Bn
lemma Zv:a5 lh dm 6:=Z (O (E uG)) P8
lemma Zw:a5 kx dh 6:=Z (N (G sE)) Zv
lemma R5:d4 im 5:=e7 (Z (N (F sE)) (b9 H8))
lemma Zx:a5 ix dl 9:=Z (N (E sE)) (k8 (f2 ff (N wN) (d9 (d8 wE (G (E qZ))) (I Zu a9) (F (G t5))) (f1 sO (f2 4032 (O (H qT)) (d9 (d8 wE (F (E qZ))) (I (c5 xF F2) (I (c5 xF H4) (I (c5 (O (H sE)) Zv) a9))) (E (G t5))) (f1 (N (E qC)) (f2 fa (N (F qT)) (d9 (d8 wE (E (E qZ))) (I (c5 vK F2) (I (c5 vK H4) (I (c5 pV Zw) a9))) (H (F t5))) (f1 (N (F qC)) (f2 fb (O wN) (d9 (d8 wE (H (H rA))) (I (Z (O (G sE)) Zu) a9) (G (F t5))) (f1 (O (E rG)) (d9 (d8 wE (G (H rA))) (I H4 (I F2 (I Am (I Fj (I Ja (I Gr (I (f8 (O (G uF)) (I (c8 3839 (e7 (Z (O (F sE)) (b9 R5)))) a9) (F (F t5))) a9))))))) (E (F t5))))))))))))
lemma Hn:a5 ix dj 9:=Z (O (E sE)) Zx
lemma Ho:d4 py 8:=e7 (Z (O (H uH)) (b9 Xb))
lemma Zy:d4 sx 8:=e7 (Z (O (G uH)) (b9 S7))
lemma Hp:d4 nz 7:=e7 (Z (N (F uH)) (b9 Ab))
lemma Hq:d4 jg 7:=e7 (Z (O (F uH)) (b9 Hp))
set_option maxHeartbeats 0 in
lemma oE:b5 fw kq jv fq ju ad1 11 [63,4032,ff,fb,fa,fk,fo,fe,fl,fc] Ru a6=AC:=by decide +kernel
lemma Hr:d4 fw 11:=e7 (k8 (f2 fc (N (H sS)) (d9 (d8 rY (H (G qZ))) (I Hl (I Zn a9)) (F (F t4))) (f1 rW (f2 fl vD (d9 (d8 rY (F (G qZ))) (I (Z (N (F uE)) Aw) (I (Z (O (F uE)) Av) (I (f8 (O (H uF)) (I Z6 a9) (G (E t4))) (I (f8 (N (G uF)) (I (c8 3583 Gd) (I (c8 3583 H7) (I (c8 3583 (e7 (Z (N (E uE)) (b9 H9)))) (I Z6 a9)))) (F (E t4))) (I (Z (N (H uG)) (Z (O (E uE)) Av)) (I Zp a9)))))) (E (E t4))) (f1 (O (E sF)) (f2 fe wU (d9 (d8 rY (E (G qZ))) (I Zs (I Gq a9)) (H (H t5))) (f1 (N (E sF)) (f2 fo xG (d9 (d8 rY (H (F qZ))) (I Zt (I Iy a9)) (G (H t5))) (f1 (O (F sF)) (f2 fk vC (d9 (d8 rY (G (F qZ))) (I Aj (I An a9)) (F (H t5))) (f1 (O (G sF)) (f2 fa vE (d9 (d8 rY (F (F qZ))) (I (Z (N (F uG)) Aw) a9) (E (H t5))) (f1 (N (G sF)) (f2 4032 (O (H qL)) (d9 (d8 rY (E (F qZ))) (I Xn a9) (H (G t5))) (f1 (O (H sF)) (f2 ff sQ (d9 (d8 rY (H (E qZ))) (I Hm a9) (G (G t5))) (f1 (N (H sF)) (f2 63 sP (d9 (d8 rY (F (H rA))) (I Hn a9) (H (E t5))) (f1 (O (E uH)) (f2 fb vF (d9 (d8 rY (E (H rA))) (I (Z (N (H uH)) Aj) a9) (G (E t5))) (f1 (N (E uH)) (d9 (d8 rY (H (G rA))) (I (b9 M5) (I (b9 M1) (I (b9 Ho) (I (b9 (e7 (Z (N (G uH)) (b9 Ho)))) (I (b9 Zy) (I (b9 Q7) (I (b9 Hp) (I (b9 Hq) (I (b9 Fv) (I (b9 Bd) (I (b9 Q5) (I (b9 H7) (I (b9 L7) (I (b9 Xj) a9)))))))))))))) oE))))))))))))))))))))))
lemma Zz:d4 wg 11:=e7 (Z (O (H sS)) (b9 Hr))
lemma aA:d4 ab4 4:=e7 (Z (O (G uI)) (b9 Z2))
lemma Hs:d4 tu 4:=e7 (Z (N (F uI)) (b9 aA))
lemma Ax:a5 ke dk 6:=f8 (O (F uF)) (I (c8 4079 Xe) (I (c8 4079 Ad) (I (c8 4079 (e7 (Z (O (F uI)) (b9 Hs)))) a9))) (G (H q6))
lemma aB:a5 wn df 6:=Z (O (E uI)) Ax
lemma aC:a5 ol df 6:=Z (N (H uJ)) aB
lemma aD:d4 ac4 3:=e7 (Z (O (H uJ)) (b9 Xi))
set_option maxHeartbeats 0 in
lemma oF:b5 jc yr xh fh gh 0x238a49628a2 9 [63,4032] Sb df=AC:=by decide +kernel
lemma aE:a5 jc df 9:=k8 (f2 4032 (N (E uJ)) (d9 (d8 xH (G (G rA))) (I (Z (N (H uI)) (f8 (N (F uF)) (I (Z (O (E sS)) (Z (N (E sS)) Zi)) a9) (F (E t5)))) a9) (E (E t5))) (f1 (O (E uJ)) (f2 63 (N (F uJ)) (d9 (d8 xH (F (G rA))) (I (Z (N (G uI)) (Z (O (H uI)) Zj)) a9) (H (H q6))) (f1 (O (F uJ)) (d9 (d8 xH (E (G rA))) (I (c8 3583 Xg) (I (Z (N (E uI)) Ax) (I aC (I (c8 3583 aD) (I (c8 3583 Z2) (I (f8 (N (E uF)) (I (c8 3583 Fy) (I (c8 3583 Ad) (I (c8 3583 Z2) (I (c8 3583 aD) a9)))) (F (H q6))) (I (Z (O (G uJ)) (f8 (O (E uF)) (I (c8 3583 (e7 (Z (N (G uJ)) (b9 Hs)))) a9) (E (H q6)))) a9))))))) oF)))))
set_option maxHeartbeats 0 in
lemma oG:b5 fp io fy fj vb va 13 [fb,fa] Sc df=AC:=by decide +kernel
lemma R6:a5 fp df 13:=k8 (f2 fb (O (G rJ)) (d9 (d8 qJ (F (H qZ))) (I (c5 wM Hk) a9) (H (F t4))) (f1 wK (f2 fa (O (H rJ)) (d9 (d8 qJ (E (H qZ))) (I Gf a9) (G (F t4))) (f1 (O (H rZ)) (d9 (d8 qJ (H (F rA))) (I (c8 3583 Zz) (I (c8 3583 Hr) (I Fx (I (Z (N (G sS)) Z7) (I Z6 (I Vj (I (c8 3583 Af) (I Wl (I Q2 (I (c8 3583 Ac) (I (c8 3583 (e7 (Z (O (G sS)) (b9 Q4)))) (I (Z (N (F sS)) R4) (I R4 (I Zo (I (Z (O (F sS)) Aw) (I Aw (I aE (I (Z (N (H rZ)) aE) (I aB (I aC (I (c8 3583 Ae) (I (c8 3583 Q6) a9)))))))))))))))))))))) oG)))))
lemma Ht:d4 jd 5:=e7 (Z (O (H uK)) (b9 R5))
lemma aG:a5 ni de 4:=Z (N (G uK)) M3
lemma aH:d4 sy 5:=e7 (Z (N (E uK)) (b9 S5))
lemma oH:b5 gx sk ry fi gh 0x249248a38e2 9 [63,4032,fb,fa] Sl de=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oI:b5 fp io fy fj mm aa9 13 [fk,fo,fe,fl,fd,fc] Sm dj=AC:=by decide +kernel
lemma q1G:a7 fp dj 13 [fl,fd,fc]:=f2 fe (N (G uL)) (d9 (d8 qJ (G (F rA))) (I (c5 (N (F rZ)) S9) (I (c5 (O (F rZ)) Zs) (I (c5 (O (F rZ)) (Z (O (G rZ)) (f8 (N (H uM)) (I Ws a9) (H (G q6))))) (I (c8 3838 K7) a9)))) (G (G q6))) (f1 (N (E qN)) (f2 fo (O (H uL)) (d9 (d8 qJ (F (F rA))) (I (c5 (N (H rV)) H6) a9) (F (G q6))) (f1 (N (F qN)) (f2 fk (O (E sG)) (d9 (d8 qJ (E (F rA))) (I (c5 pW Ya) a9) (E (G q6))) (f1 (N (H uL)) (d9 (d8 qJ (G (H rB))) (I (Z (N (E rZ)) Bm) (I Aa (I (c8 4094 Fz) (I (c8 4094 Ho) (I (c8 4094 S7) (I P9 (I S9 (I Bk (I (c8 4094 K7) (I Fu (I Ww (I Hn (I Xz (I Wy (I (Z (O (E rZ)) Bp) (I (Z (N (E sG)) (k8 (f2 fa wP (d9 (d8 sT (H (E rA))) (I (Z (N (H uK)) dK) a9) (H (F q6))) (f1 qG (f2 4032 wO (d9 (d8 sT (G (E rA))) (I (c8 3965 Ht) (I (c5 pZ aG) (I (c5 vI Fk) (I (c5 pZ Bi) (I (c5 vI (Z (N (F uK)) (Z (O (G uK)) K6))) a9))))) (G (F q6))) (f1 (O (H qI)) (f2 fb (N (F rS)) (d9 (d8 sT (F (E rA))) (I (c5 (N (G sG)) Y2) (I (c5 (O (G sG)) (Z (O (F uK)) P8)) (I (c8 3951 S5) (I (c8 3951 aH) (I (c5 (O (G sG)) (Z (O (H sG)) (Z (N (H sG)) (Z (O (E uK)) Be)))) a9))))) (F (F q6))) (f1 (O (F sG)) (f2 63 wQ (d9 (d8 sT (E (E rA))) (I (Z (N (F sG)) Vv) a9) (E (F q6))) (f1 (N (G rT)) (d9 (d8 sT (H (H rB))) (I Bi (I (c8 3967 S5) (I (c8 3967 Ht) (I Y2 (I aG (I Xx (I dG a9))))))) oH))))))))))) a9)))))))))))))))) oI))))))
lemma R7:a5 fp dj 13:=k8 (f2 fc (O (F uL)) (d9 (d8 qJ (G (F qX))) (I Xv a9) (F (E t1))) (f1 rW (f2 fd (N (F uL)) (d9 (d8 qJ (E (F qX))) (I (c5 (O (H rX)) Ze) a9) (H (H t4))) (f1 xC (f2 fl (O (G uL)) (P6 [fd,fc] (c5 (N (G rZ)) R6)) (f1 (N (H qO)) q1G))))))
lemma Ay:a5 fp dm 13:=Z (N (E uL)) R7
abbrev Lt:=m4 c6 gg Sn en
abbrev nF:=D1 c6 gg fy ez gz
abbrev oZ:List i1:=[⟨0,CB 0x924965 (g6 Lt),Lt⟩]
lemma oJ:oZ.all (nF 14)=AC:=by decide +kernel
lemma aI:a5 lx dd 7:=f8 (O (H uM)) (I Yr (I Gm (I Yb a9))) (H (E q6))
lemma Hu:a5 uc dd 7:=Z (O (E sU)) Aq
lemma aJ:a5 kd dd 7:=Z (N (H sV)) Ha
lemma oK:b5 rn 17198977073 xi fh 0x820820820820820 0x8628a48a28a2924 10 [] Sq dd=AC:=by decide +kernel
lemma Hv:a5 rn dd 10:=f8 (O (G uM)) (I R1 (I Ak (I Hb (I aI (I Hu (I As (I Gk (I Hc (I aJ (I (f8 (N (G uM)) (I Gk (I Ak (I R1 (I aI a9)))) (G (E q6))) a9)))))))))) oK
lemma aK:a5 wk dd 10:=Z (O (H sV)) Hv
set_option maxHeartbeats 0 in
lemma oL:b5 gu pn lu gn iq 0x249249249228a2 10 [fk,fo,fe,fd,fc] Sy dd=AC:=by decide +kernel
lemma aL:a5 gu dd 10:=k8 (f2 fc xA (d9 (d8 wF (E (H rB))) (I Ar a9) (F (E q6))) (f1 rW (f2 fd xB (d9 (d8 wF (H (G rB))) (I (f8 (N (F uM)) (I Gj a9) (E (E q6))) a9) (H (H q7))) (f1 xC (f2 fe xD (d9 (d8 wF (G (G rB))) (I Yy a9) (G (H q7))) (f1 (N (H uN)) (f2 fo xE (d9 (d8 wF (F (G rB))) (I Yx a9) (F (H q7))) (f1 (O (E sV)) (f2 fk (O (F sV)) (d9 (d8 wF (E (G rB))) (I Yh a9) (E (H q7))) (f1 (N (E sV)) (d9 (d8 wF (H (F rB))) (I R2 (I (Z (N (G sV)) Z1) (I (Z (O (G sV)) At) (I Ak (I K8 (I (Z (N (F sV)) R1) (I Gy (I Ye (I Gl a9))))))))) oL)))))))))))
lemma aM:a5 ab3 dd 7:=Z (O (G uN)) Gu
lemma Hw:a5 rx dj 3:=f8 (O (F uM)) a9 (H (G q7))
lemma aO:a5 ts dj 5:=f8 (N (E uM)) (I Hw a9) (G (G q7))
lemma aP:a5 tf dj 8:=f8 (O (E uM)) (I (Z (N (F uN)) Hw) (I Yd (I Gg (I Z1 (I aO a9))))) (F (G q7))
lemma aQ:a5 wx dd 8:=Z (O (F uN)) aP
lemma aR:a5 wy dd 8:=Z (N (E uN)) aQ
lemma aS:a5 mj dd 8:=Z (O (H uO)) (f8 (N (H uQ)) (I Gy (I Gh (I (Z (O (E uN)) Hw) (I (Z (N (H uO)) aO) (I R2 a9))))) (E (G q7)))
lemma aT:a5 xb dd 8:=Z (N (G uO)) aS
lemma Hx:a5 58254 dd 5:=Z (N (F uO)) Ao
abbrev Lu:=m4 c6 gg Te dr
abbrev nG:=D1 c6 gg fy ez gk
abbrev pA:List i1:=[⟨0,CB 0x8e58e58e3 (g6 Lu),Lu⟩]
lemma oM:pA.all (nG 14)=AC:=by decide +kernel
lemma aU:a5 oq dh 9:=Z (N (E uO)) Hl
lemma Hy:a5 lh di 6:=Z (O (E uO)) Y1
set_option maxHeartbeats 0 in
lemma oN:b5 gw ps ow fx gy 0x238e28e2 9 [] Tg dy=AC:=by decide +kernel
lemma aV:a5 kt dk 10:=k8 (f2 fc (N (G sH)) (d9 (N (G uQ)) (I (Z (O (H sH)) (f8 (d8 wE (E (F rB))) (I (c5 xI Zw) (I (c8 2015 Ij) (I (c5 q4W Hy) (I (c8 2015 R5) (I (c8 2015 H8) a9))))) oN)) a9) (F (F q7))) (f1 rW (d9 (O (G uQ)) (I Wm a9) (E (F q7)))))
lemma aW:a5 gc dh 9:=Z (O (G sH)) Yq
lemma Hz:a5 jk dl 6:=Z (N (F sH)) Wk
lemma aX:a5 mw dl 6:=Z (O (F sH)) Hz
lemma aY:a5 li dl 6:=Z (N (E sH)) aX
lemma aZ:d4 lq 6:=e7 (Z (O (E sH)) (b9 Xh))
lemma Ia:d4 td 6:=e7 (Z (N (H vL)) (b9 aZ))
lemma bA:d4 xn 6:=e7 (Z (O (H vL)) (b9 Ia))
set_option maxHeartbeats 0 in
lemma oO:b5 ll 17183018036 47257223944 gl gz 0x8638e3 9 [] Tt dy=AC:=by decide +kernel
lemma bB:a5 ll dy 9:=f8 (O (F uQ)) (I (c8 2015 H8) (I (c8 2015 Ij) (I (c8 2015 Vl) (I (c5 q4W (Z (O (F vL)) Ge)) a9)))) oO
lemma Ib:d4 tw 5:=e7 (Z (O (E vL)) (b9 L7))
lemma R8:d4 oy 5:=e7 (Z (H wG) (b9 M4))
lemma Ic:d4 jh 5:=e7 (Z (O (G wG)) (b9 Ib))
lemma bC:d4 ac5 6:=e7 (Z (F wG) (b9 S4))
set_option maxHeartbeats 0 in
lemma oP:b5 fs jp jm fh km 0x8628e48e19649248e1 10 [63,ff,fb,fa] Tx di=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oQ:b5 fs jp jm fh iq 0x248a49249218a4 10 [63,ff,fb,fa,fk,fo,fe,fd,fc] Ud a6=AC:=by decide +kernel
lemma R9:d4 fs 10:=e7 (k8 (f2 fa vE (d9 (d8 qB (N (G vM))) (I aU (I aW a9)) (G (H q8))) (f1 qG (f2 ff sQ (f2 fc (O (G vL)) (d9 (d8 qB (O (G vM))) (I (c5 qR Ah) (I (c5 rC aY) (I (c5 rC (f8 (N (F uQ)) (I (c8 4087 K9) (I (c8 4087 bA) (I (c8 4087 Ia) a9))) (F (H q8)))) (I (c5 qR R0) a9)))) (E (H q8))) (f1 (N (F vL)) (d9 (d8 qB (N (F vM))) (I Fb a9) (H (G q8))))) (f1 (O (E rR)) (f2 63 sP (d9 (d8 qB (O (F vM))) (I S9 (I Bk a9)) (G (G q8))) (f1 (N (F vN)) (f2 fc (N (H sS)) (f2 fb (N (G uR)) (d9 (d8 qB (N (E vM))) (I (Z (N (E vL)) bB) a9) (F (G q8))) (f1 (O (H qK)) (d9 (d8 qB (O (E vM))) (I (c8 2047 (e7 (k8 (f2 ff sQ (d9 (N (E uQ)) (I (c8 4087 R3) (I aY a9)) (E (G q8))) (f1 sO (d9 (O (E uQ)) (I (b9 R3) (I (b9 L7) (I (b9 Ib) (I (b9 (e7 (Z (N (G wG)) (b9 R8)))) (I (b9 aZ) a9))))) (H (F q8)))))))) (I (c8 2047 Ia) (I (c8 2047 R8) (I (c8 2047 Ic) (I (c8 2047 L7) (I Ah (I (c8 2047 Q7) (I (c8 2047 bA) (I (c8 2047 H3) (I (c8 2047 (e7 (Z (O (E wG)) (b9 (e7 (Z (N (E wG)) (b9 bC))))))) (I R0 (I (Z (H uR) Av) a9)))))))))))) oP))) (f1 (O (G vN)) (f2 fb vF (d9 (d8 qB (N (H uS))) (I Hh a9) (G (F q8))) (f1 (N (G vN)) (f2 fd (N (H rQ)) (d9 (d8 qB (O (H uS))) (I Vu a9) (F (F q8))) (f1 (H vN) (f2 fe wU (d9 (d8 qB (N (G uS))) (I Zr a9) (E (F q8))) (f1 (O (E uR)) (f2 fk vC (d9 (d8 qB (O (G uS))) (I Fd a9) (H (E q8))) (f1 (N (E uR)) (f2 fo xG (d9 (d8 qB (N (F uS))) (I (Z (O (G uR)) aW) a9) (G (E q8))) (f1 (O (F uR)) (d9 (d8 qB (O (F uS))) (I (b9 (e7 (Z (N (F uR)) (b9 cS)))) (I (b9 R3) (I (b9 Q7) (I (b9 Ic) (I (b9 R8) (I (b9 Il) (I (b9 H3) (I (b9 K9) (I (b9 H9) a9))))))))) oQ))))))))))))))))))))
lemma Id:d4 s8 11:=e7 (Z (N (G vO)) (b9 (e7 (k8 (f2 fa vE (d9 (d8 uC (F (F rB))) (I aU (I Zk a9)) (G (F q7))) (f1 qG (f2 fb vF (d9 (d8 uC (H (E rB))) (I Hh (I aV a9)) (H (E q7))) (f1 uW (f2 63 sP (d9 (d8 uC (G (E rB))) (I Hn (I Bk a9)) (G (E q7))) (f1 (H vO) (f2 ff sQ (d9 (d8 uC (F (E rB))) (I Fb (I Zx a9)) (F (E q7))) (f1 (O (E vN)) (f2 fo xG (d9 (d8 uC (E (E rB))) (I H6 a9) (E (E q7))) (f1 (N (E vN)) (f2 fl vD (d9 (d8 uC (H vM)) (I Q2 a9) (H (H q8))) (f1 (O (F vN)) (d9 (d8 uC (N (E uS))) (I (b9 R9) a9) (F (E q8)))))))))))))))))))
lemma bE:a5 ni di 4:=Z (O (G vO)) Fc
set_option maxHeartbeats 0 in
lemma oR:b5 te 19328928948 38667288834 fx gk 0x9218648e3 9 [] Uf dy=AC:=by decide +kernel
lemma bF:a5 te dy 9:=f8 (N (H uT)) (I (c8 2015 R8) (I (c8 2015 H8) (I (c5 q4W Ix) (I (c5 xI Go) (I (c5 q4W R0) (I (c5 q4W bE) a9)))))) oR
lemma bG:a5 mx df 8:=f8 (O (H uT)) (I (c8 3583 Y5) (I Wj (I (Z (N (F vO)) Ax) a9))) (E (E q8))
lemma Az:a5 rs di 8:=Z (N (E vO)) bG
lemma bH:a5 xm dl 4:=Z (N (E sW)) Q0
lemma bI:a5 wj di 9:=Z (O (F vQ)) Xp
lemma bJ:a5 9439524 di 4:=Z (H vR) Vx
lemma bK:a5 rb a6 6:=Z (O (F vR)) (b9 S4)
lemma bM:d4 wt 6:=e7 (Z (N (E vR)) (b9 bK))
lemma bN:d4 xe 7:=e7 (Z (O (E vR)) (b9 (o9 (O (E uT)) (I (e7 (Z (N (F vR)) (b9 Xd))) (I R5 (I Fy (I Xc (I aA (I bM a9)))))) (F (F q9)))))
abbrev nC:=m4 fp io Us di
abbrev nH:=D1 fp io fy fj gr
abbrev Er:=y5 fj gr rl 13 [63,4032,ff,fb,fa] fp nC
abbrev Eq:=Er.flatMap (fun s=>m3 fp fj gr 12 (AC,s))
abbrev Eo:=P0 fp io fy fj gr 12
set_option maxHeartbeats 0 in
lemma lX:(Eq.take 10).all (Eo)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lY:(Eq.drop 10).all (Eo)=AC:=by decide +kernel
lemma mZ:Eq.all (Eo)=AC:=p9 lX lY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:Er.all (nH 13)=AC:=Bz fp io fy fj gr 10 Er (by decide +kernel) mZ
lemma S2:a5 fp di 13:=k8 (f2 fa (H wH) (d9 (d8 qJ (O (E uS))) (I (c8 2015 Id) (I bB (I bF (I Y3 (I Vo (I (c5 xI (Z (O (F vO)) bG)) (I (c5 q4W (Z (O (E vO)) Az)) (I (c5 q4W Az) a9)))))))) (H (H q9))) (f1 qG (f2 fb (N (G uR)) (d9 (d8 qJ (H vS)) (I Vm (I (f8 (N (G uT)) (I Ew a9) (G (H q9))) (I (Z (H sW) bF) (I (c5 (O (G sW)) aV) (I (c5 (F sW) Hy) (I (c5 (O (G sW)) (Z (N (G sW)) Az)) (I (c5 (F sW) Az) a9))))))) (F (H q9))) (f1 uW (f2 ff (O (E vT)) (d9 (d8 qJ (N (G vS))) (I (c5 rC Hm) (I (c5 rC (f8 (N (F uT)) (I Fp (I Hz (I aX (I bH (I (Z (O (E sW)) bH) (I (Z (N (G vQ)) (f8 (O (G uT)) (I Gc (I (Z (H vQ) Gc) a9)) (E (H q9)))) a9)))))) (H (G q9)))) (I (c8 2039 R9) (I (c8 2039 Id) (I (c5 rC (Z (O (G vQ)) (f8 (O (F uT)) (I Hz a9) (G (G q9))))) (I (c5 rC (Z (N (F vQ)) (f8 (N (E uT)) (I F0 (I K5 a9)) (F (G q9))))) a9)))))) (E (G q9))) (f1 (O uX) (f2 4032 (N (E vT)) (d9 (d8 qJ (O (G vS))) (I (c5 vG Ay) a9) (H (F q9))) (f1 (N uX) (f2 63 (N (F vT)) (d9 (d8 qJ (N (F vS))) (I (c5 (N (E sU)) R7) a9) (G (F q9))) (f1 (O (F vT)) (d9 (d8 qJ (O (F vS))) (I bI (I Hl (I Zn (I (Z (N (E vQ)) bI) (I (c8 2047 R9) (I (c8 2047 Id) (I Vk (I Hy (I Vz (I Vy (I R0 (I (c8 2047 Hq) (I (Z (O (E vQ)) Zq) (I bE (I (Z (N (G vR)) bJ) (I Vi (I Iw (I s1 (I Bl (I Xt (I Ah (I bJ (I Fc (I (c8 2047 H8) (I (c8 2047 Ht) (I (c8 2047 Ic) (I (c8 2047 R8) (I (c8 2047 (e7 (Z (O (G vR)) (b9 Bq)))) (I (c8 2047 L7) (I (c8 2047 (e7 (Z (H vT) (b9 bN)))) (I (c8 2047 (e7 (Z (N (G vT)) (b9 bN)))) (I (Z (O (G vT)) Ax) a9)))))))))))))))))))))))))))))))) oS)))))))))))
lemma bO:a5 ab9 du 9:=Z (N (E vU)) Yt
abbrev Lv:=m4 c6 gg Ut du
abbrev nI:=D1 c6 gg fy ez gk
abbrev pB:List i1:=[⟨0,CB zm (g6 Lv),Lv⟩]
lemma oT:pB.all (nI 14)=AC:=by decide +kernel
lemma bP:a5 yd dd 7:=Z (N (G wI)) Hu
lemma bQ:d4 zz 6:=e7 (Z (O (G wI)) (b9 Xa))
set_option maxHeartbeats 0 in
lemma oU:b5 ii sj nx ig kr 0x259649248e38e38e2 11 [fk,fo,fe,fd] Uz dd=AC:=by decide +kernel
lemma bS:a5 tn dd 10:=f8 (O cM) (I He (I Zb (I As (I Hd (I At (I Hf (I (Z (N (G vV)) aR) (I (Z (O (G vV)) aP) a9)))))))) (N Vh)
lemma bT:a5 11717420 a6 6:=Z (O (E vV)) (b9 S3)
abbrev Lw:=m4 c6 gg Vb dd
abbrev nJ:=D1 c6 gg fy ez fm
abbrev Es:List i1:=[⟨0,CB rm (g6 Lw),Lw⟩]
abbrev k4:=Es.flatMap (fun s=>m3 c6 ez fm 13 (AC,s))
abbrev o6:=P0 c6 gg fy ez fm 13
abbrev n2:=P0 c6 gg fy ez fm 12
abbrev W1:=(k4.take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma iB:(W1.take 9).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iC:((W1.drop 9).take 15).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iD:(W1.drop 24).all (n2)=AC:=by decide +kernel
lemma jL:W1.all (n2)=AC:=p9 iB (h7 iC iD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:(k4.take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 (k4.take 1) (by decide +kernel) jL
set_option maxHeartbeats 0 in
lemma mA:((k4.drop 1).take 1).all (o6)=AC:=by decide +kernel
abbrev Ds:=((k4.drop 2).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma iG:(Ds.take 11).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iH:(Ds.drop 11).all (n2)=AC:=by decide +kernel
lemma jM:Ds.all (n2)=AC:=p9 iG iH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mB:((k4.drop 2).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 2).take 1) (by decide +kernel) jM
set_option maxHeartbeats 0 in
lemma mC:((k4.drop 3).take 3).all (o6)=AC:=by decide +kernel
abbrev Dt:=((k4.drop 6).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma iI:(Dt.take 24).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iJ:(Dt.drop 24).all (n2)=AC:=by decide +kernel
lemma jN:Dt.all (n2)=AC:=p9 iI iJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mD:((k4.drop 6).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 6).take 1) (by decide +kernel) jN
set_option maxHeartbeats 0 in
lemma mE:((k4.drop 7).take 1).all (o6)=AC:=by decide +kernel
abbrev Du:=((k4.drop 8).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma iK:(Du.take 11).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iL:(Du.drop 11).all (n2)=AC:=by decide +kernel
lemma jO:Du.all (n2)=AC:=p9 iK iL
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mF:((k4.drop 8).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 8).take 1) (by decide +kernel) jO
set_option maxHeartbeats 0 in
lemma mG:((k4.drop 9).take 3).all (o6)=AC:=by decide +kernel
abbrev Dv:=((k4.drop 12).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma iM:(Dv.take 23).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iN:(Dv.drop 23).all (n2)=AC:=by decide +kernel
lemma jP:Dv.all (n2)=AC:=p9 iM iN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mH:((k4.drop 12).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 12).take 1) (by decide +kernel) jP
set_option maxHeartbeats 0 in
lemma mI:((k4.drop 13).take 2).all (o6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kP:((k4.drop 15).take 1).all (o6)=AC:=by decide +kernel
abbrev Dd:=((k4.drop 16).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma gR:(Dd.take 12).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:(Dd.drop 12).all (n2)=AC:=by decide +kernel
lemma iE:Dd.all (n2)=AC:=p9 gR gS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kQ:((k4.drop 16).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 16).take 1) (by decide +kernel) iE
set_option maxHeartbeats 0 in
lemma kR:((k4.drop 17).take 4).all (o6)=AC:=by decide +kernel
abbrev De:=((k4.drop 21).take 1).flatMap (m3 c6 ez fm 12)
set_option maxHeartbeats 0 in
lemma gT:(De.take 23).all (n2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gU:(De.drop 23).all (n2)=AC:=by decide +kernel
lemma iF:De.all (n2)=AC:=p9 gT gU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kS:((k4.drop 21).take 1).all (o6)=AC:=t7 c6 gg fy ez fm 10 ((k4.drop 21).take 1) (by decide +kernel) iF
set_option maxHeartbeats 0 in
lemma kT:((k4.drop 22).take 1).all (o6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kU:((k4.drop 23).take 2).all (o6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kV:((k4.drop 25).take 2).all (o6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kW:(k4.drop 27).all (o6)=AC:=by decide +kernel
lemma nA:k4.all (o6)=AC:=p9 lZ (h7 mA (h7 mB (h7 mC (h7 mD (h7 mE (h7 mF (h7 mG (h7 mH (h7 mI (h7 kP (h7 kQ (h7 kR (h7 kS (h7 kT (h7 kU (h7 kV kW))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oV:Es.all (nJ 14)=AC:=Bz c6 gg fy ez fm 11 Es (by decide +kernel) nA
lemma bU:d4 ir 10:=e7 (Z (N (G vW)) (b9 R9))
abbrev Lx:=m4 c6 gg Vc dl
abbrev nL:=D1 c6 gg fy ez gk
abbrev pC:List i1:=[⟨0,CB 0x924965963 (g6 Lx),Lx⟩]
lemma oW:pC.all (nL 14)=AC:=by decide +kernel
abbrev Ly:=m4 c6 gg Ve (B 4095)
abbrev nM:=D1 c6 gg fy ez fg
abbrev Et:List i1:=[⟨0,CB ny (g6 Ly),Ly⟩]
abbrev h9:=Et.flatMap (fun s=>m3 c6 ez fg 13 (AC,s))
abbrev j9:=P0 c6 gg fy ez fg 13
abbrev n3:=P0 c6 gg fy ez fg 12
set_option maxHeartbeats 0 in
lemma mJ:(h9.take 1).all (j9)=AC:=by decide +kernel
abbrev Dw:=((h9.drop 1).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma iR:(Dw.take 23).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iS:(Dw.drop 23).all (n3)=AC:=by decide +kernel
lemma jQ:Dw.all (n3)=AC:=p9 iR iS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mK:((h9.drop 1).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 1).take 1) (by decide +kernel) jQ
set_option maxHeartbeats 0 in
lemma mL:((h9.drop 2).take 1).all (j9)=AC:=by decide +kernel
abbrev W2:=((h9.drop 3).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma iT:(W2.take 14).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iU:((W2.drop 14).take 19).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iV:(W2.drop 33).all (n3)=AC:=by decide +kernel
lemma jR:W2.all (n3)=AC:=p9 iT (h7 iU iV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mM:((h9.drop 3).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 3).take 1) (by decide +kernel) jR
abbrev Dx:=((h9.drop 4).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma iW:(Dx.take 24).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iX:(Dx.drop 24).all (n3)=AC:=by decide +kernel
lemma jS:Dx.all (n3)=AC:=p9 iW iX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mN:((h9.drop 4).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 4).take 1) (by decide +kernel) jS
set_option maxHeartbeats 0 in
lemma mO:((h9.drop 5).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mP:((h9.drop 7).take 4).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma mQ:((h9.drop 11).take 1).all (j9)=AC:=by decide +kernel
abbrev Dy:=((h9.drop 12).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma iY:(Dy.take 25).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iZ:(Dy.drop 25).all (n3)=AC:=by decide +kernel
lemma jT:Dy.all (n3)=AC:=p9 iY iZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mR:((h9.drop 12).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 12).take 1) (by decide +kernel) jT
set_option maxHeartbeats 0 in
lemma mS:((h9.drop 13).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kX:((h9.drop 14).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kY:((h9.drop 16).take 2).all (j9)=AC:=by decide +kernel
abbrev Df:=((h9.drop 18).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma gV:(Df.take 28).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gW:(Df.drop 28).all (n3)=AC:=by decide +kernel
lemma iO:Df.all (n3)=AC:=p9 gV gW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kZ:((h9.drop 18).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 18).take 1) (by decide +kernel) iO
abbrev Dg:=((h9.drop 19).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma gX:(Dg.take 44).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gY:(Dg.drop 44).all (n3)=AC:=by decide +kernel
lemma iP:Dg.all (n3)=AC:=p9 gX gY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lA:((h9.drop 19).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 19).take 1) (by decide +kernel) iP
set_option maxHeartbeats 0 in
lemma lB:((h9.drop 20).take 1).all (j9)=AC:=by decide +kernel
abbrev Dh:=((h9.drop 21).take 1).flatMap (m3 c6 ez fg 12)
set_option maxHeartbeats 0 in
lemma gZ:(Dh.take 26).all (n3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hC:(Dh.drop 26).all (n3)=AC:=by decide +kernel
lemma iQ:Dh.all (n3)=AC:=p9 gZ hC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:((h9.drop 21).take 1).all (j9)=AC:=t7 c6 gg fy ez fg 10 ((h9.drop 21).take 1) (by decide +kernel) iQ
set_option maxHeartbeats 0 in
lemma lD:((h9.drop 22).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lE:((h9.drop 23).take 4).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lF:((h9.drop 27).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lG:((h9.drop 29).take 4).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lH:((h9.drop 33).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lI:((h9.drop 34).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lJ:((h9.drop 35).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lK:((h9.drop 36).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lL:((h9.drop 37).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lM:((h9.drop 39).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lN:((h9.drop 41).take 7).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lO:((h9.drop 48).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lP:((h9.drop 49).take 1).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lQ:((h9.drop 50).take 2).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lR:((h9.drop 52).take 3).all (j9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lS:(h9.drop 55).all (j9)=AC:=by decide +kernel
lemma nB:h9.all (j9)=AC:=p9 mJ (h7 mK (h7 mL (h7 mM (h7 mN (h7 mO (h7 mP (h7 mQ (h7 mR (h7 mS (h7 kX (h7 kY (h7 kZ (h7 lA (h7 lB (h7 lC (h7 lD (h7 lE (h7 lF (h7 lG (h7 lH (h7 lI (h7 lJ (h7 lK (h7 lL (h7 lM (h7 lN (h7 lO (h7 lP (h7 lQ (h7 lR lS))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oX:Et.all (nM 14)=AC:=Bz c6 gg fy ez fg 11 Et (by decide +kernel) nB
abbrev jW:List ℕ:=[4030,4027,4023,3999,4029,4015,4031,3966,3963,3959,3935,3965,3951,3967,3582,3579,3575,3551,3581,3567,3583,2046,2043,2039,2015,2045,2031,2047,3070,3067,3063,3039,3069,3055,3071,3838,3835,3831,3807,3837,3823,3839,4094,4091,4087,4063,4093,4079,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:f5 c6 i2 fy ez 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:(y5 ez 0 0 14 [] c6 (m4 c6 i2 [] a6)).all (fun s=>jW.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI:d4 c6 14:=gQ kA i6 gO (I (i7 i6 i8 (N (F rT)) (c5 pW Ya)) (I (i7 i6 i8 (N (E rU)) (Z (O (F rU)) Ym)) (I (i7 i6 i8 (O (E rU)) (c5 (N (H uA)) H5)) (I (i7 i6 i8 (O (H uA)) (c5 sR H5)) (I (i7 i6 i8 (N (G uA)) (c5 q4P H5)) (I (i7 i6 i8 (O (G uA)) (c5 (N (F uA)) H5)) (I (i7 i6 i8 (O (F uA)) H5) (I (i7 i6 i8 (O (E tB)) (c5 (N (H rV)) H6)) (I (F4 (d8 vX (H (F qX))) (I Yj (I Gi (I Yi (I Gw (I (c5 (N (F qO)) Hg) (I (c5 (N (F qO)) Au) a9)))))) oB) (I (i7 i6 i8 (O (F qO)) (c5 (N (E qO)) H6)) (I (i7 i6 i8 (O (E qO)) (c5 wX H6)) (I (i7 i6 i8 (O (E uL)) (c5 vI Ay)) (I (i7 i6 i8 (N (H uU)) (c5 (N (G sG)) H6)) (I (i7 i6 i8 (O (H uU)) H6) (I (i7 i6 i8 (N (G uU)) (c5 (N (G rZ)) R6)) (I (F4 (d8 vX (F (H rB))) (I Yw (I (Z (O (G uU)) Gi) (I (Z (N (F uU)) Ar) (I (Z (O (F uU)) Ar) a9)))) oJ) (I (i7 i6 i8 (N (E uU)) (c5 (O (E uU)) R6)) (I (i7 i6 i8 (N (H sU)) (c5 wV Hj)) (I (i7 i6 i8 (O (H sU)) (c5 (N (G sU)) R6)) (I (i7 i6 i8 (O (G sU)) (c5 wM Hk)) (I (i7 i6 i8 (N (F sU)) R6) (I (i7 i6 i8 (O (F sU)) (c5 (N (E sU)) R7)) (I (F4 (d8 vX (G (F rB))) (I (c5 qP aK) (I (c5 qP aL) (I (Z (O (H uN)) Al) (I (c5 qP Hv) (I (Z (N (G uN)) Yg) (I (c5 qP (f8 (O (H uQ)) (I Za (I Gt (I aM (I aQ (I aR (I aT (I (Z (O (G uO)) aT) (I Ao (I (Z (O (F uO)) Hx) a9))))))))) (H (F q7)))) a9)))))) oM) (I (i7 i6 i8 (N (G wH)) (c5 qR S2)) (I (i7 i6 i8 (O (G wH)) (c5 q4W S2)) (I (i7 i6 i8 (F wH) (c5 (N (E rF)) S2)) (I (i7 i6 i8 (N (E wH)) (c5 (F sW) S2)) (I (i7 i6 i8 (O (E wH)) S2) (I (i7 i6 i8 (H vY) (c5 (O (H rX)) L2)) (I (i7 i6 i8 (N (G vY)) Ym) (I (i7 i6 i8 (O (G vY)) (c5 (N (F vY)) L2)) (I (i7 i6 i8 (O (F vY)) (c5 vH L2)) (I (i7 i6 i8 (N (E vY)) (c5 (O (E vY)) Ay)) (I (i7 i6 i8 (H vU) (c5 (N (G vU)) L2)) (I (i7 i6 i8 (O (G vU)) Ze) (I (i7 i6 i8 (N (F vU)) (c5 (N (F rZ)) R7)) (I (F4 (d8 vX (N (E vS))) (I (Z (O (F vU)) Gz) (I Gz (I Yv (I bO (I (c5 vJ Hg) (I (c5 vJ Au) a9)))))) oT) (I (i7 i6 i8 (O (E vU)) (c5 qM L1)) (I (i7 i6 i8 (H vZ) (c5 vK L1)) (I (i7 i6 i8 (N (G vZ)) (c5 xF L1)) (I (i7 i6 i8 (O (G vZ)) (c5 (N (F vZ)) L1)) (I (i7 i6 i8 (O (F vZ)) L1) (I (i7 i6 i8 (N (E vZ)) R7) (I (F4 (d8 vX (N (F uV))) (I Au (I Hg (I (k8 (f2 fk (O (F sV)) (d9 (d8 sX (O (E vS))) (I (Z (O (E vZ)) Gv) a9) (E (F q9))) (f1 wS (f2 fo xE (d9 (d8 sX (N (H uV))) (I Gw a9) (H (E q9))) (f1 (H vV) (f2 fe xD (d9 (d8 sX (O (H uV))) (I bO a9) (G (E q9))) (f1 (O (E wI)) (f2 fd xB (d9 (d8 sX (N (G uV))) (I Gv a9) (F (E q9))) (f1 (N (E wI)) (d9 (d8 sX (O (G uV))) (I (Z (H wI) aS) (I Ys (I bP (I Aq (I Gu (I (c8 4091 (e7 (Z (F wI) (b9 (o9 (N cM) (I Br (I bQ a9)) (E (E q9))))))) (I (c8 4091 Br) (I (c8 4091 S3) (I (c8 4091 Bb) (I Hx (I Yc a9))))))))))) oU)))))))))) (I aL (I bS (I (Z (N (F vV)) bS) (I aM (I Hu (I bP (I Hf (I aJ (I Hc (I Gt (I Ha (I (Z (O (F vV)) As) (I Zd (I He (I At (I Hd (I Yz (I (Z (N (E vV)) P9) (I Zc (I Hv (I (c8 4091 (e7 (Z (H vW) (b9 bT)))) (I (c8 4091 cN) (I (c8 4091 cO) (I (c8 4091 (e7 bT)) (I Hx (I aK (I (c8 4091 S3) (I (c8 4091 Bb) a9))))))))))))))))))))))))))))))) oV) (I (F4 (d8 vX (O (F uV))) (I (c8 4087 bU) (I Hm (I Fp (I Fo (I (Z (O (G vW)) Z9) (I Z9 a9)))))) oW) (I (i7 i6 i8 (N (F vW)) Hj) (I (i7 i6 i8 (O (F vW)) Ay) (I (i7 i6 i8 (N (E vW)) Hk) (I (F4 (d8 vX (O (E uV))) (I (c8 4095 Fv) (I (c8 4095 aH) (I (c8 4095 (e7 (Z (O (E vW)) (b9 M5)))) (I (c8 4095 (e7 (Z (H wA) (b9 Hi)))) (I (c8 4095 Hq) (I (c8 4095 Ab) (I (c8 4095 Hi) (I (c8 4095 K9) (I (c8 4095 R3) (I (c8 4095 F1) (I (c8 4095 Hp) (I (c8 4095 (o9 (d8 qD (N (E uV))) (I Il (I S5 (I M1 (I M2 (I M5 (I cQ (I Ba (I Ih (I Xw (I bQ (I cP (I (e7 (Z (N (G wA)) (b9 Ba))) (I Im (I (e7 (Z (N (F wA)) (b9 (e7 (Z (O (G wA)) (b9 In)))))) a9)))))))))))))) (O Vh))) (I (c8 4095 Zy) (I (c8 4095 Zm) (I (c8 4095 S7) (I (c8 4095 Q7) (I (c8 4095 Xl) (I (c8 4095 Af) (I (c8 4095 Fz) (I (c8 4095 Zz) (I (c8 4095 Hr) (I (c8 4095 K7) (I (c8 4095 (e7 (Z (O (F wA)) (b9 K7)))) (I (c8 4095 Xk) (I (c8 4095 H9) (I (c8 4095 bU) (I (c8 4095 Ae) (I (c8 4095 R9) (I (c8 4095 Q6) (I (c8 4095 H8) (I (c8 4095 Bd) (I (c8 4095 (e7 bK)) (I (c8 4095 S3) (I (c8 4095 (e7 (Z (N (E wA)) (b9 S4)))) (I (c8 4095 bC) (I (c8 4095 Ib) (I (c8 4095 R5) (I (c8 4095 Ac) (I (c8 4095 Hs) (I (c8 4095 Q4) (I (c8 4095 Bb) (I (c8 4095 (e7 (Z (O (E wA)) (b9 bM)))) a9)))))))))))))))))))))))))))))))))))))))))) oX) a9)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ee g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19415170293:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j7 c6 (Ie c6) (i3 C9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp kC i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:i3 C9 i=0
      . exact Or.inl hx0
      . by_cases hx1:i3 C9 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (hW Lp (Nat.le_of_not_lt h))
 have hfin:i3 (P2 C.gates C9) C.output=i2:=by
  rw [← kB,i3,jC,List.map_map]
  congr 1;unfold C9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=V1 (nu2:=1) (jD C.gates hF N2.1 N2.2.1 12 C9 (Ie c6) Lp lW hinv C.output hfin) hs (by rw [dV];exact hN)
 rw [← N2.2.2] at hb
 exact hI hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem mW (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19415170293:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124969__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Eg:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,8]⟩,⟨.or,[0,7]⟩,⟨.or,[4,13]⟩,⟨.or,[6,12]⟩,⟨.or,[9,13]⟩,⟨.or,[10,11]⟩,⟨.or,[5,15]⟩,⟨.or,[12,16]⟩,⟨.or,[10,14]⟩,⟨.or,[3,17]⟩,⟨.or,[6,21]⟩,⟨.and,[19,22]⟩,⟨.and,[18,20]⟩,⟨.or,[2,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem mV:PEqualNP.MetaComplexity.FanInTwo Eg:=by
 intro g hg
 simp only [Eg,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124969__k15_aux
open PEqualNP.Outside.V_meta_124969__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124969__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19415170293 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19415170293 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Eg, mV, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => mW C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
