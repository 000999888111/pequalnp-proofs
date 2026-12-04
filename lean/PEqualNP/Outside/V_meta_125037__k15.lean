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
namespace PEqualNP.Outside.V_meta_125037__k15_aux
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
def k9:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k9 k (nu - 1) (insert z av))
def n3:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n3 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n3 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n3 u (un - 1) (insert z d) av)
def Jy (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t4 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Jy bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t4 bop uop AB s z s'/\i8 nu zs s') \/
   (0 < nu/\t4 bop uop AC s z s'/\i8 (nu - 1) zs s')
variable {bop uop goal}
lemma E5 {k e d:ℕ} {o:ac α} (h:k9 bop uop goal k e o) (g:e<=d):k9 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma U5 {k n c nu2:ℕ} {f:ac α} (h:k9 bop uop goal k c f) (e:k<=n) (d:c<=nu2):k9 bop uop goal n nu2 f:=by
 have i:k9 bop uop goal k nu2 f:=E5 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I0 {k nu:ℕ} {f e:ac α} (h:k9 bop uop goal k nu f) (c:f ⊆ e):k9 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Au {u un:ℕ} {d j i:ac α} (h:n3 bop uop u un d j) (f:i ⊆ j):n3 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Iq {u un m f:ℕ} {d r:ac α} (p:n3 bop uop u un d r) (s:k9 bop uop goal m f r):k9 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using E5 (I0 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Id {u un:ℕ} {c d:ac α} (h:n3 bop uop u un c d):n3 bop uop (u+1) un c d:=inl h
lemma If {u un:ℕ} {d g:ac α} (h:n3 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n3 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Ig {u un:ℕ} {d m:ac α} (h:n3 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n3 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Ib {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n3 bop uop u un h s) (p:t4 bop uop e s z m):n3 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Au (If o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Au (Ig o l i) (bR z d)
lemma Ic {d c:ℕ} {g:W α} {s:ac α} (h:i8 bop uop goal d g s) (i:d<=c):i8 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Io {k nu:ℕ} {l:ac α} (h:k9 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,i8 bop uop goal nu m s:=by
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
    . exact ⟨m,BX d,t,sub,Ic g (by omega)⟩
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
lemma Hv {nu:ℕ} {j:W α} {s:ac α} (h:i8 bop uop goal nu j s):k9 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,I0 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,I0 m e⟩)
lemma p8 {nu:ℕ} {g:W α} {s:ac α} (h:i8 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma bT (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:i8 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma bU (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:i8 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Bc (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:i8 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p8 f;rw[bq e] at l;have o:=ca ({a,b}:ac α) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bq e];simp only[bc] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases bd.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bs _ (by simp),ha⟩
      . exact ⟨b,bs _ (by simp),y⟩
    . exact ⟨w,br _ j,q⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p8 f;rw[bq e] at l;have o:=ca ({a}:ac α) c;simp only[bL,bc] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ) (goal:ℕ)
def M8 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Jy bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def m9:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (M8 bop uop AB ls s z s'/\m9 nu z zs s') \/
   (0 < nu/\M8 bop uop AC ls s z s'/\m9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o4 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:m9 bop uop goal nu p j s):i8 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma cA {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:m9 bop uop goal nu m i s) (l:s.card=i.length+1):m9 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p8 (o4 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p8 (o4 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma dI {o m:aa} {s0 s1 g8:ac ℕ} {c j:ℕ} (h1:t4 bop uop o s0 c s1) (h2:t4 bop uop m s1 j g8) (b2:¬ M8 bop uop m c s1 j g8):(∃ d2 ⊆ s0,t4 bop uop o d2 c g8)\/(j < c/\∃ sm,t4 bop uop m s0 j sm/\t4 bop uop o sm c g8):=by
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
def J2:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J2 xs ys)
 | _,_=>False
lemma bZ (c:W ℕ) {e d:W ℕ} (h:J2 e d):J2 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma dZ:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ J2 m h:=by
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
def t8 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t4 bop uop AB s0 z sm/\t8 bop uop un zs sm s) \/
   (0 < un/\t4 bop uop AC s0 z sm/\t8 bop uop (un - 1) zs sm s)
lemma cN {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:t8 bop uop d p f l) (s:t8 bop uop e q l j):t8 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma dJ {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:t8 bop uop un p f e) (g:t4 bop uop c e z d):t8 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply cN h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma bG {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:t8 bop uop d p f j) (r:i8 bop uop goal e q j):i8 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma bW {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:t8 bop uop un p r s):n3 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n3 bop uop u d f o->t8 bop uop c p o l ->
   n3 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Ib q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Ib q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma bN:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),t8 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\t8 bop uop c L e d/\t4 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BP];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma cL {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ i8 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,i8 bop uop goal o ys l3)->¬ J2 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->t8 bop uop h m s0 s->i8 bop uop goal f l s->m9 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t4 bop uop p s z2 c ->
    i8 bop uop goal i l c ->
    M8 bop uop p (m.getLastD 0) s z2 c /\
    m9 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:M8 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g8,hz,hs,s1⟩;exact ⟨A,m0,g8,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BT h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      bN d.reverse h z1 s0 s (hp ▸ b0)
     rcases dI o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n3 bop uop d.reverse.length e1 d3 l3 :=
        Au (bW p0 a0) e4
       have a2:i8 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BP];omega,q,by simpa using e⟩⟩
       have l1:k9 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Hv a2
       have h0:k9 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        E5 (Iq k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Io h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:i8 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:i8 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BP];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BP];omega,d1,by simpa using h1⟩⟩
       have e3:i8 bop uop goal o ys s0 :=
        Ic (bG a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:J2 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact bZ d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':t8 bop uop (h+p.toNat) (m++[z2]) s0 c:=dJ b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma dL {k nu:ℕ} {g:ac ℕ} (h:k9 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,m9 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Io h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i8 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i8 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ i8 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  dZ t (fun xs=>∃ s ⊆ g,i8 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=cL y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma fW {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma gK {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma G9 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 fW L f c e d
lemma n0 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 gK L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma fY {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma S6 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma gI {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma i4 (a b:ℕ):land a b=a&&&b:=rfl
lemma i2 (a b:ℕ):lor a b=a|||b:=rfl
lemma w8 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i5 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma U9 (x l:ℕ):d0 x l=(x/64^l) % 64:=by
 unfold d0;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma q1 (x:ℕ):d0 x 0=x % 64:=by rw[U9];simp
lemma q0 (x l:ℕ):d0 x (l+1)=d0 (x/64) l:=by rw[U9,U9,Nat.div_div_eq_div_mul,ch,ci]
lemma x0 (x y l:ℕ):d0 (x&&&y) l=d0 x l&&&d0 y l:=by unfold d0;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma v8 (x y l:ℕ):d0 (x|||y) l=d0 x l|||d0 y l:=by unfold d0;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Az:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d0 x l+d0 y l < 64)->x+y < 64^L/\∀ l < L,d0 (x+y) l=d0 x l+d0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[q1] using c 0 (AG L)
  have d:∀ l < L,d0 (x/64) l+d0 (y/64) l < 64:=fun l h=>by
   simpa[q0] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[q1,q1,q1,f]
    | succ l=>rw[q0,q0,q0,g];exact e l (cw h)
lemma n1:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d0 y l<=d0 x l)->x - y < 64^L/\∀ l < L,d0 (x - y) l=d0 x l - d0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[q1] using g 0 (AG L)
  have c:∀ l < L,d0 (y/64) l<=d0 (x/64) l:=fun l e=>by
   simpa[q0] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d0 b l<=d0 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cf (by simpa[ch,ci] using v);have hb':b/64 < 64^k:=cf (by simpa[ch,ci] using t);have hhd:b % 64<=a % 64:=by simpa[q1] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q0] using h (l+1) (BA e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q1,q1,q1,f]
  | succ l=>rw[q0,q0,q0,j];exact d l (cw e)
def g4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g4 L
def l7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l7 K rest
lemma v7:∀ (L x:ℕ),x < 64^L->(x&&&g4 L=g4 L<->∀ l < L,32<=d0 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g4]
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
  rw[d];unfold g4;have t:(32+64*g4 L) % 64=32:=by omega
  have y:(32+64*g4 L)/64=g4 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q1];exact z
    | succ l=>rw[q0];exact m l (cw p)
  . intro h;exact ⟨by simpa[q1] using h 0 (AG L),
     fun l p=>by simpa[q0] using h (l+1) (BA p)⟩
lemma S9 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):l7 K c < 64^c.length/\∀ l < c.length,d0 (l7 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[l7],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold l7;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[q1];simp only[BB];omega
    | succ l =>
     rw[q0];have f:((32+K - p.2)+64*l7 K d)/64=l7 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma v6 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Cj {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma V5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma eG {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma cW {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma dK {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma eH {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eP {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u5 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def o6:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o6 n
lemma dQ (L:ℕ):o6 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o6;rw[ch,ci];omega
lemma Aw (L l:ℕ) (e:l < L):d0 (o6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o6;cases l with
  | zero=>rw[q1];omega
  | succ l =>
   rw[q0];have c:(1+64*o6 L)/64=o6 L:=by omega
   rw[c];exact d l (cw e)
lemma bM (L:ℕ):g4 L=32*o6 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g4 o6;rw[c];omega
lemma dC (L:ℕ):shiftRight (g4 L) 5=o6 L:=by
 change (g4 L)>>>5=o6 L;rw[Nat.shiftRight_eq_div_pow,bM];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma By (x y l:ℕ):d0 (x^^^y) l=d0 x l^^^d0 y l:=by unfold d0;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma cX:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d0 x l=d0 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[q1] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q0] using c (l+1) (BA h))
  omega
lemma eQ {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma fC {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma U1 (a b:ℕ):a<=a|||b:=by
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
lemma H4 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact U1 (a&&&b) a
lemma Bd (a b:ℕ):a&&&b<=b:=by rw[bj];exact H4 b a
lemma Cc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact U1 a b
end BitPacked
section MaskOps
def f5 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g5 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j1 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma gA (M a b:ℕ):f5 M a b=f5 M b a:=by simp[f5,bj,bh,Finset.pair_comm]
lemma C5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma F1 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N0 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma M9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ih {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j1 c o (a&&&c)) (p:j1 c o (b&&&c)) (q:z ∈ f5 M a b):j1 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f5 c t s):=by
 simp only[f5,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[C5] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,C5];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[F1] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,M9 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,M9 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Ii {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j1 c h (a&&&c)) (i:z ∈ g5 M a):j1 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g5 c o):=by
 simp only[g5,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[N0 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def g9 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma A6 (c w:ℕ):g9 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold g9;simp
lemma Bv {d x y:ℕ} {c:ac ℕ} (h:j1 d c y):j1 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma S8 {c a b z:ℕ} {h:ac ℕ} (d:g9 c a=AC) (e:j1 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j1 c h (z&&&c):=by
 rcases (A6 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[C5,g];exact inl (by simp)
 . rw[F1,g,Nat.zero_or];exact e
 . rw[C5,f,bj,bi,cg];exact e
 . rw[F1,f,bh,M9 (by rw[bi,cg])];exact inr (inl rfl)
lemma Hq {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),i8 (f5 M) (g5 M) f nu zs s->(∀ w ∈ s,j1 d t (w&&&d))->∃ m,m+(s.filter (fun w=>g9 d w=AC)).card<=zs.length/\k9 (f5 d) (g5 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:g9 d f=AB:=by cases h:g9 d f;rfl;exact ((A6 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>g9 d w=AC)=∅:=by ext x;simp only[be,bf,BR,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j1 d t (w&&&d))->∀ w ∈ insert z c,j1 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Bv (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j1 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>g9 d w=AC)).card <= (c.filter (fun w=>g9 d w=AC)).card+(if g9 d a=AC then 1 else 0)+(if g9 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>g9 d w=AC)) (c.filter (fun w=>g9 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>g9 d w=AC)).card <= (if g9 d a=AC then 1 else 0)+(if g9 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>g9 d w=AC)).card=(c.filter (fun w=>g9 d w=AC)).card+(if g9 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f5] using (be.mp hz).1
    have v:g9 d a=AC->g9 d b=AC->g9 d z=AC:=fun j l=>by
     rw[A6] at j l ⊢;rcases d3 with rfl | rfl
     . rw[C5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[F1];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:g9 d a=AC\/g9 d b=AC\/g9 d z=AC
    . have i:j1 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact S8 j a1 d3
       . exact S8 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((A6 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:g9 d a<;>cases l:g9 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ih t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j1 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:g9 d z=g9 d a:=by
     rw[e3,Bool.eq_iff_iff,A6,A6,N0 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BZ] using congrArg (d^^^·) h0;left;simpa[<- BZ] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>g9 d w=AC)).card <= (c.filter (fun w=>g9 d w=AC)).card+(if g9 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if g9 d a=AC then {a} else ∅) (c.filter (fun w=>g9 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>g9 d w=AC)).card=(c.filter (fun w=>g9 d w=AC)).card+(if g9 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:g9 d a=AC
    . have i:j1 d t (z&&&d):=((A6 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E5 r (by omega)⟩
    . rcases Ii c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E5 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y5:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y5 l
lemma Bz (l:W aa) (i:ℕ):(y5 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y5]
 | cons b l c =>
  cases i with
  | zero=>simp only[y5,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y5];cases b
   . simp
   . simp;omega
lemma W9 (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def t6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma sF (c:W (ℕ×ℕ)) (w:ℕ):t7 c w=y5 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (t7 e w))) (CB 2 (t7 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[W9,f,bu,y5];cases w.testBit d.1<;>simp
lemma sE (c:W (ℕ×ℕ)) (w:ℕ):t6 c w=y5 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (t6 e w))) (CB 2 (t6 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[W9,f,bu,y5];cases w.testBit d.2<;>simp
lemma Ix {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BY];by_cases h:r < l.length<;>simp[h]
lemma u7 (c:W (ℕ×ℕ)) (w r:ℕ):(t7 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[sF,Bz,Ix]
lemma u6 (c:W (ℕ×ℕ)) (w r:ℕ):(t6 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[sE,Bz,Ix]
lemma hH (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a&&&b)=t7 c a&&&t7 c b:=by apply au;intro r;rw[aq,u7,u7,u7];split_ifs<;>simp
lemma iP (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a|||b)=t7 c a|||t7 c b:=by apply au;intro r;rw[ar,u7,u7,u7];split_ifs<;>simp
lemma gQ (c:W (ℕ×ℕ)) (a b:ℕ):t6 c (a&&&b)=t6 c a&&&t6 c b:=by apply au;intro r;rw[aq,u6,u6,u6];split_ifs<;>simp
lemma hU (c:W (ℕ×ℕ)) (a b:ℕ):t6 c (a|||b)=t6 c a|||t6 c b:=by apply au;intro r;rw[ar,u6,u6,u6];split_ifs<;>simp
lemma hI {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):t7 c (M^^^a)=(2^c.length - 1)^^^t7 c a:=by
 apply au;intro r;rw[ax,aw,u7,u7];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma gR {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):t6 c (M^^^a)=(2^c.length - 1)^^^t6 c a:=by
 apply au;intro r;rw[ax,aw,u6,u6];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def N5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Cd (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Cd (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Cd (p,q)).map fun q=>(p,q))
lemma Bi (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v0 M c d<->g ∈ N5 M c d:=by
 simp only[v0,N5,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Cd (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Bs (M c:ℕ) (e:W ℕ):∀ f ∈ v0 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Bi] at d;simp only[N5,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j6 where
 | nil:j6
 | cons:J->ℕ->ℕ->j6->j6
inductive g2 where
 | nil:g2
 | cons:J->ℕ->ℕ->ℕ->g2->g2
inductive e8 where
 | nil:e8
 | cons:J->aa->ℕ->ℕ->e8->e8
section FastEval
def y6 (n:ℕ) (f:ℕ->aa):aa:=f n
def R3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j2 (n:ℕ) (f:ℕ->aa):y6 n f=f n:=rfl
lemma Cz {α:Type} (n:ℕ) (f:ℕ->α):R3 n f=f n:=rfl
lemma f9 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma O1 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f4 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g3 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j0 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def F8 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma hJ (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j0 c a b s=AC:=by
 unfold j0;simp only[i5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma gE (c a s:ℕ) (h:c=0\/c=a\/c < s):F8 c a s=AC:=by
 unfold F8;simp only[i5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma C9 (c a b s:ℕ):j0 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold j0;simp only[i5];by_cases i:beq c 0=AC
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
def e0 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def b6 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e0 d w) ih) ws
lemma x8 (d:aa):b6 d []=0:=rfl
lemma o7 (d:aa) (w:J) (c:W J):b6 d (w::c)=(e0 d w)|||b6 d c:=rfl
lemma A7 (d:aa) (c e:W J):b6 d (c++e)=b6 d c|||b6 d e:=by
 induction c with
 | nil=>simp[x8]
 | cons x xs f=>simp[o7,f,bg]
lemma y7 (d:aa) (l:W J):b6 d l.reverse=b6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,A7,c,o7,o7,x8,co,bh]
lemma m8 (d:aa) (c:W J) (r:ℕ):(b6 d c).testBit r=c.any (fun w=>(e0 d w).testBit r):=by
 induction c with
 | nil=>simp[x8]
 | cons w c e=>simp[o7,e]
def c0 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e6 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def J5 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=J5 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e0 d w2) g8::e
  | _,[]=>[0]
lemma fJ (d:aa):∀ c:W J,J5 d c=match c with | []=>[] | _::e=>b6 d e::J5 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J5
   simp only[f];rfl
lemma g7 (c:W J):c0 c=b6 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c0 c)=lor w.s0 (b6 AB c);rw[d]
lemma j8 (c:W J):e6 c=b6 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e6 c)=lor w.s1 (b6 AC c);rw[d]
def i6:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i6 tl)
lemma S2 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(i6 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[i6,i2,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Is {w:J} {ws:W J} (d:w ∈ ws):w.tt<=i6 ws :=
 Cc (fun _ c=>S2 d c)
lemma dN {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (i6 ws) :=
 Cc fun r h=>by
  simp only[i2,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (S2 e d)
lemma dP {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=i6 ws :=
 Cc fun r h=>by
  simp only[i2,ar,ae] at h
  rcases h with f | e
  . exact S2 d f
  . exact S2 c e
def f1:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma I2 (c:W J):AV (f1 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma eI (d:aa) (c:W J):b6 d (f1 c)=b6 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f1,o7,y7]
lemma E6 (c:W J):c0 (f1 c)=c0 c:=by rw[g7,g7,eI]
def j4:W J->j6
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (lor w.tt (i6 tl)) (j4 tl)
def d7:W J->g2
 | []=>.nil
 | w::tl=>.cons w (e6 tl) (c0 tl) (lor w.tt (i6 tl)) (d7 tl)
def f2 (ck:J->aa):W J->e8
 | []=>.nil
 | w::tl=>.cons w (ck w) (e6 tl) (lor w.tt (i6 tl)) (f2 ck tl)
def N9 (l:j6):W J:=j6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m6 (l:g2):W J:=g2.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m3 (l:e8):W J:=e8.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma dM (c:W J):N9 (j4 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::N9 (j4 d)=w::d;rw[e]
lemma j7 (c:W J):m6 (d7 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m6 (d7 d)=w::d;rw[e]
lemma o5 (e:J->aa) (c:W J):m3 (f2 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m3 (f2 e d)=w::d;rw[f]
def V1 (ws:W J) (s0 tt:ℕ) (sl:j6) (k:ℕ->ℕ->j6->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j6->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def V2 (ws:W J) (s0 s1 tt:ℕ) (sl:g2) (k:ℕ->ℕ->ℕ->g2->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g2->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def U2 (ws:W J) (s0 s1 tt:ℕ) (sl:e8) (k:ℕ->ℕ->ℕ->e8->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e8->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def T0 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e8) (k:ℕ->ℕ->ℕ->ℕ->e8->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e8->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def N2 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e8) (k:ℕ->ℕ->ℕ->e8->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e8->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def O6 (ws:W J) (k:ℕ->g2->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>V2 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Cv (pz d:ℕ) (ws:W J) (k:ℕ->e8->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>N2 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Jn (ws:W J) (k:ℕ->e8->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>U2 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Iz (ws:W J) (k:ℕ->ℕ->e8->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>T0 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Cy (ws:W J) (k:ℕ->j6->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>V1 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma eJ (d:W J):∀ c k,V1 d (c0 c) (i6 c) (j4 c) k=k (c0 (d.reverse++c)) (i6 (d.reverse++c)) (j4 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change V1 e (c0 (w::c)) (i6 (w::c)) (j4 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma eK (d:W J):∀ c k,V2 d (c0 c) (e6 c) (i6 c) (d7 c) k=k (c0 (d.reverse++c)) (e6 (d.reverse++c)) (i6 (d.reverse++c)) (d7 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change V2 e (c0 (w::c)) (e6 (w::c)) (i6 (w::c)) (d7 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma cT (d:W J):∀ c k,U2 d (c0 c) (e6 c) (i6 c) (f2 (fun _=>AB) c) k=k (c0 (d.reverse++c)) (e6 (d.reverse++c)) (i6 (d.reverse++c)) (f2 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change U2 e (c0 (w::c)) (e6 (w::c)) (i6 (w::c)) (f2 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma eB (e c:ℕ) (f:W J):∀ d k,N2 e c f (c0 d) (e6 d) (i6 d) (f2 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c0 (f.reverse++d)) (e6 (f.reverse++d)) (i6 (f.reverse++d)) (f2 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f2 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e6 d) (lor w.tt (i6 d)) (f2 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f2,j]
  change AA (motive:=fun _=>aa)
   (N2 e c g (c0 (w::d)) (e6 (w::d)) (i6 (w::d)) (.cons w AB (e6 d) (lor w.tt (i6 d)) (f2 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (N2 e c g (c0 (w::d)) (e6 (w::d)) (i6 (w::d)) (.cons w AC (e6 d) (lor w.tt (i6 d)) (f2 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma V6 (c:W J) (k:ℕ->j6->aa):Cy c k=k (c0 c) (j4 (f1 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change V1 d (c0 []) (i6 []) (j4 []) _=_;rw[eJ];simp only[AK,f1,j4];congr 1;change lor a.s0 (c0 d.reverse)=lor a.s0 (c0 d);rw[g7,g7,y7]
lemma F6 (c:W J) (k:ℕ->g2->aa):O6 c k=k (c0 c) (d7 (f1 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change V2 d (c0 []) (e6 []) (i6 []) (d7 []) _=_;rw[eK];simp only[AK,f1,d7];congr 1;change lor a.s0 (c0 d.reverse)=lor a.s0 (c0 d);rw[g7,g7,y7]
lemma V0 (e c:ℕ) (d:W J) (k:ℕ->e8->aa):Cv e c d k=k (c0 d) (f2 (fun w=>beq (land (sub e w.c) c) c) (f1 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change N2 e c f (c0 []) (e6 []) (i6 []) (f2 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[eB];simp only[AK,f1,f2];congr 1;change lor a.s0 (c0 f.reverse)=lor a.s0 (c0 f);rw[g7,g7,y7]
lemma Ja (c:W J) (k:ℕ->e8->aa):Jn c k=k (c0 c) (f2 (fun _=>AB) (f1 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change U2 d (c0 []) (e6 []) (i6 []) (f2 (fun _=>AB) []) _=_;rw[cT];simp only[AK,f1,f2];congr 1;change lor a.s0 (c0 d.reverse)=lor a.s0 (c0 d);rw[g7,g7,y7]
def f0:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f0 tl
def d6:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f0 tl)|||d6 tl
lemma N1 (c d:W J):f0 (c++d)=f0 c|||f0 d:=by
 induction c with
 | nil=>simp[f0]
 | cons w tl e=>simp[f0,e,bg]
lemma U7 (d c:W J):d6 (d++c)=(f0 d&&&f0 c)|||d6 d|||d6 c:=by
 induction d with
 | nil=>simp[f0,d6]
 | cons w e f=>simp only[cd,d6,f0,N1,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f0 e).testBit r<;>cases (f0 c).testBit r<;>cases (d6 e).testBit r<;>cases (d6 c).testBit r<;>rfl
lemma I1 (l:W J):f0 l.reverse=f0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,N1,c];simp[f0,bh]
lemma Ir (c:W J):f0 c=e6 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f0 d=lor w.s1 (e6 d);rw[e];rfl
lemma M7 (l:W J):d6 l.reverse=d6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,U7,I1,c];simp only[f0,d6,co,Nat.and_zero];rw[bj,bh]
lemma Bu (c:W J):d6 (f1 c)=d6 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f1,d6,I1,M7]
lemma bV (d:W J):∀ c k,T0 d (c0 c) (e6 c) (d6 c) (i6 c) (f2 (fun _=>AB) c) k=k (c0 (d.reverse++c)) (e6 (d.reverse++c)) (d6 (d.reverse++c)) (i6 (d.reverse++c)) (f2 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (d6 c) (land w.s1 (e6 c))=d6 (w::c):=by
   rw[<- Ir];change d6 c|||(w.s1&&&f0 c)=(w.s1&&&f0 c)|||d6 c;exact bh _ _
  change T0 e (c0 (w::c)) (e6 (w::c)) (lor (d6 c) (land w.s1 (e6 c))) (i6 (w::c)) (f2 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Ik (d:W J) (k:ℕ->ℕ->e8->aa):Iz d k=k (c0 d) (d6 d) (f2 (fun _=>AB) (f1 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change T0 c (c0 []) (e6 []) (d6 []) (i6 []) (f2 (fun _=>AB) []) _=_;rw[bV];simp only[AK,f1,f2]
  have e:lor a.s0 (c0 c.reverse)=c0 (a::c):=by
   change lor a.s0 (c0 c.reverse)=lor a.s0 (c0 c);rw[g7,g7,y7]
  have f:lor (d6 c.reverse) (land a.s1 (e6 c.reverse))=d6 (a::c):=by
   rw[<- Ir,I1,M7];change d6 c|||(a.s1&&&f0 c)=(a.s1&&&f0 c)|||d6 c;exact bh _ _
  rw[e,f]
lemma Bw (c:W J) (r:ℕ):(f0 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f0]
 | cons w tl d=>simp[f0,d]
lemma H2 (i:W J) (r:ℕ):(d6 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[d6,ar,aq,BO,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f0 q).testBit r=AC:=by
     rw[Bw,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f0 q).testBit r=AC:=by
     rw[Bw,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w3 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma y8 (c:W J):∀ s d k,w3 c s d k=k (s|||f0 c) (d|||(s&&&f0 c)|||d6 c):=by
 induction c with
 | nil=>intro s d k;simp[w3,f0,d6]
 | cons w e f =>
  intro s d k;change w3 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f0,i2,bg]
  . simp only[f0,d6,i2,i4];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f0 e).testBit r<;>cases (d6 e).testBit r<;>rfl
def Jp (ws:g2) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma eT (c:g2):∀ s d k,Jp c s d k=w3 (m6 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def l4 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z5 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m7 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>z5 d w|||m7 d tl
lemma T9 (c:ℕ) (d e:W J):m7 c (d++e)=m7 c d|||m7 c e:=by
 induction d with
 | nil=>simp[m7]
 | cons w tl f=>simp[m7,f,bg]
lemma Bh (c:ℕ) (l:W J):m7 c l.reverse=m7 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,T9,d];simp[m7,bh]
lemma dT (c:ℕ) (d:W J) (r:ℕ):(m7 c d).testBit r=d.any (fun w=>(z5 c w).testBit r):=by
 induction d with
 | nil=>simp[m7]
 | cons w tl e=>simp[m7,e]
def o8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma U6 (c:ℕ) (e:W J):∀ d k,o8 c e d k=(e.all (l4 c)&&k (d|||m7 c e)):=by
 induction e with
 | nil=>intro d k;simp[o8,m7]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (o8 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (o8 c f (lor d w.a0) k) (o8 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i5,g,all_cons,l4,z5,m7,i2,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def N8 (d:ℕ) (ws:g2) (e:ℕ) (k:ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma eS (c:ℕ) (e:g2):∀ d k,N8 c e d k=o8 c (m6 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (N8 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (N8 c f (lor d w.a0) k) (N8 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def k6 (f:ℕ) (ws:W J):aa:=w3 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma F0 (c:ℕ) (d:W J):k6 c d=(d.all (l4 (c^^^d6 d))&&beq (m7 (c^^^d6 d) d) c):=by unfold k6;rw[y8,U6];simp
def Bl (k h g f:ℕ) (i j:W J) (e:g2):aa :=
 w3 i g 0 fun s1 d1 =>
 w3 j s1 d1 fun g8 d2 =>
 Jp e g8 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    N8 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def z9 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f3 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma S7 (g:ℕ) (f:J) (d e:W J) (c:g2):Bl g f.s0 f.s1 f.a0 d e c=k6 g (f::f3 d e (m6 c)):=by
 unfold Bl;rw[y8,y8,eT,y8,F0]
 have i :
   ((((0|||(f.s1&&&f0 d)|||d6 d) |||
    ((f.s1|||f0 d)&&&f0 e)|||d6 e) |||
    (((f.s1|||f0 d)|||f0 e)&&&f0 (m6 c))|||d6 (m6 c))) =
   d6 (f::f3 d e (m6 c)):=by
  simp only[f3,d6,U7,N1,M7,I1];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f0 d).testBit r<;>cases (d6 d).testBit r <;>
  cases (f0 e).testBit r<;>cases (d6 e).testBit r <;>
  cases (f0 (m6 c)).testBit r<;>cases (d6 (m6 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d6 (f::f3 d e (m6 c)) from congrArg (g^^^·) i];set h:=g^^^d6 (f::f3 d e (m6 c))
 simp only[i5,eS,U6,f3,all_cons,all_append,all_reverse,
  l4,z5,m7,T9,Bh,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Ca (ws:e8) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=e8.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Iv (c:e8):∀ s d k,Ca c s d k=w3 (m3 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def C7 (d:ℕ) (ws:e8) (e:ℕ) (k:ℕ->aa):aa:=e8.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Iu (c:ℕ) (e:e8):∀ d k,C7 c e d k=o8 c (m3 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (C7 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (C7 c f (lor d w.a0) k) (C7 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def H1 (j m k l:ℕ) (e:J) (h i:W J) (f:e8):aa :=
 w3 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w3 i s1 d1 fun g8 d2 =>
 Ca f g8 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      C7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      C7 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      C7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Hs (i:ℕ) (h c:J) (e f:W J) (d:e8):H1 i h.s0 h.s1 h.a0 c e f d=k6 i (h::c::f3 e f (m3 d)):=by
 unfold H1;rw[y8,y8,Iv,y8,F0]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f0 e)|||d6 e) |||
    ((lor h.s1 c.s1|||f0 e)&&&f0 f)|||d6 f) |||
    (((lor h.s1 c.s1|||f0 e)|||f0 f)&&&f0 (m3 d))|||d6 (m3 d))) =
   d6 (h::c::f3 e f (m3 d)):=by
  simp only[f3,d6,f0,U7,N1,M7,I1,i4,i2];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f0 e).testBit r <;>
  cases (d6 e).testBit r<;>cases (f0 f).testBit r<;>cases (d6 f).testBit r <;>
  cases (f0 (m3 d)).testBit r<;>cases (d6 (m3 d)).testBit r<;>rfl
 rw[show xor i _=i^^^d6 (h::c::f3 e f (m3 d)) from congrArg (i^^^·) j];set g:=i^^^d6 (h::c::f3 e f (m3 d))
 simp only[i5,Iu,U6,f3,all_cons,all_append,all_reverse,
  l4,z5,m7,T9,Bh,i2,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def S3 (k h g f:ℕ) (i j:W J) (e:e8):aa :=
 w3 i g 0 fun s1 d1 =>
 w3 j s1 d1 fun g8 d2 =>
 Ca e g8 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   C7 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma R7 (g:ℕ) (f:J) (d e:W J) (c:e8):S3 g f.s0 f.s1 f.a0 d e c=k6 g (f::f3 d e (m3 c)):=by
 unfold S3;rw[y8,y8,Iv,y8,F0]
 have i :
   ((((0|||(f.s1&&&f0 d)|||d6 d) |||
    ((f.s1|||f0 d)&&&f0 e)|||d6 e) |||
    (((f.s1|||f0 d)|||f0 e)&&&f0 (m3 c))|||d6 (m3 c))) =
   d6 (f::f3 d e (m3 c)):=by
  simp only[f3,d6,U7,N1,M7,I1];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f0 d).testBit r<;>cases (d6 d).testBit r <;>
  cases (f0 e).testBit r<;>cases (d6 e).testBit r <;>
  cases (f0 (m3 c)).testBit r<;>cases (d6 (m3 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d6 (f::f3 d e (m3 c)) from congrArg (g^^^·) i];set h:=g^^^d6 (f::f3 d e (m3 c))
 simp only[i5,Iu,U6,f3,all_cons,all_append,all_reverse,
  l4,z5,m7,T9,Bh,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Cp (d:ℕ) (ws:W J)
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
lemma Jb (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Cp c s r q p o=match s.filter (fun w=>!l4 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
 have t:∀ (l:W J) (g:W J) (e h:ℕ),
   (g=[]/\e=0/\h=0 \/
    (∃ d,g=[d]/\e=succ d.tt/\h=0) \/
    (∃ d j,g=[d,j]/\e=succ d.tt/\h=succ j.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun e h=>AA (AA (p (AN e) (AN h)) (q (AN e)) (beq h 0)) r (beq e 0))
    (fun w _ i e h=>AA (AA (AA (AA o (i e (succ w.tt)) (beq h 0)) (i (succ w.tt) 0) (beq e 0)) (i e h) (beq (land c w.a0) 0)) (i e h) (beq (land c w.s0) 0))
    l e h =
   match g++l.filter (fun w=>!l4 c w) with
   | []=>r
   | [d]=>q d.tt
   | [d,j]=>p d.tt j.tt
   | _::_::_::_=>o:=by
  intro l;induction l with
  | nil=>intro g e h f;rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩<;>rfl
  | cons w tl i =>
   intro g e h f;dsimp only;rw[BL];have m:(!l4 c w)=!((beq (land c w.s0) 0)||(beq (land c w.a0) 0)):=rfl;rw[m];cases hs:beq (land c w.s0) 0
   . cases ha:beq (land c w.a0) 0
     . simp only[an,ai,↓reduceIte];rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩
       . exact i [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i5,↓reduceIte] using this
       . simp only[cd,Nat.beq,i5];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Cp;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Jk (d:ℕ) (ws:e8)
  (k0:aa) (k1:ℕ->aa) (k2:ℕ->ℕ->aa) (k3:aa):aa :=
 e8.rec (motive:=fun _=>ℕ->ℕ->aa)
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
lemma It (d:ℕ) (m:e8) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Jk d m j i h g=Cp d (m3 m) j i h g:=by
 have o:∀ (l:e8) (c e:ℕ),
   e8.rec (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ _ _ _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    l c e =
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    (m3 l) c e:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl f=>intro c e;dsimp only[m3];rw[f c (succ w.tt),f (succ w.tt) 0,f c e];rfl
 exact o m 0 0
def G1 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma iQ (z:ℕ) (c:W J):G1 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (G1 z d) AC (beq z x.tt)=_;rw[i5,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w4 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (G1 z ws)) AB (beq z d)) AB (beq z 0)
def n9 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (G1 z ws)) AB (beq z 0)
def o2 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (G1 z ws)) AB (beq z d)
lemma Iy {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w4 c z d=AC:=by
 unfold w4;simp only[i5,iQ]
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
lemma bX {c z:ℕ} {d:W J} (h:w4 c z d=AC):n9 z d=AC:=by unfold w4 at h;unfold n9;simp only[i5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G1 z d<;>simp_all
lemma cG {c z:ℕ} {d:W J} (h:w4 c z d=AC):o2 c z d=AC:=by unfold w4 at h;unfold o2;simp only[i5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G1 z d<;>simp_all
def Dy (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Jx (d:W J):∀ c k,Dy d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Dy d (x::c) k=_;rw[e];simp
def Db (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Jt (d c:W J):∀ k,Db d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Db e c (fun r=>k (x::r))=_;rw[f];rfl
def Ck (l:j6) (d:W J) (k:W J->aa):aa :=
 j6.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Cl (l:g2) (d:W J) (k:W J->aa):aa :=
 g2.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Cf (l:e8) (d:W J) (k:W J->aa):aa :=
 e8.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Jg (l:j6):∀ c k,Ck l c k=k ((N9 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Ck d (w::c) k=_;rw[e];simp[N9]
lemma Jh (l:g2):∀ c k,Cl l c k=k ((m6 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Cl d (w::c) k=_;rw[e];simp[m6]
lemma Jf (l:e8):∀ c k,Cf l c k=k ((m3 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Cf d (w::c) k=_;rw[e];simp[m3]
def t1:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t1 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Bj (c:W J) (h:J):t1 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t1 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def l8 (f e d:W J):W J :=
 match t1 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma eZ (c:W J) (h:J) (e d:W J):l8 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[l8,Bj]
lemma A8 (f e c:W J):AV (l8 f e c) (f3 f e c):=by
 unfold l8 f3;cases f with
 | nil=>simp only[t1,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Bj,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def M6 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Db e initP fun m=>k hasH h m)
lemma Bg (f g:W J) (k:aa->J->W J->aa):M6 f g k=match t1 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c AC x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match t1 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,t1 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t1 i).trans (Bj _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t1,r])
 unfold M6;rw[v];cases t1 f with
 | none=>simp[Jt]
 | some p=>simp[Jt]
def V9 (e f:W J) (d:j6) (k:W J->aa):aa :=
 M6 e f fun hasH h m=>Ck d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z6 (e f:W J) (d:g2) (k:W J->aa):aa :=
 M6 e f fun hasH h m=>Cl d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z4 (e f:W J) (d:e8) (k:W J->aa):aa :=
 M6 e f fun hasH h m=>Cf d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma fS (d e:W J) (c:j6) (k:W J->aa):V9 d e c k=k (l8 d e (N9 c)):=by
 unfold V9 l8;rw[Bg];cases t1 d with
 | none=>simp[Jg]
 | some p=>simp[Jg]
lemma t0 (d e:W J) (c:g2) (k:W J->aa):z6 d e c k=k (l8 d e (m6 c)):=by
 unfold z6 l8;rw[Bg];cases t1 d with
 | none=>simp[Jh]
 | some p=>simp[Jh]
lemma y9 (d e:W J) (c:e8) (k:W J->aa):z4 d e c k=k (l8 d e (m3 c)):=by
 unfold z4 l8;rw[Bg];cases t1 d with
 | none=>simp[Jf]
 | some p=>simp[Jf]
lemma gC {f e:W J} (h:AV f e):f0 f=f0 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f0,g]
 | swap x y l=>simp[f0,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma gB {f e:W J} (h:AV f e):d6 f=d6 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=gC ‹_›;simp[d6,i,g]
 | swap x y l=>simp only[d6,f0];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f0 l).testBit r<;>cases (d6 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma eR (c:ℕ) {g f:W J} (h:AV g f):m7 c g=m7 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[m7,i]
 | swap x y l=>simp[m7,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Iw (c:ℕ) {e d:W J} (h:AV e d):k6 c e=k6 c d:=by
 rw[F0,F0,gB h,eR _ h]
 have f:e.all (l4 (c^^^d6 d))=d.all (l4 (c^^^d6 d)):=by
  cases i:e.all (l4 (c^^^d6 d))<;>cases g:d.all (l4 (c^^^d6 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (l4 (c^^^d6 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (l4 (c^^^d6 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma C4 (f:ℕ) (g:J) (d e c:W J):k6 f (g::l8 d e c)=k6 f (g::f3 d e c) :=
 Iw f (List.Perm.cons g (A8 d e c))
lemma R8 (g:ℕ) (h c:J) (e f d:W J):k6 g (h::c::l8 e f d)=k6 g (h::c::f3 e f d) :=
 Iw g (List.Perm.cons h (List.Perm.cons c (A8 e f d)))
lemma I5 (d:aa) {g f:W J} (h:AV g f):b6 d g=b6 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[o7,i]
 | swap x y l=>simp[o7,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w5 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Jl (c:ℕ) (d:W J):w5 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w5];rfl
  | cons _ _=>simp[w5]
def w6 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B5 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y0 (c:W J):h7 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h7 _+1=_+1;rw[d]
def j3 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j5 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Cq (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c0 l) (c0 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Dy l j fun r =>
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
     (w4 k tt ws))
    (beq (land f d) d))
  (F8 ls a.tt tt)
def t9 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Cq k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev r9:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g2->ℕ->aa
abbrev u0:=J->aa->J->aa->ℕ->ℕ->W J->W J->e8->ℕ->aa
abbrev L5:=J->J->W J->W J->j6->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def A4 (j m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def L8 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def L7 (ls:ℕ) (g m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def D3 (ls:ℕ) (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D1 (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def D2 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D1 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def D4 (f i:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (A4 f i a h g [] e d))
  l2 d p1 p0
def J8 (ls:ℕ) (e h:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (L7 ls e h a i g [] f d) (L8 ls e h a i g [] f d) (ble a.tt ls))
     (A4 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def D5 (ls:ℕ) (i g:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (D2 ls i g a2 h e [] f d) (D3 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def p4 (ls:ℕ) (d e:r9) (l2:g2):aa :=
 AA
  (g2.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (J8 ls d e l2 [] 0 0)
     (AA (D5 ls d e f [a] a.s1 a.s0) AC (A4 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (D4 d e l2 [] 0 0)
  (beq ls 0)
def T1 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j6) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j3 d tt k l h g m a b fun nw =>
     V9 n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n9 tt ws))
  (beq (land f e) e)
def T7 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j6) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j5 d tt l m h g n a b fun nw =>
     V9 o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o2 k tt ws))
  (beq (land f e) e)
def E8 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j6) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (T1 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def A9 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j6) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (T7 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Ak (m:ℕ) (dA dO:L5) (a:J) (zt zl zh:ℕ) (l:W J) (n:j6) (m0:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Dp (n ls:ℕ) (dO:L5) (a:J) (zt zl zh:ℕ) (m:W J) (l:j6) (m0:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
def Cs (n:ℕ) (dO:L5) (a:J) (zt zl zh:ℕ) (m:W J) (l:j6) (m0:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Do (m ls:ℕ) (dA dO:L5) (a:J) (zt zl zh:ℕ) (l:W J) (n:j6) (m0:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
    (AA (Cs m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Dr (g ls:ℕ) (dA dO:L5) (l1:j6) (d:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Do g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Dp g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Dq (g:ℕ) (dA dO:L5) (l1:j6) (d:W J) (p0:ℕ):aa :=
 j6.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Ak g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def E9 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j6):aa :=
 let dA:=T1 e d pz f ws
 let dO:=T7 k e d pz f ws
 AA
  (j6.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (O6 ws fun _ l2 =>
      p4 ls
       (fun a b _ _ m g l n h tt=>E8 i e d pz f ws a b m g l n (j4 (m6 h)) tt)
       (fun a b _ _ m g l n h tt=>A9 k i e d pz f ws a b m g l n (j4 (m6 h)) tt)
       l2)
     (AA (Dr i ls dA dO j [a] a.s0) AC (Ak i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Dq i dA dO o [] 0)
  (beq ls 0)
def V8 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g2) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j3 e tt n u m l x a b fun nw=>z6 v z s fun r=>k nw r)
     (j5 e tt n u m l x a b fun nw=>z6 v z s fun r=>k nw r)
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
def N3 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 p4 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (V8 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (V8 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def R0 (h j:u0) (a:J) (ka:aa) (i:W J) (k:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Gu (ls:ℕ) (j h:u0) (a:J) (ka:aa) (i:W J) (k:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Gt (ls:ℕ) (f j:u0) (a:J) (ka:aa) (i:W J) (k:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Dt (ls:ℕ) (h:u0) (a:J) (ka:aa) (j:W J) (i:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Cu (h:u0) (a:J) (ka:aa) (j:W J) (i:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Ds (ls:ℕ) (j h:u0) (a:J) (ka:aa) (i:W J) (k:e8) (m0:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Cu h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Du (e i:u0) (l1:e8) (g:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (R0 e i a ka h f [] d))
  l1 g p1
def Dv (ls:ℕ) (d g:u0) (l1:e8) (i:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Gt ls d g a ka h f [] e) (Gu ls d g a ka h f [] e) (ble a.tt ls))
     (R0 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Dw (ls:ℕ) (h f:u0) (l1:e8) (i:W J) (p1:ℕ):aa :=
 e8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Ds ls h f a2 ka2 g d [] e) (Dt ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def x7 (ls:ℕ) (d e:u0) (l1:e8):aa :=
 AA
  (e8.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (Dv ls d e l1 [] 0)
     (AA (Dw ls d e f [a] a.s1) AC (R0 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Du d e l1 [] 0)
  (beq ls 0)
def N4 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:e8) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j3 d tt f i h e l a b fun nw=>z4 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n9 tt ws)
def N7 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:e8) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j5 d tt f i h e m a b fun nw=>z4 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o2 l tt ws)
def F3 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e8) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j3 e tt m s h g l a b fun nw=>z4 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n9 tt ws)) (H1 q h g l d n p k)) (z9 q j h l d.s0 d.a0)) (beq (land i f) f)
def F5 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e8) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j5 e tt m t h g l a b fun nw=>z4 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o2 s tt ws)) (H1 q h g l d n p k)) (z9 q j h l d.s0 d.a0)) (beq (land i f) f)
def Bt (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:e8) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j3 e tt i n h g o a b fun nw=>z4 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n9 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Bx (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:e8) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j5 e tt i o h g p a b fun nw=>z4 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o2 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def H6 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e8) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (N4 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def H9 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e8) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (N7 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def T5 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e8) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (F3 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (N4 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def T8 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e8) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (F5 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (N7 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p7 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:e8) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Bt j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (F3 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (F3 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (N4 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p9 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:e8) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Bx j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (F5 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (F5 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (N7 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def O2 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:e8) (tt:ℕ):aa :=
 AA
  (AA (H6 l e d pz h ws a b j f i k g tt)
       (T5 l e d pz h ws a b b j f i k g tt) kb)
  (AA (T5 l e d pz h ws a b a j f i k g tt)
       (p7 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def O5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:e8) (tt:ℕ):aa :=
 AA
  (AA (H9 i m e d pz h ws a b k f j l g tt)
       (T8 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (T8 i m e d pz h ws a b a k f j l g tt)
       (p9 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Bn (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:e8):aa :=
 x7 ls (fun a _ b _=>H6 g e d pz f ws a b)
        (fun a _ b _=>H9 h g e d pz f ws a b) l1
def Cm (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Cv pz e ws fun _ i =>
  x7 ls (O2 g e d pz f ws) (O5 h g e d pz f ws) i
def Cn (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e8) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=H6 l e d pz k ws
 let drO:=H9 m l e d pz k ws
 let doA:=O2 l e d pz k ws
 let doO:=O5 m l e d pz k ws
 x7 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Co (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e8) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=H6 l e d pz k ws
 let drO:=H9 m l e d pz k ws
 let doA:=O2 l e d pz k ws
 let doO:=O5 m l e d pz k ws
 x7 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def J6 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e8):aa :=
 AA
  (Jk (xor i dup) l1d
   (AA (t9 g i e h ls pz AC j ws ws []) AC (Cm g i e d ls pz f ws))
   (fun v1=>AA (t9 g i e h ls pz AC j ws ws []) AC (Cn g i e d ls pz f ws l1d v1))
   (Co g i e d ls pz f ws l1d)
   (Bn g i e d ls pz f ws l1d))
  (AA (t9 g i e h ls pz AC j ws ws []) AC
   (Cv pz e ws fun _ k =>
    x7 ls (p7 i e d pz AC f ws) (p9 g i e d pz AC f ws) k))
  (beq h i)
def Bk (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:e8) (tt:ℕ):aa :=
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
       (j3 e tt l n h f m a b fun nw =>
        z4 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n9 tt ws))
      (S3 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bo (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:e8) (tt:ℕ):aa :=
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
       (j5 e tt l n h f m a b fun nw =>
        z4 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o2 t tt ws))
      (S3 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ci (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j3 g tt w z0 j i p a b fun nw=>z6 n o f fun r=>k nw r)
     (j5 g tt w z0 j i p a b fun nw=>z6 n o f fun r=>k nw r)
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
       (Bl q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p4 ls z2 za l2
def O9 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:e8):aa :=
 AA
  (x7 ls (fun a _ b _=>Bk h e d pz f ws a b)
          (fun a _ b _=>Bo i h e d pz f ws a b) j)
  (O6 ws fun _ l2=>Ci i h e d ls pz f ws l2)
  (beq g h)
def P0 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g2) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j3 g tt h l w p z a b fun nw=>z6 m o f fun r=>k nw r)
      (j5 g tt h l w p z a b fun nw=>z6 m o f fun r=>k nw r)
      v)
    (AA (n9 tt ws) (o2 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (k6 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 p4 ls x z2 l2
def V3 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h7 ws;let d:=succ nk
 AA (AA AB
  (AA
   (O6 ws fun f l2=>AA AB (N3 k j h e d sz ls pz g ws l2) (beq f j))
   (Cy ws fun f l0=>AA AB (E9 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (w5 i ws)
def V7 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h7 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (O6 ws fun d l2=>AA (t9 h k g d ls pz AC i ws ws []) AC (P0 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Iz ws fun d dup l1d=>J6 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Jn ws fun d m=>AA (t9 h k g d ls pz AB i ws ws []) AC (O9 h k g f d ls pz j ws m)) (beq sz e))
  (Cy ws fun d l0=>AA AB (E9 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (w5 l ws)
def x6 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w5 d ws,fun _ _ ws=>w5 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w6 AB d f ws,fun _ _ ws=>w6 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>B5 AB h d f ws,fun _ _ ws=>B5 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(V3 h d i g e (succ (succ k2)) ih0,V7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k7 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (x6 g d e h f k).2 ls pz ws else (x6 g d e h f k).1 ls pz ws
lemma T3 (e d f g c k:ℕ):x6 e d f g c (k+3)=(V3 e d g c (shiftRight c 5) (k+2) (x6 e d f g c (k+2)).1,V7 e d g c (shiftRight c 5) (k+2) (x6 e d f g c (k+2)).1 (x6 e d f g c (k+2)).2):=by rfl
def u9 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g6:=if chkT then (if beq (b6 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k6 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def t5 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g6 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j0 ls a.tt b.tt tt then [] else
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
 let other:=lor pmCut (b6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then u9 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n a.s0 a.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n b.s0 b.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then u9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def C8 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g6
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e0 d b
  let r:=f3 j k g
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  C8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k5 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g6
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e0 d a
  C8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def I7 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g6 :=
 let tt:=xor h a.tt
 if !F8 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w4 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (b6 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w7 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g6
 | [],_,_=>[]
 | a::post,h,d =>
  I7 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w7 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p6 (f g e nk:ℕ) (p:aa×g6):W (aa×g6) :=
 let sz:=h7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (b6 AB p.2.ws) g then
   (k5 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k5 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w7 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma n7 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma n8 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g6->aa):(u9 d e g i h c).any f=if e then (beq (b6 AB c) d&&f ⟨i,h,c⟩) else if g then (k6 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold u9;cases e<;>cases g<;>cases beq (b6 AB c) d<;>cases k6 d c<;>simp
lemma cJ (f a b:J) (d e c:W J):b6 AB (f::a::b::f3 d e c)=lor (c0 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f3,g7,o7,A7,y7,e0,i2];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b6 AB d).testBit r<;>cases (b6 AB e).testBit r<;>cases (b6 AB c).testBit r<;>rfl
lemma cP (f a:J) (d e c:W J):b6 AB (f::a::f3 d e c)=lor (lor (lor (lor (c0 d) (c0 e)) (c0 c)) f.s0) a.s0:=by
 simp only[f3,g7,o7,A7,y7,e0,i2];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b6 AB d).testBit r<;>cases (b6 AB e).testBit r<;>cases (b6 AB c).testBit r<;>rfl
def l6 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g6 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j0 ls a.tt b.tt tt then [] else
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
 let r:=l8 v z p
 let other:=lor pmCut (b6 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then u9 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n a.s0 a.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n b.s0 b.a0)
  then u9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then u9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma bI (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g6->aa):(l6 i j g d f o q p m a b (e0 d a) (e0 d b) (lor (b6 d []) (b6 d e)) [] e c h).any P=(t5 i j g d f o q p m a b (e0 d a) (e0 d b) (lor (b6 d []) (b6 d c)) (f3 [] c e) e h).any P:=by
 have l:lor (lor (b6 d []) (b6 d e)) (b6 d c)=lor (lor (b6 d []) (b6 d c)) (b6 d e):=by
  simp only[x8,i2,Nat.zero_or];exact bh _ _
 have r:l8 [] e c=f3 [] c e:=by simp[l8,f3,t1]
 unfold l6 t5;simp only[l,r,List.isEmpty_nil]
lemma O3 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma bE (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g6->aa):(l6 l s i d j sz m p ws a b (e0 d a) (e0 d b) (lor (b6 d (e++[h])) (b6 d g)) (e++[h]) g f c).any P=(t5 l s i d j sz m p ws b a (e0 d b) (e0 d a) (lor (b6 d (f++[h])) (b6 d g.reverse)) (f3 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (b6 d (e++[h])) (b6 d g)) (b6 d f) =
   lor (lor (b6 d (f++[h])) (b6 d g.reverse)) (b6 d e):=by
  simp only[A7,o7,x8,y7,i2,co];apply au;intro r;simp only[ar];cases (b6 d e).testBit r<;>cases (e0 d h).testBit r<;>cases (b6 d g).testBit r<;>cases (b6 d f).testBit r<;>rfl
 have hr:l8 (e++[h]) g f=f3 (f++[h]) g.reverse e:=by simp[eZ,f3]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j0 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j0 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[O3 c a.tt b.tt];cases h1:j0 m a.tt b.tt _<;>cases h2:j0 m b.tt a.tt _
  . rfl
  . exfalso;rw[C9] at h2;rw[(C9 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[C9] at h1;rw[(C9 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l6 t5;dsimp only;rw[v]
 simp only[y,hr,a1,O3 c a.tt b.tt,t,a0,O3 c a.b b.b,
  O3 c a.lo b.lo,O3 c a.hi b.hi,q]
 cases j0 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then o2 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else n9 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma E7 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BT d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BT d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma u4 {c a b z:ℕ} (h:j0 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (C9 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma J1 {c a b z:ℕ} (h:c < z):j0 c a b z=AC:=(C9 ..).mpr (inr (inr (inr h)))
lemma Jr {c a b z:ℕ} (h:b=c):j0 c a b z=AC:=(C9 ..).mpr (inr (inr (inl h)))
lemma bH (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g6->aa):∀ j g,(C8 q v i d e sz ls pz ws a (e0 d a) l j g (lor (b6 d l) (b6 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(t5 q v i d e sz ls pz ws a b (e0 d a) (e0 d b) (lor (b6 d l) (b6 d (o++g))) (f3 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (b6 d p) (b6 d m)) (e0 d b)=lor (b6 d p) (b6 d (b::m)):=fun p m b=>by
  change (b6 d p|||b6 d m)|||e0 d b=b6 d p|||(e0 d b|||b6 d m);rw[bg,bh (b6 d m) (e0 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[C8,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[C8,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases E7 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma bJ (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g6->aa):∀ l f,(k5 p r j d i sz ls pz ws l f (b6 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(t5 p r j d i sz ls pz ws a b (e0 d a) (e0 d b) (lor (b6 d (m++f)) (b6 d g)) (f3 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (b6 d v) (e0 d x)=b6 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,b6 d f=lor (b6 d f) (b6 d []):=fun f=>by change b6 d f=b6 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k5,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[k5,ap,ae,q,ih (a::f)];rw[h0 f,bH];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases E7 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Hl (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g6->aa):(k5 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f1 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l6 j m i d f y ls z p a b (e0 d a) (e0 d b) (lor (b6 d g) (b6 d e)) g e c s).any P=AC:=by
 have o:=bJ j m i d f y ls z p P p [];simp only[x8,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then t5 j m i d f y ls z p a b (e0 d a) (e0 d b) (lor (b6 d g) (b6 d e)) (f3 g e c) c s
   else l6 j m i d f y ls z p a b (e0 d a) (e0 d b) (lor (b6 d g) (b6 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases E7 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,bI] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,bE,AO] using r
 cases p with
 | nil=>simp only[f1];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f1];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma W6 (x:J) (c:W J):lor (e6 c) x.s1=e6 (x::c):=bh _ _
lemma G0 (x:J) (c:W J):lor (c0 c) x.s0=c0 (x::c):=bh _ _
lemma z7 (p m:W J) (x:J):lor (lor (e6 p) (e6 m)) x.s1=lor (e6 p) (e6 (x::m)):=by change (e6 p|||e6 m)|||x.s1=e6 p|||(x.s1|||e6 m);rw[bg,bh (e6 m) x.s1]
lemma q2 (p m:W J) (x:J):lor (lor (c0 p) (c0 m)) x.s0=lor (c0 p) (c0 (x::m)):=by change (c0 p|||c0 m)|||x.s0=c0 p|||(x.s0|||c0 m);rw[bg,bh (c0 m) x.s0]
lemma W5 (p:W J):e6 p=lor (e6 p) (e6 []):=by change e6 p=e6 p|||0;simp
lemma F9 (p:W J):c0 p=lor (c0 p) (c0 []):=by change c0 p=c0 p|||0;simp
lemma jN (a:J):a.s1=e6 [a]:=by change a.s1=a.s1|||0;simp
lemma Nm (a:J):a.s0=c0 [a]:=by change a.s0=a.s0|||0;simp
lemma F7 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma B3 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma z3 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma I8 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Hw (o:ℕ) (k2:W J) (y v:r9):let S1 p m:=lor (e6 p) (e6 m)
  let S0 p m:=lor (c0 p) (c0 m)
  let Hit a b e c d :=
   (j0 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e6 d) (S0 e c) (c0 d) e c (d7 d) (land a.tt b.tt)=AC) \/
   (j0 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e6 d) (S0 e c) (c0 d) e c (d7 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p4 o y v (d7 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p4 o y v (d7 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases E7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases E7 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (A4 y v a e (d7 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[A4,d7,d2]
  | cons b d ih =>
   intro c o0;unfold A4 at ih ⊢;dsimp only[d7];rw[f9,f9,ae,ae,s];dsimp only[S1,S0];rw[z7,q2,ih (b::c) o0];have hp:∀ t,j0 o a.tt b.tt t=AC:=fun t=>(C9 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (L8 o y v a e (d7 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[L8,d7,d2]
  | cons b d ih =>
   intro c g l e1;unfold L8 at ih ⊢;dsimp only[d7];rw[f9,ae,s];dsimp only[S1,S0];rw[z7,q2,ih (b::c) g l e1];apply or_congr_left;simp only[i5,O1,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Jr (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,J1 (F7 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (H4 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (H4 a.tt b.tt) e1))
       . exact absurd (u4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (L7 o y v a e (d7 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[L7,d7,d2]
  | cons b d ih =>
   intro c g l e3;unfold L7 at ih ⊢;dsimp only[d7];rw[f9,f9,ae,ae,s];dsimp only[S1,S0];rw[z7,q2,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j0 o a.tt b.tt (lor a.tt b.tt)=AC:=J1 (lt_of_lt_of_le e3 (U1 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i5];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Jr (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,J1 (F7 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u4 i g l e2) (Nat.not_lt.mpr (le_trans (Bd a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (D3 o v a e (d7 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D3 o v a e (d7 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D3;simp only[d7];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (i6 d))) o
     . simp only[c3,f9,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i5] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨J1 (F7 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[z7,q2] at h2;exact inr (ih1 h2)
     . simp only[c3,i5,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (u4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (H4 a.tt c2.tt) e1))
      . exact u4 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (i6 d))) o=AB:=B3 (lt_of_lt_of_le m0 (dN (ws:=b::d) b2));simp only[c3,f9,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (u4 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (H4 a.tt b.tt) e1))
       . simp only[B3 (u4 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[z7,q2];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (D1 v a e (d7 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e6 d) (S0 e (m1++c)) (c0 d) e (m1++c) (d7 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[D1,d7,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold D1 at ih ⊢;dsimp only[d7];rw[f9,ae];dsimp only[S1,S0];rw[z7,q2,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases E7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (D2 o y v a e (d7 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->D2 o y v a e (d7 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j0 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>J1 (lt_of_lt_of_le e3 (U1 a.tt x.tt));unfold D2;simp only[d7];constructor
   . intro h;cases c3:ble (lor b.tt (i6 d)) o
     . simp only[c3,f9,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i5] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨J1 (F7 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[z7,q2] at h3;exact inr (ih1 h3)
     . simp only[c3,f9,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[z7,q2] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (i6 d)) o
     . simp only[f9,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i5];have s1:=u4 i g l (b1 b (by simp));simp only[B3 (lt_of_lt_of_le s1 (Bd a.tt b.tt)),B3 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[z7,q2];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Is (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e6 j) (S0 e (m1++c)) (c0 j) e (m1++c) (d7 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (u4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Bd a.tt c2.tt) hble_b'))
        . exact h2
       simp only[f9,ae];rcases E7 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[z7,q2];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(D4 y v (d7 f) r (e6 r) (c0 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[D4,d7,d1]
  | cons a a1 ih=>intro r o0;unfold D4 at ih ⊢;dsimp only[d7];rw[f9,ae,b0,W6,G0,ih (a::r) o0,W5 r,F9 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(J8 o y v (d7 f) r (e6 r) (c0 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[J8,d7,d1]
  | cons a a1 ih =>
   intro r g;unfold J8 at ih ⊢;dsimp only[d7];rw[f9,ae,b0,W6,G0,ih (a::r) g,W5 r,F9 r,i5];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (F7 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (D5 o y v (d7 f) r (e6 r) (c0 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->D5 o y v (d7 f) r (e6 r) (c0 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D5;simp only[d7];constructor
   . intro h;cases c3:ble (lor a2.tt (i6 a0)) o
     . simp only[c3,f9,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[W5 r,F9 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (F7 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[W6,G0] at h2;exact inr (ih1 h2)
     . simp only[c3,i5,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (i6 a0)) o=AB:=by
      apply B3;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (u4 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (H4 r1.tt c2.tt) (Is (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (u4 i g (b1 r1 k0) (b1 c2 k3)) (dP (ws:=a2::a0) k0 k3)
     simp only[c3,f9,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g8 | s0
     . left;rw[W5 r,F9 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (F7 q)).2 (fun z hz=>b1 z (by simp[hz])) g8
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g8
     . right;rw[W6,G0];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p4;rw[i5];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[d7];rw[i5];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[f9,ae,<- r0,b0,jN,Nm];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma dG (p:J->aa) (r:ℕ) (h j:u0) (l o:r9) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e6 g) c e (f2 p g) tt=l a b f (e6 g) (lor (c0 c) (c0 e)) (c0 g) c e (d7 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e6 g) c e (f2 p g) tt=o a b f (e6 g) (lor (c0 c) (c0 e)) (c0 g) c e (d7 g) tt) (ws:W J):x7 r h j (f2 p ws)=p4 r l o (d7 ws):=by
 have t:∀ a c d e f,R0 h j a (p a) c (f2 p d) e f=A4 l o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[R0,A4,f2,d7] at m ⊢;rw[hA,hO,q2,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Gu r h j a (p a) c (f2 p d) e f=L8 r l o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Gu,L8,f2,d7] at m ⊢;rw[hA,hO,q2,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Gt r h j a (p a) c (f2 p d) e f=L7 r l o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Gt,L7,f2,d7] at m ⊢;rw[hA,hO,q2,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Dt r j a (p a) c (f2 p d) e f=D3 r o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Dt,D3,f2,d7] at m ⊢;rw[hO,q2,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Cu j a (p a) c (f2 p d) e f=D1 o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Cu,D1,f2,d7] at m ⊢;rw[hO,q2,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Ds r h j a (p a) c (f2 p d) e f=D2 r l o a c (d7 d) e f (lor (c0 c) (c0 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ds,D2,f2,d7] at m ⊢;rw[hA,hO,q2,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Du h j (f2 p d) c i=D4 l o (d7 d) c i (c0 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Du,D4,f2,d7] at m ⊢;rw[G0,m,F9 c,t]
 have y:∀ d c i,Dv r h j (f2 p d) c i=J8 r l o (d7 d) c i (c0 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Dv,J8,f2,d7] at m ⊢;rw[G0,m,F9 c,b1,b0,t]
 have v:∀ d c i,Dw r h j (f2 p d) c i=D5 r l o (d7 d) c i (c0 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Dw,D5,f2,d7] at m ⊢;rw[G0,m,F9 c,a1,a0]
 unfold x7 p4;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f2,d7] at hg ⊢;rw[Nm a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Hk (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):E9 r m i d t pz k s (j4 (f1 s))=p4 t (fun a b _ _ f o c g h tt=>E8 m i d pz k s a b f o c g (j4 (m6 h)) tt) (fun a b _ _ f o c g h tt=>A9 r m i d pz k s a b f o c g (j4 (m6 h)) tt) (d7 (f1 s)):=by
 let dA:=T1 i d pz k s;let z:=T7 r i d pz k s;let fA:r9:=fun a b _ _ f o c g h tt=>E8 m i d pz k s a b f o c g (j4 (m6 h)) tt;let v:r9:=fun a b _ _ f o c g h tt=>A9 r m i d pz k s a b f o c g (j4 (m6 h)) tt
 have hF:∀ a c e g j f,Ak m dA z a a.tt a.lo a.hi c (j4 e) g f=A4 fA v a c (d7 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ak,A4,j4,d7] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,E8,A9];rw[j7]
 have c2:∀ a c e g j f,Dp m t z a a.tt a.lo a.hi c (j4 e) g f=D3 t v a c (d7 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Dp,D3,j4,d7] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A9];rw[j7]
 have a0:∀ a c e g j f,Cs m z a a.tt a.lo a.hi c (j4 e) g f=D1 v a c (d7 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Cs,D1,j4,d7] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A9];rw[j7]
 have c3:∀ a c e g j f,Do m t dA z a a.tt a.lo a.hi c (j4 e) g f=D2 t fA v a c (d7 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Do,D2,j4,d7] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,E8,A9];rw[j7]
 have c1:∀ e c p l,Dq m dA z (j4 e) c l=D4 fA v (d7 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[Dq,D4,j4,d7] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Dr m t dA z (j4 e) c l=D5 t fA v (d7 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Dr,D5,j4,d7] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change E9 r m i d t pz k s (j4 (f1 s))=p4 t fA v (d7 (f1 s));unfold E9;cases h0:beq t 0
 . cases b1:f1 s with
   | nil=>unfold p4;simp only[h0,j4,d7]
   | cons a y =>
    dsimp only[j4];cases b2:beq a.tt t
    . rw[F6,b1]
    . unfold p4;simp only[h0,d7,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p4;simp only[h0];exact c1 (f1 s) [] 0 0
lemma H3 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:r9) (v:∀ a b e f c,f1 o=e.reverse++a::(f.reverse++b::c)->j0 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e6 e) (e6 f)) (e6 c) (lor (c0 e) (c0 f)) (c0 c) e f (d7 c) (land a.tt b.tt)=AC->(l6 m p i d g y q z o a b (e0 d a) (e0 d b) (lor (b6 d e) (b6 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f1 o=e.reverse++a::(f.reverse++b::c)->j0 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e6 e) (e6 f)) (e6 c) (lor (c0 e) (c0 f)) (c0 c) e f (d7 c) (lor a.tt b.tt)=AC->(l6 m p i d g y q z o a b (e0 d a) (e0 d b) (lor (b6 d e) (b6 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):p4 q j l (d7 (f1 o))=AC->(k5 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Hw q (f1 o) j l).1 h;rw[Hl];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma H0 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:r9) (v:∀ a b e f c,f1 p=e.reverse++a::(f.reverse++b::c)->(l6 o q h d g y r z p a b (e0 d a) (e0 d b) (lor (b6 d e) (b6 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j0 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e6 e) (e6 f)) (e6 c) (lor (c0 e) (c0 f)) (c0 c) e f (d7 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f1 p=e.reverse++a::(f.reverse++b::c)->(l6 o q h d g y r z p a b (e0 d a) (e0 d b) (lor (b6 d e) (b6 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j0 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e6 e) (e6 f)) (e6 c) (lor (c0 e) (c0 f)) (c0 c) e f (d7 c) (lor a.tt b.tt)=AC):(k5 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->p4 r i m (d7 (f1 p))=AC:=by
 intro l;rw[Hl] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Hw r (f1 p) i m).2 (((I2 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma T4 (g:J->aa) (o:ℕ) (c f:u0) (l:W J):x7 o c f (f2 g l)=p4 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f2 g (m6 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f2 g (m6 e)) m) (d7 l) :=
 dG g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[j7]) (fun _ _ _ _ _ _ _=>by simp only[j7]) l
lemma T2 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then A9 l h d (shiftRight d 5) q k p a b g (c0 e) m o (j4 e) (lor a.tt b.tt) else E8 h d (shiftRight d 5) q k p a b g (c0 e) m o (j4 e) (land a.tt b.tt)) (j0 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l6 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=B3 (by omega);have i:ble (succ (succ c)) c=AB:=B3 (by omega)
 cases f<;>(
  unfold E8 T1 A9 T7 j3 j5 l6;simp only[i5,fS,dM,g7,ak,ad,↓reduceIte];first
  | (cases j0 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b6 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases n9 (land a.tt b.tt) p<;>simp[j,i,n8])
  | (cases j0 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b6 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases o2 l (lor a.tt b.tt) p<;>simp[j,i,n8]))
lemma In (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):E9 e f d (shiftRight d 5) r q k o (j4 (f1 o))=AC->(k5 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Hk] at h;refine H3 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[j7] at p
 all_goals first
  | (have g:=T2 e f d c r q k o AB a b (lor (c0 i) (c0 j)) i j l;simp only[ad,↓reduceIte,e0,g7] at g ⊢;rw[<- g];exact g3 m p)
  | (have g:=T2 e f d c r q k o AC a b (lor (c0 i) (c0 j)) i j l;simp only[↓reduceIte,e0,g7] at g ⊢;rw[<- g];exact g3 m p)
lemma Hx (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(k5 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->E9 e f d (shiftRight d 5) q p k j (j4 (f1 j))=AC:=by
 intro m;rw[Hk];refine H0 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=T2 e f d c q p k j AB a b (lor (c0 h) (c0 i)) h i l;simp only[ad,↓reduceIte,e0,g7] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f4 o;exact ⟨r,by simpa only[j7,g7] using v⟩)
  | (have g:=T2 e f d c q p k j AC a b (lor (c0 h) (c0 i)) h i l;simp only[↓reduceIte,e0,g7] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f4 o;exact ⟨r,by simpa only[j7,g7] using v⟩)
lemma T6 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (V8 i a0 d (shiftRight d 5) e p r k ws f a b y (c0 g) t z (d7 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j0 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l6 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=I8 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold V8 j3 j5 l6
 simp only[i5,O1,t0,j7,g7,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j0 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n9 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j0 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o2 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,n7,n8];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma dW (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):N3 e f d (shiftRight d 5) c p r q k o (d7 (f1 o))=AC->(k5 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold N3 at h;refine H3 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=T6 e f d c p r q k o t AB a b (lor (c0 i) (c0 j)) i j l;simp only[ad,↓reduceIte,e0,g7] at g ⊢;rw[<- g];exact g3 m v)
  | (have g:=T6 e f d c p r q k o t AC a b (lor (c0 i) (c0 j)) i j l;simp only[↓reduceIte,e0,g7] at g ⊢;rw[<- g];exact g3 m v)
lemma cD (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(k5 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->N3 e f d (shiftRight d 5) c o r q k j (d7 (f1 j))=AC:=by
 intro m;unfold N3;refine H0 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=T6 e f d c o r q k j t AB a b (lor (c0 h) (c0 i)) h i l;simp only[ad,↓reduceIte,e0,g7] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f4 p;exact ⟨v,by simpa only[g7] using z⟩)
  | (have g:=T6 e f d c o r q k j t AC a b (lor (c0 h) (c0 i)) h i l;simp only[↓reduceIte,e0,g7] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f4 p;exact ⟨v,by simpa only[g7] using z⟩)
lemma Br (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,t9 l o g i ls pz c f z m e=AC->(w7 l o g d y ls pz z m e (c0 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (t9 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[f9,ae] at h;simp only[w7,ap,ae];rcases h with j | h2
  . left;unfold I7;simp only[Cq,Jx,g7] at j;obtain ⟨_,j⟩:=f4 j;obtain ⟨hp,j⟩:=f4 j;obtain ⟨hg,j⟩:=f4 j;obtain ⟨hf,j⟩:=f4 j;rw[f9,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,n7,List.any_cons,any_nil,bl,q,aj,<- a2,g7,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f4 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f4 p;obtain ⟨t,p⟩:=f4 p;obtain ⟨a1,p⟩:=f4 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c0 (a::e)=lor (c0 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma E3 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:e8) (o:ℕ):H6 h d c l k m a b g e i j f o=p7 h d c l AB k m a AB b AB g e i j f o:=by
 unfold H6 p7;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i5]
lemma E4 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:e8) (p:ℕ):H9 g i d c m k o a b h e j l f p=p9 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold H9 p9;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i5]
lemma I3 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:e8) (p:ℕ):O2 j d c q k o a m b l h e g i f p=p7 j d c q AB k o a m b l h e g i f p:=by
 unfold O2;cases m<;>cases l
 . exact E3 ..
 . simp[T5,p7,i5]
 . simp[T5,p7,i5]
 . rfl
lemma I6 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:e8) (q:ℕ):O5 g l d c r k p a o b m i e h j f q=p9 g l d c r AB k p a o b m i e h j f q:=by
 unfold O5;cases o<;>cases m
 . exact E4 ..
 . simp[T8,p9,i5]
 . simp[T8,p9,i5]
 . rfl
lemma Av {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:e8} {q:ℕ}:p7 l d c o m k p a AB b AB i e g j f q=AC->p7 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p7;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i5]<;>tauto
lemma Ax {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:e8} {r:ℕ}:p9 g m d c p o k q a AB b AB j e i l f r=AC->p9 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold p9;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i5]<;>tauto
abbrev e9 (guard:ℕ) (isOr:aa) (a b:J):J :=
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
abbrev F4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 y6 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (y6 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    y6 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    y6 (xor zlo zhi) fun zs1 =>
    y6 (lor (lor (lor (e6 pre) (e6 mid)) (e6 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (y6 (land zlo zs1) fun zs0=>y6 (xor zs1 zs0) fun za0=>AA (j3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z6 pre mid (d7 post) fun r=>k nw r) (j5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z6 pre mid (d7 post) fun r=>k nw r) isOr) (AA (n9 tt ws) (o2 cell tt ws) isOr)
     AA (AA (AA (y6 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (k6 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (y6 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (y6 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Ht (f a b:J) (d e c:W J):b6 AB (AA (f::b::a::l8 d e c) (f::a::b::l8 d e c) d.isEmpty)=lor (c0 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::l8 d e c) (f::a::b::l8 d e c) d.isEmpty)
   (f::a::b::f3 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A8 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A8 d e c)))
 rw[I5 AB g];exact cJ f a b d e c
lemma C2 (f a:J) (d e c:W J):b6 AB (f::a::l8 d e c)=lor (lor (lor (lor (c0 d) (c0 e)) (c0 c)) f.s0) a.s0:=by rw[I5 AB (List.Perm.cons f (List.Perm.cons a (A8 d e c)))];exact cP f a d e c
lemma S4 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l6 g t c d f y p o j a b (e0 d a) (e0 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j0 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then o2 g (lor a.tt b.tt) j else n9 (land a.tt b.tt) j)=AC:=by
 unfold l6 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j0 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n9 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j0 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o2 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma R6 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j0 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\F4 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(l6 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e6 b0) (e6 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=I8 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=z3 (by omega);have y:beq (succ sz) c=AB:=z3 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[F4,ad,↓reduceIte] at d h;rw[j2] at h;obtain ⟨q,h⟩:=f4 h;rw[j2,j2,j2,j2,f9,f9,f9,ae,ae,ae] at h;unfold l6;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,j8];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f4 h1;obtain ⟨j,h1⟩:=f4 h1;simp only[j8] at f;rw[j2,j2] at h1
      (first | unfold j3 at h1 | unfold j5 at h1);simp only[t0,j7] at h1
      simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f4 m;simp only[j8] at f;rw[j2] at m;obtain ⟨p,m⟩:=f4 m;obtain ⟨j,m⟩:=f4 m;rw[j2,j2] at m;(first | unfold j3 at m | unfold j5 at m);simp only[t0,j7] at m;simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f4 l;simp only[j8] at f;rw[j2] at l;obtain ⟨o,l⟩:=f4 l;obtain ⟨j,l⟩:=f4 l;rw[j2,j2] at l;(first | unfold j3 at l | unfold j5 at l);simp only[t0,j7] at l;simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j2] at g;obtain ⟨i,g⟩:=f4 g;obtain ⟨j,g⟩:=f4 g;rw[j2,j2] at g
      (first | unfold j3 at g | unfold j5 at g);simp only[t0,j7] at g
      simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f4 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=S4 (by simpa only[e0] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l6 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,j8,ap,n7,n8,ae] at h;refine ⟨d,?_⟩;simp only[F4,ad,↓reduceIte];rw[j2];apply g3 q;rw[j2,j2,j2,j2,f9,f9,f9,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- j8] at f;apply g3 f;apply g3 j;rw[j2,j2];(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- j8] at f;apply g3 f;rw[j2];apply g3 p;apply g3 j;rw[j2,j2];(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- j8] at f;apply g3 f;rw[j2];apply g3 o;apply g3 j;rw[j2,j2];(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j2];apply g3 i;apply g3 j;rw[j2,j2];(first | unfold j3 | unfold j5);simp only[t0,j7]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g3 b2 hn)
lemma gG (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):J6 p j c (shiftRight c 5) (c0 m) (d6 m) ls pz a1 i m (f2 (fun _=>AB) (f1 m))=AC->(k5 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/t9 p j c (c0 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=I8 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=z3 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=z3 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f1 m=f.reverse++a::(g.reverse++b::e) ->
   j0 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then p9 p j c (shiftRight c 5) pz (beq (c0 m) j) i m a (ck a) b (ck b) (lor (e6 f) (e6 g)) (e6 e) f g (f2 o e) (lor a.tt b.tt)
    else p7 j c (shiftRight c 5) pz (beq (c0 m) j) i m a (ck a) b (ck b) (lor (e6 f) (e6 g)) (e6 e) f g (f2 o e) (land a.tt b.tt))=AC ->
   (l6 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e6 f) (e6 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,H1 j (e9 c l a b).s0 (e9 c l a b).s1 (e9 c l a b).a0 kw f g (f2 o e)=k6 j (e9 c l a b::kw::l8 f g e):=fun kw=>by
   rw[Hs,o5,<- R8]
  have d1:b6 AB (AA (e9 c l a b::b::a::l8 f g e) (e9 c l a b::a::b::l8 f g e) f.isEmpty)=lor (c0 (f1 m)) (e9 c l a b).s0:=by
   rw[Ht,<- a2]
  cases l<;>(
   simp only[p7,p9,ad,↓reduceIte] at c3 h;simp only[e9,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f4 h;rw[f9,f9,f9,ae,ae,ae] at h;unfold l6;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,j8];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f4 h1;(first | unfold N4 at h1 | unfold N7 at h1);obtain ⟨hf,h1⟩:=f4 h1;simp only[j8] at q
     (first | unfold j3 at h1 | unfold j5 at h1);simp only[y9,o5] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f4 v;obtain ⟨q,v⟩:=f4 v;simp only[j8] at q;(first | unfold F3 at v | unfold F5 at v);obtain ⟨l1,v⟩:=f4 v;obtain ⟨b0,v⟩:=f4 v;simp only[j8] at b0;obtain ⟨c1,v⟩:=f4 v;obtain ⟨hf,v⟩:=f4 v
     (first | unfold j3 at v | unfold j5 at v);simp only[y9,o5] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f4 t;obtain ⟨q,t⟩:=f4 t;simp only[j8] at q;(first | unfold F3 at t | unfold F5 at t);obtain ⟨l0,t⟩:=f4 t;obtain ⟨b0,t⟩:=f4 t;simp only[j8] at b0;obtain ⟨c1,t⟩:=f4 t;obtain ⟨hf,t⟩:=f4 t
     (first | unfold j3 at t | unfold j5 at t);simp only[y9,o5] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f4 h4;have e1:c0 (f1 m)=j:=by rw[E6];exact beq_eq.mp k3
     (first | unfold Bt at h4 | unfold Bx at h4);obtain ⟨d2,h4⟩:=f4 h4;obtain ⟨k2,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j3 at h4 | unfold j5 at h4);simp only[y9,o5] at h4;simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:u0),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p7 j c (shiftRight c 5) pz (beq (c0 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->p9 p j c (shiftRight c 5) pz (beq (c0 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   x7 ls fA fO (f2 o (f1 m))=AC->(k5 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[T4] at c2
  exact H3 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e0,j8] using b1 o AB a b f g e a2 hp (by simpa only[j7,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e0,j8] using b1 o AC a b f g e a2 hp (by simpa only[j7,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold J6;cases r:beq (c0 m) j
 . rw[It,o5,Jb];cases (f1 m).filter (fun w=>!l4 (xor j (d6 m)) w) with
   | nil =>
    rw[f9,ae];rintro (q | hu)
    . left;unfold Cm at q;rw[V0] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,I3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,I6];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[f9,ae];rintro (q | hu)
     . left;unfold Cn at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[I3] at h;exact h) | (rw[E3] at h;exact Av h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[I6] at h;exact h) | (rw[E4] at h;exact Ax h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Co at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[I3] at h;exact h) | (rw[E3] at h;exact Av h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[I6] at h;exact h) | (rw[E4] at h;exact Ax h)) q
     | cons _ _=>intro q;left;unfold Bn at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E3] at h;exact Av h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E4] at h;exact Ax h) q
 . rw[f9,ae];rintro (q | hu)
   . left;rw[V0] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma gF (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):O9 o i d (shiftRight d 5) (c0 ws) ls pz k ws (f2 (fun _=>AB) (f1 ws))=AC->(k5 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=I8 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=B3 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=z3 (by omega);unfold O9;cases beq (c0 ws) i
 . intro a2;rw[T4] at a2;refine H3 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Bk,Bo] at h;simp only[j7] at h;obtain ⟨hb,h⟩:=f4 h;obtain ⟨b0,h⟩:=f4 h;obtain ⟨j,h⟩:=f4 h;obtain ⟨l,h⟩:=f4 h;obtain ⟨hf,h⟩:=f4 h;simp only[j8] at hb j;rw[f9] at j;(first | unfold j3 at h | unfold j5 at h);simp only[y9,o5] at h;unfold l6;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,n7,n8,ae,bl,e0];first
    | (have r:=R7 i (e9 d AB a b) f g (f2 (fun _=>AB) e);simp only[o5,<- C4,e9,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=R7 i (e9 d AC a b) f g (f2 (fun _=>AB) e);simp only[o5,<- C4,e9,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[F6];unfold Ci;refine H3 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f4 h;rw[f9,ae] at h;unfold l6;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e0];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f4 p;simp only[j8] at hb;obtain ⟨j,p⟩:=f4 p;simp only[j8] at j;obtain ⟨l,p⟩:=f4 p;obtain ⟨hf,p⟩:=f4 p
      (first | unfold j3 at p | unfold j5 at p);simp only[t0,j7] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
      | (have r:=S7 i (e9 d AB a b) f g (d7 e);simp only[j7,<- C4,e9,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=S7 i (e9 d AC a b) f g (d7 e);simp only[j7,<- C4,e9,↓reduceIte] at r;rw[r] at l)
      rw[f9] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[f9,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f4 h2;obtain ⟨b2,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2
        (first | unfold j3 at h2 | unfold j5 at h2);simp only[t0,j7] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
        | (have t:=(C2 (e9 d AB a b) a f g e).symm;simp only[e9,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C2 (e9 d AC a b) a f g e).symm;simp only[e9,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f4 h3;obtain ⟨b1,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3
        (first | unfold j3 at h3 | unfold j5 at h3);simp only[t0,j7] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
        | (have t:=(C2 (e9 d AB a b) b f g e).symm;simp only[e9,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C2 (e9 d AC a b) b f g e).symm;simp only[e9,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma gH (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):P0 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (d7 (f1 j))=AC->(k5 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold P0
 exact H3 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e0,j8] using (R6 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[F4,j2,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e0,j8] using (R6 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[F4,j2,↓reduceIte] using h⟩)
lemma fT (e i r g d f:ℕ) (p:aa×g6):k7 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(w5 i p.2.ws||(p6 e g d (succ (succ f)) p).any (fun q=>k7 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold k7 p6;simp only[z,ad,↓reduceIte,ai,al,T3];unfold V3;simp only[f9,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f4 c;cases s:beq (h7 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[F6,g7] at c;obtain ⟨o,c⟩:=f4 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h7 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h7 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact dW e g d (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[V6,g7] at c;obtain ⟨o,c⟩:=f4 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact In e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold k7 p6;simp only[z,↓reduceIte,ah,an,T3];unfold V7;simp only[f9,V6,F6,Ja,Ik,g7,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f4 c;have a0:h7 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h7 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h7 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h7 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h7 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h7 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h7 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h7 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact gH e g d (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Br e g d (b6 AB p.2.ws) (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h7 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases gG e g d (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g7] using c) with hb | y
           . exact inl hb
           . exact inr (Br e g d (b6 AB p.2.ws) (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g7] using y))
       . rw[m] at c;rw[ae] at c;have a2:h7 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact gF e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g7] using hb)
         . right
           have c1:AB=ble (succ (h7 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h7 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Br e g d (b6 AB p.2.ws) (succ (succ (succ f))) (h7 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f4 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact In e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma Ay (e c f g d m:ℕ) (o:W (aa×g6)) (j:o.all (fun p=>!w5 c p.2.ws)=AC) (i:(o.flatMap (p6 e g d (succ (succ m)))).all (fun q=>!k7 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!k7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:w5 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:k7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=fT e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (p6 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma M2 (f c e g d l:ℕ) (j:W g6) (i:j.all (fun s=>!w5 c s.ws)=AC) (h:(j.flatMap (fun s=>p6 f g d (succ (succ l)) (AC,s))).all (fun q=>!k7 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!k7 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=Ay f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g1 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def z8 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g1 l)) d) d&&beq (b6 (!beq l.length (k+1)) l) f&&(if beq l.length k then k6 f l else AC)
end FastEval
section Soundness
def O0 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d0 x l<=1/\(d0 x l=1->P l)
structure e7 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t7 pairs w.tt
 hhi:w.hi=t6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o6 lanes.length^^^w.c
lemma p3 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e7 M d c w):O0 w.c c.length (fun l=>g9 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ u5 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,v8];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Cj p n;refine ⟨m,fun g=>(A6 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e7 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n6 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e7 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma w9 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e7 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,u7,u6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma eO {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e7 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma hP {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e7 M d c a) (f:e7 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e7 M d c ⟨y,o,v,t,m,z,s,r,q,o6 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[C5,e.sub,f.sub]
 . rw[e.hlo,f.hlo,hH]
 . rw[e.hhi,f.hhi,gQ]
 . refine ⟨u5 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Cj u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[C5];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v6 e.hb.1,fun l g=>?_⟩;rw[x0];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=V5 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[C5,uP (j i).1,vP (j i).2,cg]
lemma iR {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e7 M d c a) (f:e7 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e7 M d c ⟨y,o,v,t,m,z,s,r,q,o6 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[F1,e.sub,f.sub]
 . rw[e.hlo,f.hlo,iP]
 . rw[e.hhi,f.hhi,hU]
 . refine ⟨v6 e.ha.1,fun l g=>?_⟩;rw[x0];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=V5 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F1,uP (j i).1,vP (j i).2];rfl
 . refine ⟨u5 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Cj u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F1];rcases j i with h | h
   . rw[uP h,bh,M9 (by rw[bi,cg])]
   . rw[vP h,M9 (by rw[bi,cg])]
lemma hQ {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e7 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e7 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,hI (fun o h=>(j o h).1)]
 . rw[e.hhi,gR (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,u7,u6];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[N0 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[N0 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma fH {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e7 M j c a) (q:e7 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d0 r l) (a0:∀ l < c.length,d0 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e7 M j c w->∀ l < c.length,¬(d0 w.a l=1/\d0 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Az c.length r (a.c&&&b.c) o (v6 (p3 i).1) (fun l e=>by
  rw[x0];have h0:=a0 l e;have h1:=((p3 i).2 l e).1;have h2:=((p3 q).2 l e).1;have h3:=(V5 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d0 d l<=1/\d0 d l+d0 (a.c&&&b.c) l=d0 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n1 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n1 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact cX c.length _ _ t.1 s.1 (fun l e=>by
   change d0 (r - d) l=d0 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d0 a.nc l=1^^^(d0 a.a l|||d0 a.b l)/\d0 b.nc l=1^^^(d0 b.a l|||d0 b.b l) /\
   d0 a.c l=d0 a.a l|||d0 a.b l/\d0 b.c l=d0 b.a l|||d0 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,By,Aw _ _ e,v8],
   by rw[q.hnc,q.hc,By,Aw _ _ e,v8],
   by rw[i.hc,v8],by rw[q.hc,v8]⟩
 cases m<;>simp only[↓reduceIte,ad,i4,i2]
 . exact b0 _ _ (u5 (v6 i.ha.1) (v6 q.ha.1))
    (u5 (u5 i.ha.1 q.ha.1) (v6 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v8,x0,e1,e2,e3,e4] using eQ (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (u5 (v6 i.hb.1) (v6 q.hb.1))
    (u5 (v6 i.ha.1) (u5 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v8,x0,e1,e2,e3,e4] using fC (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma cE {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e7 M d c a) (g:e7 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d0 (a.c&&&b.c) l<=d0 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,x0,v8]
 . exact cW o m j i
 . exact dK o m j i
lemma gM (M p q a b z:ℕ) (c:z ∈ f5 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f5,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma hM (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g5 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g5,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma I9 (M p q a b z:ℕ) (c:z ∈ f5 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f5,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fZ (M p q a b z:ℕ) (c:z ∈ f5 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f5,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma M4 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e7 M c g w) (h:i8 (f5 M) (g5 M) e nu s (m.map J.tt).toFinset):b6 AC m=2^c.length - 1:=by
 apply au;intro r;rw[m8,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=bT (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (gM M c[r].1 c[r].2) (hM M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n6 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e0 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[n6 (j w p)] at i;simp[l] at i
lemma Be {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e7 M c f w) (h:i8 (f5 M) (g5 M) e 0 v (m.map J.tt).toFinset):b6 AB m=2^c.length - 1:=by
 apply au;intro r;rw[m8,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=bU (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (I9 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n5 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e0 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n5 (i w p)] at g;simp[j] at g
lemma H5 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e7 M c f w) (h:i8 (f5 M) (g5 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):b6 AB i=2^c.length - 1:=by
 have e:=p8 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[m8,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Bc (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (I9 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n5 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e0 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n5 (l w s)] at g;simp[m] at g
lemma Ho {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),i8 (f5 M) (g5 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p8 a0;rw[bq y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[bc] at hc;rcases m with l1 | k3
       . rw[BU,AJ l1] at hc;have:=cp b d;omega
       . rw[AJ k3] at hc;have:=cp a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bq y];omega
      refine ⟨s,∅,cy _,BS _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Bc (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (I9 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (I9 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (I9 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (fZ M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p8 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Bc (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (I9 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Ie {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e7 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):k6 (2^c.length - 1) ws=AC:=by
 rw[F0,ag];set c2:=2^c.length - 1;set d:=c2^^^d6 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i4,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(d6 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(d6 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n5 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[n6 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (H2 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=H2 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[w9 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[n6 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=H2 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (H2 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold l4;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[dT,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold z5;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n6 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold z5;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n6 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[w9 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(z5 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold z5 at t;split_ifs at t
       . rw[n6 (f w j)] at t;simp[h] at t
       . rw[w9 (f w j)] at t;simp[h] at t
       . rw[n5 (f w j)] at t;simp[h] at t
lemma Ba {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e7 M e l w) (h:i8 (f5 M) (g5 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):k6 (2^e.length - 1) i=AC:=by
 have f:=p8 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=H5 hp m j h (Nat.le_refl _) (by omega);refine Ie i j (i.map J.tt).toFinset ∅ (cy _) (BS _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m8,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n5 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Ho hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact Ie i j R S hR hS o t
lemma Hr {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e7 M c l w) (h:i8 (f5 M) (g5 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p8 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=H5 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BS _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m8,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n5 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Ho y q nu _ h (by rw[bv m,bx,z];omega)
lemma dU {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e7 M c l w) (h:i8 (f5 M) (g5 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (b6 AC r) j.s0) (2^c.length - 1)||beq (lor (b6 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Hr hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e7 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (b6 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i2,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n5 d];simp[q,p,o]
      . left;rw[m8,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n6 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[w9 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m8,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n6 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(b6 AC r).testBit i=AB:=by rw[m8,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[n6 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[w9 d];simp[q]
    . rw[n5 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma dV {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e7 M e t w) (h:i8 (f5 M) (g5 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):z9 (2^e.length - 1) (b6 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Hr hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e7 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (b6 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i2,i2,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n5 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n5 d];simp[p,o,m]
        . left;left;rw[m8,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n6 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[w9 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[w9 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m8,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n6 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(b6 AC r).testBit i=AB:=by rw[m8,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[n6 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[w9 c,w9 d];simp[p]
    . rw[w9 c,n5 d];simp[p]
    . rw[n5 c,w9 d];simp[p]
    . rw[n5 c,n5 d];simp[p]
 unfold z9;simp only[f9,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Bf {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:i8 (f5 M) (g5 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w6 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=S6 i h;simp[w6,ha]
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
     simp only[f5,be,bd,bf] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩
     . rcases r.1 with s | s<;>simp[w6,f9,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w6,f9,ae,beq_eq,i4];left;rw[l,j,bj,<- s]
       . simp only[w6,f9,ae,beq_eq,i2];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=S6 i hs';simp only[g5,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- BZ] using this.symm
     simp[w6,f9,hx,b2]
lemma Il {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:i8 (f5 M) (g5 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):B5 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f5 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f5] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Bf u3 h h1;cases ws with
   | nil=>simp[w6] at l1
   | cons a t=>cases t with
    | nil=>simpa[B5,w6] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w6,B5,f9,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w6] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p8 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g8,a1.toNat+o.toNat<=nb.toNat /\
      t4 (f5 M) (g5 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t4 (f5 M) (g5 M) o s1 z2 g8/\g8={e}:=by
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
     have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ f5 M u v ->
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
       simp only[B5,f9,ae,beq_eq,i4,i2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[B5,f9,ae,beq_eq,i4,i2,w8];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[B5,f9,ae,beq_eq,i4,i2,w8];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B5,f9,ae,beq_eq,i4,i2];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def i3 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d0 w.c l).sum
lemma cM {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e7 M d c w) {l:ℕ} (y:l < c.length):i3 h l<=((h.map J.tt).toFinset.filter (fun t=>g9 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i3]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e7 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(p3 f).2 l y;simp only[i3,bu,cu,BV,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>g9 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:g9 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i3 at i;omega
  . have q:d0 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p5 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d0 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n3 (f5 e) (g5 e) u un (f e) av /\
   (∀ w ∈ ws,j1 e av (w.tt&&&e)) /\
   d0 pz l+lb_l+i3 ws l=32+u+k
lemma dB {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p5 c d k e o m) (hle:f<=e):p5 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma H7 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e7 M j c w) (i:p5 avM_fn c k nu pz v) (b0:i8 (f5 M) (g5 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g4 c.length=g4 c.length:=by
 rw[v7 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j1 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Hq e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Iq r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (U5 f (by omega) a2)
 have hfc:=cM b2 a1 hl;omega
lemma cH {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g6),(c ∈ t5 l o i d g s v t r a b (e0 d a) (e0 d b) (lor e (b6 d p)) (f3 m (p.reverse++j) f) f AB\/c ∈ t5 l o i d g s v t r a b (e0 d a) (e0 d b) (lor e (b6 d p)) (f3 m (p.reverse++j) f) f AC)->c ∈ C8 l o i d g s v t r a (e0 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,C8,bk,BM,x8,i2,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,C8,bk];right;apply z (y::j) (lor e (e0 d y)) f c;simpa[ba,aN,o7,i2,bg] using q
lemma cI {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g6),(c ∈ t5 j m h d g r t s q a b (e0 d a) (e0 d b) (lor (lor e (b6 d o)) (b6 d l)) (f3 (o.reverse++i) l.reverse f) f AB\/c ∈ t5 j m h d g r t s q a b (e0 d a) (e0 d b) (lor (lor e (b6 d o)) (b6 d l)) (f3 (o.reverse++i) l.reverse f) f AC)->c ∈ k5 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,k5,bk,BM,x8,i2,co] at p ⊢;left;exact cH l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,k5,bk];right;apply v (y::i) (lor e (e0 d y)) l f c;simpa[ba,aN,o7,i2,bg] using p
lemma eA {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g6),c ∈ I7 i j g f p r q o a (lor d (b6 AB l)) ((l.reverse++h).reverse++e) e->c ∈ w7 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,w7,bk,BM,x8,i2,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,w7,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,o7,e0,i2,bg] using m
lemma Jc {d c:W J} (e:d.Perm c) (l:ℕ):i3 d l=i3 c l :=
 (e.map _).sum_eq
lemma bS {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e7 M k1 c a) (m:e7 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f5 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p5 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d0 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p5 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d0 b1 l<=62/\d0 b1 l+d0 nw.c l=d0 pz l+d0 (a.c&&&b.c) l):=by
 have f:=p3 i;have g:=p3 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact u5 (u5 i.ha.1 m.ha.1) (v6 i.hb.1)
  . exact u5 (v6 i.ha.1) (u5 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d0 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,x0,v8]
  . exact eH (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact eP (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d0 (a.c&&&b.c) l<=1:=fun l e=>by rw[x0];exact (V5 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Az c.length pz (a.c&&&b.c) e2.1 (v6 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n1 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=cE i m t
 have d:∀ l < c.length,d0 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d0 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d0 ((pz+(a.c&&&b.c)) - nw.c) l+d0 nw.c l=d0 pz l+d0 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d0 (a.c&&&b.c) l<=d0 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n3 (f5 za) (g5 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j1 za q (w.tt&&&za))/\d0 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i3 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i3 ws l=d0 a.c l+d0 b.c l+i3 r l:=by rw[Jc y l];simp only[i3,bu,cu];omega
  have s0:i3 (nw::r) l=d0 nw.c l+i3 r l:=by simp only[i3,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j1 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j1 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j1 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d0 a.c l=0/\d0 b.c l=0
  . have z1:d0 (a.c&&&b.c) l=0:=by rw[x0,h0.1,h0.2];rfl
    rcases Ih av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Id c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,If c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Bv (j w hw)),by omega⟩
  . have o1:d0 a.c l=1\/d0 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j1 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>S8 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>S8 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(eG u2 t3).2 o1;rw[x0] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d0 x.c l<=1)->(x=a\/x=b) ->
   p5 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g8:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g8.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g8.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i3 (nw::x::r) l=d0 x.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n1 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i3 (nw::a::b::r) l=d0 a.c l+d0 b.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma bY {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e7 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g5 M a.tt) (y:ws.Perm (a::r)) (q:p5 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d0 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p5 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d0 a1 l<=62/\d0 a1 l=d0 pz l - d0 a.c l):=by
 have e:=p3 d3;have d:=n1 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n3 (f5 n) (g5 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j1 n j (w.tt&&&n))/\d0 (pz - a.c) l+h4+i3 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i3 ws l=d0 a.c l+i3 r l:=by rw[Jc y l];simp only[i3,bu,cu]
  have h3:i3 (nw::r) l=d0 a.c l+i3 r l:=by simp only[i3,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j1 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j1 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j1 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d0 a.c l=0
  . rcases Ii (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Id v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Ig v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Bv (i w hw)),by omega⟩
  . have t:j1 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,N0 (z _ c3)];rcases (A6 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n1 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i3 (nw::a::r) l=d0 a.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Bb {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e7 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(w7 M (2^c.length - 1) g e sz ls pz o p f (c0 f)).any (fun s=>l s.ls s.pz s.ws)=AC->t9 M (2^c.length - 1) g (c0 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[w7,ap,ae] at h;change AA (motive:=fun _=>aa) (t9 M (2^c.length - 1) g (c0 o) ls pz d l o m (a::f)) AC _=AC;rw[f9,ae];rcases h with v | h2
  . left;unfold I7 at v;dsimp only at v;cases t:F8 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w4 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,n7,List.any_cons,any_nil,bl,b2,aj,<- e1,g7,ae] at v;simp only[Cq,i5,O1,Jx,g7]
    have y:beq (lor (b6 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (b6 AB f) (b6 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (b6 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i2,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i2,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:b6 AB o|||a.s1=((b6 AB f|||b6 AB m)|||a.a0)|||a.s0:=by
         rw[b0,A7,y7,o7,<- eO q];apply au;intro j;simp only[ar,e0];cases (b6 AB f).testBit j<;>cases (b6 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,m8,n6 q];have h0:o.any (fun w=>(e0 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n5 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c0 (a::f)=lor (c0 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma R9 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d0 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d0 δ l<=1) (o:c < 64^L) (p:∀ l < L,d0 c l<=1) (s:beq (land (sub pz δ) (g4 L)) (g4 L)=AC) (r:beq (land (sub (sub pz δ) c) (g4 L)) (g4 L)=AC):beq (land (sub pz c) (g4 L)) (g4 L)=AC:=by
 have d:=n1 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d0 (pz - δ) l :=
  (v7 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using s)
 have g:=n1 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d0 (pz - δ - c) l :=
  (v7 L (pz - δ - c) g.1).mp (by simpa[i4,beq_eq] using r)
 have f:=n1 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((v7 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Ij {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d0 g l<=1) (i:e < 64^L/\∀ l < L,d0 e l<=1) (j:f < 64^L/\∀ l < L,d0 f l<=1) (h:d < 64^L/\∀ l < L,d0 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d0 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i2,i4,v8,x0];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma V4 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e7 M d c w):w.nc < 64^c.length/\∀ l < c.length,d0 w.nc l<=1:=by
 have h:=p3 f;have i:o6 c.length < 64^c.length:=dQ c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[By,Aw c.length l g];have hcl:=(h.2 l g).1
 interval_cases d0 w.c l<;>decide
lemma Ia {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e7 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c0 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c0 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i2,i4,w8,ar,aq,ax] at f;rw[<- f];cases c:(c0 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c0 i).testBit r=AC:=by
     rw[g7,m8,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c0 i).testBit r=AC:=by
     rw[g7,m8,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i4,i2,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma eE {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e7 M c d a) (h:e7 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i4,i2,w8,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma eF {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e7 M c d a) (h:e7 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i4,i2,w8,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma U0 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f3 d e c):w ∈ g:=by rw[f];unfold f3 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma S5 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e7 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:b6 AB (e9 guard isOr a b::k::f3 h i g)=2^c.length - 1):c0 q=2^c.length - 1:=by
 rw[g7];have ha:e7 M c e a:=j a (f ▸ by simp)
 have hb:e7 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,m8];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(b6 AB (e9 guard isOr a b::k::f3 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[m8,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases eE ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,U0 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n5 (j w y)];simp[p]
lemma bK (m:W J) (r:ℕ):(d6 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[d6,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[d6,ar,aq,ae,ag,Bw,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Hj {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e7 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f3 j l c) (y:l4 ((2^d.length - 1)^^^d6 ws) w=AB):k6 (2^d.length - 1) (e9 o q a b::g::f3 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e7 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e7 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=U0 a1 v;have t:e7 M d s w:=e2 w c3
 have i:(a::b::f3 j l c).map J.tt |>.Nodup:=by
  have hp:AV (a::b::f3 j l c) ws:=by
   rw[a1];unfold f3;have h1:AV (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BN
   have h2:AV (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- aN];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(bb.mp i).1 (h0 ▸ ay.mpr ⟨w,cc _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(bb.mp (bb.mp i).2).1 (h0 ▸ ay.mpr ⟨w,v,rfl⟩);have b0:(f3 j l c).map J.tt |>.Nodup:=(bb.mp (bb.mp i).2).2;set f:=e9 o q a b::g::f3 j l c
 have b2:∀ r,w.s1.testBit r=AC->(d6 ws).testBit r=AB->(d6 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(d6 f).testBit r=AC:=by cases h:(d6 f).testBit r<;>simp_all
  rw[bK] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>H2 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(e9 o q a b).s1.testBit r=AB:=by
   cases h:(e9 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases eF ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=e9 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f3 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (U0 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (U0 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l4 (p^^^d6 f) w=AB:=by
  unfold l4 at y ⊢;simp only[BO] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^d6 ws) e) 0=AB->beq (land (p^^^d6 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^d6 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^d6 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d6 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i4,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n6 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^d6 f)&&&e).testBit r=AB:=by rw[<- i4,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(d6 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[F0]
 have d3:f.all (l4 (p^^^d6 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma H8 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f3 d e c:=by
 rw[f] at j;unfold f3;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Hu {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma cZ {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f3 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,H8 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,H8 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BW] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Hu f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Hu f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma cY {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f3 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,H8 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,H8 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,H8 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Jo {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e7 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,u7,u6];have f:¬ r < c.length:=by omega
 simp[f]
lemma bD {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e7 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:l4 ((2^c.length - 1)^^^d6 d) u1=AB) (d2:l4 ((2^c.length - 1)^^^d6 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->t9 d1 (2^c.length - 1) a2 (c0 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,l4 (e^^^d6 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c0 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l4 at hv;simp only[BO] at hv
  have h4:∃ r,(land (e^^^d6 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^d6 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^d6 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i4,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Jo j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(d6 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(d6 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (H2 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g7,m8];cases h:d.any (fun w=>(e0 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e0,g.2])
    . have b1:=b2 a ha;rw[e0,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c0 d) a.s1) e=AB:=fun a ha=>z3 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i2,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i2,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (t9 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c0 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma eM {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e7 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d0 pz l) (z2:succ sz=i):((k5 M (2^a2.length - 1) (g4 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/t9 M (2^a2.length - 1) (g4 o.length) (c0 p) ls pz AC d1 p p []=AC)->J6 M (2^a2.length - 1) (g4 o.length) (shiftRight (g4 o.length) 5) (c0 p) (d6 p) ls pz d1 q p (f2 (fun _=>AB) (f1 p))=AC:=by
 let d:=g4 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f1 p).map J.tt).Nodup:=((I2 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f1 p,e7 M a2 o w:=fun w hw=>x1 w ((I2 p).subset hw);have t2:ble (sub sz 1) i=AC:=I8 (by omega);have g8:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=z3 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=z3 (by omega)
 have v:∀ {j a b f g e w},f1 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f3 f g e->l4 (m^^^d6 (f1 p)) w=AB ->
   ¬ (k6 m (e9 d j a b::a::f3 f g e)=AC\/k6 m (e9 d j a b::b::f3 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Hj hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Hj hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f1 p=f.reverse++a::(g.reverse++b::e) ->
   ((k6 m (e9 d j a b::a::f3 f g e)=AC \/
    k6 m (e9 d j a b::b::f3 f g e)=AC)->c a b=AC) ->
   (l6 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e6 f) (e6 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j0 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then p9 M m d (shiftRight d 5) pz (beq (c0 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e6 f) (e6 g)) (e6 e) f g (f2 b0 e) (lor a.tt b.tt)
    else p7 m d (shiftRight d 5) pz (beq (c0 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e6 f) (e6 g)) (e6 e) f g (f2 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f1 p:=r ▸ by simp
  have h0:b ∈ f1 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d0 a.c l<=1:=⟨(p3 a0).1,fun l hl=>((p3 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d0 b.c l<=1:=⟨(p3 z).1,fun l hl=>((p3 z).2 l hl).1⟩;have hδ_and:=Ij ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (V4 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (V4 a0);have hδ_or:=Ij ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (V4 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (V4 a0)
  have s0:∀ kw:J,H1 m (e9 d j a b).s0 (e9 d j a b).s1 (e9 d j a b).a0 kw f g (f2 b0 e)=k6 m (e9 d j a b::kw::l8 f g e):=fun kw=>by
   rw[Hs,o5,<- R8]
  have r0:b6 AB (AA (e9 d j a b::b::a::l8 f g e) (e9 d j a b::a::b::l8 f g e) f.isEmpty)=lor (c0 (f1 p)) (e9 d j a b).s0:=by
   rw[Ht,<- r]
  obtain ⟨m1,e3,hf⟩:=S4 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[e9,ad,↓reduceIte] at s0 r0;unfold l6 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g8,s1,v2,v1,t3,ah,ai,aj,al,an,ao,j8,ap,n7,n8,ae] at h;refine ⟨m1,?_⟩;simp only[p7,p9,ad,↓reduceIte];apply g3 e3;rw[f9,f9,f9,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- j8] at hb;apply g3 hb;(first | unfold N4 | unfold N7);apply g3 hf;(first | unfold j3 | unfold j5);simp only[y9,o5];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- R8];simpa[e9] using e4));have n:ck a=AC:=by first | exact R9 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact R9 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g3 (by simp[w0,n]);simp only[<- j8] at hb;apply g3 hb;(first | unfold F3 | unfold F5);apply g3 m0;simp only[<- j8] at l0;apply g3 l0;rw[<- s0 a] at e4;apply g3 e4;apply g3 hf;(first | unfold j3 | unfold j5);simp only[y9,o5];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- R8];simpa[e9] using e4));have k:ck b=AC:=by first | exact R9 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact R9 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g3 (by simp[w0,k]);simp only[<- j8] at hb;apply g3 hb;(first | unfold F3 | unfold F5);apply g3 l2;simp only[<- j8] at l0;apply g3 l0;rw[<- s0 b] at e4;apply g3 e4;apply g3 hf;(first | unfold j3 | unfold j5);simp only[y9,o5];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Ia AB hwf' k0 h0 (beq_eq.mp k1);rw[E6] at y;apply g3 (beq_eq.mpr y);unfold Bt;apply g3 l3;rw[E6,y] at k1;apply g3 k1)
     | (have y:=Ia AC hwf' k0 h0 (beq_eq.mp k1);rw[E6] at y;apply g3 (beq_eq.mpr y);unfold Bx;apply g3 l3;rw[E6,y] at k1;apply g3 k1)
     apply g3 hf;(first | unfold j3 | unfold j5);simp only[y9,o5];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:u0),
   (∀ j a b f g e,f1 p=f.reverse++a::(g.reverse++b::e) ->
    (k6 m (e9 d j a b::a::f3 f g e)=AC\/k6 m (e9 d j a b::b::f3 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p7 m d (shiftRight d 5) pz (beq (c0 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,p9 M m d (shiftRight d 5) pz (beq (c0 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (k5 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->x7 ls fA fO (f2 b0 (f1 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[T4]
  exact H0 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e0,j8] using h);exact ⟨hp,by simpa only[j7] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e0,j8] using h);exact ⟨hp,by simpa only[j7] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change J6 M m d (shiftRight d 5) (c0 p) (d6 p) ls pz d1 q p (f2 (fun _=>AB) (f1 p))=AC;unfold J6;cases c2:beq (c0 p) m
 . rw[It,o5,Jb,show xor m (d6 p)=m^^^d6 (f1 p) from by rw[Bu];rfl]
   cases hf:(f1 p).filter (fun w=>!l4 (m^^^d6 (f1 p)) w) with
   | nil =>
    rw[f9,ae];rcases d3 with t | hu
    . left;unfold Cm;rw[V0];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,I3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,I6];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[f9,ae];rcases d3 with t | hu
     . left;unfold Cn
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (H8 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,I3,E3];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,I6,E4];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:t9 M m d (c0 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact bD x1 ((I2 p).subset z0.1) ((I2 p).subset y2.1) o0
       (by rw[<- Bu];simpa using z0.2) (by rw[<- Bu];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(k5 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Co
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=cZ hnd' r (fun w=>!l4 (m^^^d6 (f1 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,I3,E3];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,I6,E4];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Bn
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=cY hnd' r (fun w=>!l4 (m^^^d6 (f1 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E3];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E4];exact id) t
 . rw[f9,ae];rcases d3 with t | hu
   . left;rw[V0];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma eL {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e7 M i t w):(k5 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->O9 M (2^i.length - 1) guard (shiftRight guard 5) (c0 r) ls pz k r (f2 (fun _=>AB) (f1 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f1 r,e7 M i t w:=fun w hw=>d3 w ((I2 r).subset hw);have a2:ble (sub c 1) c=AC:=I8 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=B3 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=z3 (by omega);intro v;unfold O9;cases c1:beq (c0 r) l
 . rw[T4];refine H0 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=S4 h;simp only[ad,↓reduceIte] at j p hf;unfold l6 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e0,ap,any_nil,n7,n8,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Bk | unfold Bo);simp only[j7];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- j8] at hb o;rw[<- f9] at o;apply g3 hb;apply g3 p;apply g3 o;first
      | (have z:=R7 l (e9 guard AB a b) e f (f2 (fun _=>AB) d);simp only[o5,<- C4,e9,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=R7 l (e9 guard AC a b) e f (f2 (fun _=>AB) d);simp only[o5,<- C4,e9,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j3 | unfold j5);simp only[y9,o5];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c0 (f1 r)=l:=by
       first
       | exact S5 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons a (A8 e f d)))];exact beq_eq.mp (by simpa[e9] using g))
       | exact S5 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons a (A8 e f d)))];exact beq_eq.mp (by simpa[e9] using g))
      rw[E6] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c0 (f1 r)=l:=by
       first
       | exact S5 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons b (A8 e f d)))];exact beq_eq.mp (by simpa[e9] using g))
       | exact S5 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons b (A8 e f d)))];exact beq_eq.mp (by simpa[e9] using g))
      rw[E6] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[F6];unfold Ci;refine H0 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=S4 h;simp only[ad,↓reduceIte] at j p hf;unfold l6 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e0,ap,any_nil,n7,n8,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g3 p;rw[f9,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- j8] at hb o;rw[<- f9] at o;apply g3 hb;apply g3 o;first
      | (have z:=S7 l (e9 guard AB a b) e f (d7 d);simp only[j7,<- C4,e9,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=S7 l (e9 guard AC a b) e f (d7 d);simp only[j7,<- C4,e9,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn
    . right;rw[f9,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C2 (e9 guard AB a b) a e f d).symm;simp only[e9,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C2 (e9 guard AC a b) a e f d).symm;simp only[e9,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 d1;apply g3 hf;(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn
    . right;rw[f9,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C2 (e9 guard AB a b) b e f d).symm;simp only[e9,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C2 (e9 guard AC a b) b e f d).symm;simp only[e9,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 c3;apply g3 hf;(first | unfold j3 | unfold j5);simp only[t0,j7];exact hn)
lemma eN (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(k5 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->P0 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (d7 (f1 i))=AC:=by
 unfold P0
 exact H0 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(R6 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e0,j8] using h);exact ⟨hp,by simpa only[F4,j2,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(R6 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e0,j8] using h);exact ⟨hp,by simpa only[F4,j2,↓reduceIte] using hd⟩)
lemma eD {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g6) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e7 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d0 c.pz l) (a1:c.ws.length<=k+4):(w5 target c.ws||(p6 M (2^pairs.length - 1) (g4 lanes.length) (k+2) (nb,c)).any (fun q=>k7 M target g (2^pairs.length - 1) (g4 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->k7 M target g (2^pairs.length - 1) (g4 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (h7 c.ws) (succ (succ (k+2)))=AC:=by rw[y0];exact ble_eq.mpr a1
 cases nb
 . unfold k7 p6;simp only[ad,↓reduceIte,ai,al,T3];unfold V3;simp only[i5,O1,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (b6 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h7 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,F6,g7,v]
         have b2:h7 c.ws<=succ (k+2):=by
          rw[y0] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact cD M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h7 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,V6,g7,v];rw[beq_eq.mp o] at d;exact Hx M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold k7 p6;simp only[↓reduceIte,ah,an,T3];unfold V7;simp only[i5,O1,V6,F6,Ja,Ik,g7,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h7 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h7 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[y0] at a0;cases m:beq (h7 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[y0,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h7 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[y0,beq_eq.mpr t] at j;cases j
           have b1:succ (h7 c.ws) < succ (k+2):=by rw[y0];omega
           rcases d with y | z
           . left;exact eN M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h7 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g7];exact Bb (g4 lanes.length) (succ (k+2)) (h7 c.ws) c.ls c.pz AC _ c.ws i (by rw[y0];omega) (ble_eq.mpr (by rw[y0];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h7 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g7];apply eM (succ (k+2)) (h7 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Bb (g4 lanes.length) (succ (k+2)) (h7 c.ws) c.ls c.pz AC _ c.ws i (by rw[y0];omega) (ble_eq.mpr (by rw[y0];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h7 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g7];exact eL (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (h7 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h7 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g7];exact Bb (g4 lanes.length) (succ (k+2)) (h7 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (b6 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Hx M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma fK {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e7 M q f w) (z2:p5 m0 f (k+3) nb.toNat pz t) (xd:m9 (f5 M) (g5 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g6) (nb':aa),(if !nb||beq t.length (k+4) then b6 AB t=2^q.length - 1/\nb'=AB/\c ∈ k5 M (2^q.length - 1) (g4 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ k5 M (2^q.length - 1) (g4 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ w7 M (2^q.length - 1) (g4 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e7 M q f w)/\p5 m0 f (k+2) nb'.toNat c.pz c.ws/\m9 (f5 M) (g5 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o4 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=S6 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g4 f.length;have x4:∀ l < f.length,32<=d0 pz l:=(v7 f.length pz z2.1).mp (H7 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:i8 (f5 M) (g5 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e7 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ u9 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold u9;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Ba hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[H5 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),b6 d (nw::x::r)=y->beq (lor (e0 d nw|||b6 d r) (e0 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i2,<- hc,o7,o7];apply au;intro i;simp only[ar];cases (e0 d nw).testBit i<;>cases (b6 d r).testBit i<;>cases (e0 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o4 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p8 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->m9 (f5 M) (g5 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e7 M q f w)->(g.map J.tt).toFinset=insert z m->b6 d g=y) ->
      ∃ c ∈ k5 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e7 M q f w) /\
        p5 m0 f (k+2) nu_out c.pz c.ws/\m9 (f5 M) (g5 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o4 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e7 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w4 M z t=AC:=Iy b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j0 ls a.tt b.tt z=AC:=hJ ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=e9 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e7 M q f nw:=by
      have yh:shiftRight gd 5=o6 f.length:=dC f.length;cases e<;>(simp only[nw,e9,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact hP d2 p0 | exact iR d2 p0)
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
     have a0:∀ w ∈ g,e7 M q f w:=by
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
     have zj:=bS (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (dB z2 xr) x4 s k1;have a2:p5 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=H7 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[v7 f.length d1 e2];intro l hl;have zr:=(v7 f.length b0 a2.1).mp c1 l hl;have e4:=p3 d2;have w0:=p3 p0
      have xw:∀ j < f.length,31<=d0 d1 j:=fun j hj=>by
       have hq:d0 d1 j+d0 nw.c j=d0 pz j+d0 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((p3 e3).2 j hj).1;omega
      have hsub_le:d0 b0 l<=d0 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n1 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n1 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:b6 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (b6 d l0)) (b6 d l1)) (b6 d a1)=b6 d r:=by simp[r,A7,bg]
     have xz:⟨z,b0,g⟩ ∈ t5 M y gd d (k+3) t.length ls pz t a b (e0 d a) (e0 d b) (lor (lor 0 (b6 d l0)) (b6 d l1)) r a1 e:=by
      unfold t5;have hpor':j0 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i4,i2,<- o0] using xp
      have hfr':(if e then o2 M z t else n9 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact bX xt;exact cG xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=fH (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,e9] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (b6 d l0)) (b6 d l1)) (b6 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e0 d nw|||b6 d r:=by
       rw[k2,i2,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e0 d nw|||b6 d r) (e0 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||z9 y (b6 d r) nw.s0 nw.a0 x.s0 x.a0) then u9 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have g8:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||z9 y (b6 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact dV hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g8,yf,Bool.or_true,CA,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g8:beq (e0 d nw|||b6 d r) y=AC:=by simpa[beq_eq,o7] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (b6 d r) nw.s0) y||beq (lor (b6 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact dU hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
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
     have zt:⟨z,b0,g⟩ ∈ k5 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ k5 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply cI l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f3 (l0.reverse++[]) l1.reverse a1=r from by simp[f3,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->m9 (f5 M) (g5 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e7 M q f w)->(g.map J.tt).toFinset=insert z m->b6 d g=y) ->
      ∃ c ∈ k5 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e7 M q f w) /\
        p5 m0 f (k+2) nu_out c.pz c.ws/\m9 (f5 M) (g5 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=gI xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (gA M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:b6 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Be hp zf ya;simp at hnb0
       . exact H5 hp zi zf ya yc (beq_eq.mp zb)
      have h4:m9 (f5 M) (g5 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact cA k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Be hp a0 (e1 ▸ o4 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>M4 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:m9 (f5 M) (g5 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o4 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p8 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w4 M z t=AC:=Iy b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:F8 ls a.tt z=AC:=gE ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e7 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e7 M q f nw:=by subst z1;exact hQ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=bY (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
     let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c
     have zh:(g.map J.tt).Nodup:=by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ad]
      . exact bb.mpr ⟨m1,r0⟩
      . exact bb.mpr ⟨by simp[nw,u,m1],bb.mpr ⟨u1,r0⟩⟩
     have a0:∀ w ∈ g,e7 M q f w:=fun w hw=>by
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
     have c1:b0&&&gd=gd:=H7 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[v7 f.length (pz - a.c) e2];intro l hl;have zr:=(v7 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=p3 d2;have xa:=n1 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:b6 AB g=y:=Be hp a0 (e1 ▸ x1);have k2:lor (lor 0 (b6 AB l0)) (b6 AB a1)=b6 AB r:=by simp[r,A7]
     have yk:⟨z,b0,g⟩ ∈ I7 M y gd (k+3) t.length ls pz t a (lor 0 (b6 AB l0)) r a1:=by
      unfold I7
      simp only[show F8 ls a.tt (xor M a.tt)=AC from by simpa[w8,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w4 M (xor M a.tt) t=AC from by simpa[w8,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (b6 AB l0)) (b6 AB a1)) a.a0=e0 AB nw|||b6 AB r from by rw[k2,i2,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e0 AB nw|||b6 AB r) y=AC from by simpa[beq_eq,o7] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have g8:beq (lor (e0 AB nw|||b6 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,g8,CA,↓reduceIte,BW];rfl
     have xg:⟨z,b0,g⟩ ∈ w7 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ w7 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=eA l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=z3 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Ip {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e7 M pairs lanes w)->p5 avM_fn lanes k r.toNat pz i->m9 (f5 M) (g5 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->k7 M target (M^^^target) (2^pairs.length - 1) (g4 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=S6 e d;cases r<;>simp[k7,x6,Jl,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold k7 x6;simp only[ad,↓reduceIte];exact Bf e (o4 d) f
   . unfold k7 x6;simp only[↓reduceIte];exact Bf e (o4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold k7 x6;simp only[ad,↓reduceIte];exact Il e (fun w hw=>(o w hw).sub) c1 b2 (o4 d) f
    . unfold k7 x6;simp only[↓reduceIte];exact Il e (fun w hw=>(o w hw).sub) c1 b2 (o4 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p8 (o4 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d0 pz l :=
     (v7 lanes.length pz m.1).mp (H7 a0 e o m (o4 d) f)
    apply eD (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Jl,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=fK hp a0 e o m d f hg;unfold p6;simp only[y0];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (b6 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def B1 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B1 tt rest
def B2 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B2 tt rest
lemma cQ (e:ℕ) (c:W (ℕ×ℕ)):O0 (B1 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[B1],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B1;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q1];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*B1 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[q0]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*B1 e d)/64 =
       B1 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma cR (e:ℕ) (c:W (ℕ×ℕ)):O0 (B2 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[B2],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B2;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q1];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*B2 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[q0]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*B2 e d)/64 =
       B2 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma N6 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e7 M f c w) (h:g.length<=63):g1 g < 64^c.length/\∀ l < c.length,d0 (g1 g) l=i3 g l/\i3 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g1,i3,U9],by simp[i3]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e7 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=p3 m
  have j:=Az c.length w.c (g1 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d0 (w.c+g1 d) l=d0 w.c l+i3 d l /\
   d0 w.c l+i3 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i9:ℕ:=36
def c7:ℕ:=68719476735
def h5:ℕ:=13864661152
lemma gD:c7=2^i9 - 1:=by decide +kernel
lemma C6 (r:ℕ):c7.testBit r=decide (r < i9):=by rw[gD,aw]
def Js:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def jD (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def B6:W (W aa):=Js.map jD
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Gs (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ k9 (f5 M) (g5 M) (h5&&&M) k 1 (Gs M)
def J4 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t7 e w.tt)&&beq w.hi (t6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B1 w.tt d)&&beq w.b (B2 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o6 d.length) w.c)
def L6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t7 e w
 let hi:=t6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B1 w d
 let b:=B2 w d
 let c:=lor a b
 let nc:=xor (o6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v9 xs d else v9 xs (x::d)
lemma U8 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:J4 M d c w=AC):e7 M d c w:=by
 unfold J4 at h;simp only[ag,ce,beq_eq,i4,i2,w8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact cQ w.tt c
 . rw[p];exact cR w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h6 (J:W (W aa)) (i:ℕ):ℕ:=y5 (J.map fun w=>w.getD i AB)
lemma eU (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BY];cases J[r]?<;>simp
lemma x5 (J:W (W aa)) (i r:ℕ):(h6 J i).testBit r=(J.getD r []).getD i AB:=by rw[h6,Bz,eU]
lemma Ch {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Cg {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma eW {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma eV {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Ji (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BY];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Cr {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h6 (J.map (fun w=>step w g)) i=h6 J i:=by
 apply au;intro r;rw[x5,x5,Ji];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[eW (by rw[c _ (Ch h)];exact d)]
 . simp only[h,↓reduceIte];rw[Cg (cs h)]
lemma fM {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h6 J i=0:=by
 apply au;intro r;rw[x5,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Ch h)];exact d)
 . rw[Cg (cs h)];rfl
lemma gL {J:W (W aa)} (hN:J.length=i9) (i r:ℕ) (hr:i9<=r):(h6 J i).testBit r=AB:=by rw[x5,Cg (by omega)];rfl
lemma Jq {x:ℕ} (c:∀ r,i9<=r->x.testBit r=AB):x&&&c7=x:=by apply au;intro r;rw[aq,C6];by_cases h:r < i9<;>simp[h];exact c r (cs h)
lemma Ju {x:ℕ} (c:∀ r,i9<=r->x.testBit r=AB):x|||c7=c7:=by apply au;intro r;rw[ar,C6];by_cases h:r < i9<;>simp[h];exact c r (cs h)
def Ct (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B4 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=i9) (g:Gate) (z:ℕ) (c:∀ r,(r < i9->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(i9<=r->z.testBit r=AB)):h6 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[x5,Ji];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=eV (w:=J.getD r []) (g:=g);rw[d _ (Ch h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Jw:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def x9 (gs:W Gate):ℕ:=(gs.filter fun g=>Jw g.op).length
lemma bO (C:Circuit):x9 C.gates=PEqualNP.NotBracket.notCount C:=by unfold x9 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma fP {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=i9) (av:ac ℕ) (c:∀ i,j1 c7 av (h6 J i)) (g:Gate) (hg:Ct g):∃ z,(j1 c7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f5 c7 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g5 c7 a))/\h6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=gL o;have s:∀ r,i9<=r->c7.testBit r=AB:=fun r f=>by rw[C6];simp;omega
 have hmk':∀ r,r < i9->c7.testBit r=AC:=fun r f=>by rw[C6];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c7,inl (inr (inl rfl)),B4 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c7,inl (inr (inl rfl)),B4 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h6 J i,inl (c i),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],m i r⟩
  . refine ⟨h6 J i,inl (c i),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],m i r⟩
  . refine ⟨c7^^^h6 J i,?_,B4 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c7^^^h6 J i=0
        . exact inl (inl e)
        . by_cases d:c7^^^h6 J i=c7
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h6 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x5,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h6 J i&&&h6 J j,?_,B4 t o _ _ ?_⟩
    . by_cases e:h6 J i&&&h6 J j=0
      . exact inl (inl e)
      . by_cases d:h6 J i&&&h6 J j=c7
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Jq (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Jq (m i)];exact c i
            . by_cases he:h6 J i=h6 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h6 J i|||h6 J j,?_,B4 t o _ _ ?_⟩
    . by_cases e:h6 J i|||h6 J j=0
      . exact inl (inl e)
      . by_cases d:h6 J i|||h6 J j=c7
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Ju (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Ju (m i)] at d;exact absurd rfl d
            . by_cases he:h6 J i=h6 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c7^^^h6 J i,?_,B4 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c7^^^h6 J i=0
        . exact inl (inl e)
        . by_cases d:c7^^^h6 J i=c7
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h6 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x5,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def O4 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma fU (c:W Gate):∀ J,O4 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[O4]
 | cons g c d=>intro J;show O4 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma fV (gs:W Gate) (hg:∀ g ∈ gs,Ct g)
  (m:h5≠0) (l:h5≠c7) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=i9 ->
   (∀ i,j1 c7 av (h6 J i))->∀ o,h6 (O4 gs J) o=h5 ->
   k9 (f5 c7) (g5 c7) h5 gs.length (x9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=fP hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i9:=by simp[hN]
  have e:x9 gs<=x9 (g::gs):=by
   unfold x9;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j1 c7 av (h6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Cr hl g hi];exact d i
    exact inl (E5 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j1 c7 (insert z av) (h6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Cr hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E5 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j1 c7 (insert z av) (h6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Cr hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:x9 (g::gs)=x9 gs+1:=by
     unfold x9;rw[BL,ite_eq_left (by simp[Jw,j])];simp
    have h:x9 (g::gs) - 1=x9 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma iT:B6.length=i9:=by decide +kernel
lemma Jv:∀ w ∈ B6,w.length=12:=by decide +kernel
lemma M5:h5≠0/\h5≠c7/\h5&&&c7=h5:=by decide +kernel
lemma gP:(AH 12).all (fun i=>let x:=h6 B6 i
 beq x 0||beq x c7||(a5.map (fun u=>land u c7)).contains x)=AC:=by decide +kernel
lemma gO:y5 (Js.map (fun p=>(13864661152:ℕ).testBit (6*p.1.val+p.2.val)))=h5:=by decide +kernel
def U4 (i j w:Nat):Nat:=R3 (CD 2 i) fun pi=>R3 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q59 (i j w:Nat):U4 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold U4;rw[Cz,Cz,W9,W9];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma dH (i j w k:Nat):(U4 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q59];by_cases e:i=j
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
def n2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>U4 i j (n2 xs w)
def Bq:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bq xs)
lemma M3 (c:W (Nat×Nat)) (w k:Nat):(n2 c w).testBit k=w.testBit (Bq c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (dH i j _ k).trans (e _)
lemma dE (c:W (Nat×Nat)):Function.Injective (n2 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Bq c).surjective k;simpa only[M3] using congrArg (fun z:Nat=>z.testBit j) d
lemma dD (c:W (Nat×Nat)) (a b:Nat):n2 c (a&&&b)=n2 c a&&&n2 c b:=by apply au;intro j;simp only[M3,aq]
lemma dR (c:W (Nat×Nat)) (a b:Nat):n2 c (a|||b)=n2 c a|||n2 c b:=by apply au;intro j;simp only[M3,ar]
lemma dF (c:W (Nat×Nat)) (a b:Nat):n2 c (a^^^b)=n2 c a^^^n2 c b:=by apply au;intro j;simp only[M3,ax]
lemma cS (c:W (Nat×Nat)):n2 c 0=0:=by apply au;intro j;simp[M3]
lemma cB (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):k9 (f5 m) (g5 m) g k nu s->k9 (f5 (n2 i m)) (g5 (n2 i m)) (n2 i g) k nu (s.image (n2 i)):=by
 let f:=n2 i;have t:Function.Injective f:=dE i;have z0:f 0=0:=cS i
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
      . exact bd.mpr (inl (dD i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (dR i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (dF i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def l9 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k9 (f5 M) (g5 M) (h5&&&M) k 1 (l9 M A)
def D0:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D0 xs (am/2) else D0 xs (am/2)
def B (am:ℕ):W ℕ:=D0 a5 am
lemma cV {M k:ℕ} (h:d5 M k):U M a5 k:=h
lemma Im {M k:ℕ} (h:U M a5 k):d5 M k:=h
lemma fX {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):l9 M A ⊆ l9 M d:=by intro x c;simp only[l9,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Hz {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (I0 d (fX h))
lemma cK {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Hz (fun a d=>bp.mp (bo.mp h a d)) e
lemma U3 (L:W ℕ):∀ (d a:ℕ),a ∈ D0 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[D0] at c
 | cons x xs e =>
  intro d a c;simp only[D0] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma bQ (c:ℕ) {M k:ℕ} (h:d5 M k):U M (B c) k :=
 Hz (fun a d=>U3 a5 c a d) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ l9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ m9 (f5 M) (g5 M) (h5&&&M) 1 0 zs S
lemma As {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=dL g;exact h e S d i (fun _ f=>nomatch f) c
lemma eC (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:V M s K e) (z:V M A K (w::e)):V M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[l9,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def O8 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v0 M d (AH i9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v9 raw []).map (L6 e f)
def B0 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v0 M d (AH i9)
 beq (land M c7) M &&
 beq d (land h5 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g4 e.length) &&
 beq j (l7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h5 p.1) 0&&!beq (land h5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (J4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v0 M d (AH i9)
 beq (land M c7) M &&
 beq d (land h5 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g4 e.length) &&
 beq i (l7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h5 p.1) 0&&!beq (land h5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k8 (M d f g:ℕ):aa :=
 let e:=v0 M d (AH i9)
 beq (land M c7) M &&
 beq d (land h5 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a9 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g4 d.length) &&
 beq f (l7 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h5 p.1) 0&&!beq (land h5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:k8 M c d j=AC) (i:a9 M f g K e=AC):e5 M c d j f g K e=AC:=by unfold e5;unfold k8 at h;unfold a9 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma dX (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):B0 M c f i g h K e d A=(e5 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (J4 M (v0 M c (AH i9)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Je:∀ (d c:W ℕ) (y:ℕ),y ∈ v9 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[v9]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[v9,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[v9,ite_eq_right e,f,aF,aF];tauto
lemma dY:∀ (d c:W ℕ),c.Nodup->(v9 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[v9];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[v9,ite_eq_left e];exact f c h
  . rw[v9,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma iY (c d:W (ℕ×ℕ)) (w:ℕ):(L6 c d w).tt=w:=rfl
lemma fR (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (L6 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,iY]
lemma Jm (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(l5 M c d A).map J.tt=v9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 fR _ _ _
lemma fN {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):J4 M c d (L6 c d y)=AC:=by unfold J4 L6;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Jj {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ l5 M c d A):∃ x ∈ A,w=L6 (v0 M c (AH i9)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l5,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Je _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Bp {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:e5 M c e i f g K d=AC):B0 M c e i f g K d (l5 M c d A) A=AC:=by
 rw[dX,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Jm];exact dY _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Jj l;exact fN (by rw[i4,i4,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((l5 M c d A).map J.tt).contains (land x M))=AC
   rw[Jm];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Je _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Jj l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fY d c
lemma cU {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:V M A K c):V M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma bF {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=by intro zs S e f _ c;exact h (I0 (U5 (Hv (o4 c)) e (le_refl 1)) f)
lemma Jd {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:B0 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>O8 M k0 l&&z8 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ m9 (f5 M) (g5 M) c 1 0 zs (l.map J.tt).toFinset):V M A K k0:=by
 unfold B0 at h2
 simp only[ag,ce,beq_eq,ble_eq,i4,w8,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v0 M c (AH i9)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Bs M c (AH i9)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (c&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=h5&&&p.1:=by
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
 have i:∀ w ∈ l,e7 M g d w:=fun w hw =>
  U8 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[l9,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':m9 (f5 M) (g5 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o4 hpor'
 have h3:l.length<=K+1:=by
  have:=p8 htr';rw[bv b0,bx] at this;omega
 have t2:=S9 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=N6 i (by omega)
 have b1:=n1 d.length (l7 K d) (g1 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p5 (fun M'=>l9 M' A) d K 1 (o - g1 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,l9 (d.getD f (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bw.mp hw).1;obtain ⟨u,b2,p2⟩:=ay.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bi,bj M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have g8:(o - g1 l)&&&m=m:=by
  rw[l2];exact H7 (avM_fn:=fun M'=>l9 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=M4 v i htr';rw[hl,x8] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < i9,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < i9
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,C6] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     have w0:∃ b < i9,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply au;intro b;by_cases h4:b < i9
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,C6] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Bi,N5,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:z8 k1 m o K l=AC:=by
  unfold z8;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨h3,g8⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact M4 v i htr'
    . simp only[ah];exact H5 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ba v b0 i htr' t h
    . rfl
 have k2:O8 M k0 l=AC:=by
  simp only[O8,bo,i4,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>O8 M k0 l&&z8 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma cC {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:B0 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:z8 e1 m g K e=AC->!k7 M c b1 e1 m K AC 0 (sub g (g1 e)) e=AC):V M A K A:=by
 unfold B0 at h4
 simp only[ag,ce,beq_eq,ble_eq,i4,w8,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g8:c≠M:=fun he=>by simp[he] at m1
 let r:=v0 M c (AH i9)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Bs M c (AH i9)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (c&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=h5&&&p.1:=by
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
 have j:∀ w ∈ e,e7 M r d w:=fun w hw=>U8 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[l9,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':m9 (f5 M) (g5 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o4 hpor'
 have k0:e.length<=K+1:=by
  have:=p8 htr';rw[bv k,bx] at this;omega
 have r1:=S9 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=N6 j (by omega)
 have b0:=n1 d.length (l7 K d) (g1 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p5 (fun v2=>l9 v2 A) d K 1 (g - g1 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,l9 (d.getD i (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bi,bj M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g1 e)&&&m=m:=by
  rw[d1];exact H7 (avM_fn:=fun v2=>l9 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=M4 o j htr';rw[hl,x8] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < i9,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < i9
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,C6] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < i9,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply g8;apply au;intro b;by_cases k1:b < i9
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,C6] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Bi,N5,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:z8 e1 m g K e=AC:=by
  unfold z8;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact M4 o j htr'
    . simp only[ah];exact H5 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Ba o k j htr' y h
    . rfl
 have h1:=Ip (avM_fn:=fun v2=>l9 v2 A) t2 g8 o t K AC 0
  (g - g1 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !k7 M c b1 e1 m K AC 0 (g - g1 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma C3 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e5 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g1 (l5 M c d A)),l5 M c d A⟩]:W g6).all (fun s=>!k7 M c e i f K AC s.ls s.pz s.ws)=AC):V M A K A :=
 cC (Bp j) l (fun _=>by simpa using h)
lemma cF {K m:ℕ} (d:a5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (h:V c7 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ m9 (f5 c7) (g5 c7) h5 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have f:=bo.mp d x (U3 a5 m x e);simpa[ag,i4,and_assoc] using f
 have j:h5&&&c7=h5:=M5.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma b9 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=cK h d
lemma c6 (c:ℕ) {M k:ℕ} (h:d5 M k):U M (B c) k:=bQ c h
lemma c8 {M k:ℕ} (h:d5 M k):U M a5 k:=h
lemma d9 {M k:ℕ} (h:U M a5 k):d5 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:V M d K c) (f:V M A K (w::c)):V M A K c:=eC w e g f
lemma c4 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:V M A K c):V M A K d:=cU e h
lemma m2 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):V M A K c:=bF c h
lemma i7 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=As h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def W0 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Hp {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ W0 M A<->x ∈ l9 M A:=by
 simp only[W0,l9,bw,ay,be,az,
  ag,ce,i4]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def a3 (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::a3 (n/4096)
def Z (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (n2 xs M) M'&&beq (n2 xs (land h5 M)) (land h5 M')&&(W0 M A).all (fun x=>(W0 M' A').contains (n2 xs x))
lemma a4 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:Z e M f A g=AC) (h:U f g k):U M A k:=by unfold Z at c;simp only[ag,beq_eq,i4,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=cB e M (h5&&&M) k 1 (l9 M A) l;rw[o,m] at hb';apply h;apply I0 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Hp.mp (d x (Hp.mpr j))
lemma Bm:∀ (c:W ℕ) (m:ℕ),c.Nodup->(D0 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold D0
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (U3 c (m/2) x d),Bm c (m/2) e.2⟩
  . exact Bm c (m/2) e.2
def h8 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c7) M_sub&&!beq (land h5 M_sub) 0&&!beq (land h5 M_sub) M_sub&&ble K ((A.filter (fun u=>g9 M_sub u)).length+K_sub)
lemma i0 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (c3:a5.Nodup) (c:h8 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):V c7 (B m) K (B m):=by
 unfold h8 at c;simp only[ag,ce,beq_eq,ble_eq,i4] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:h5&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:h5&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:h5&&&c7=h5:=M5.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have hp:=bo.mp s x (U3 a5 m x hx);simpa[ag,i4,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[l9,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o4 l
 have g:∀ t ∈ (B m).toFinset,j1 M_sub (l9 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Hq j c2 c1 zs 1 (B m).toFinset (l9 M_sub (B m)) b2 g;have v:(B m).Nodup:=Bm a5 m c3
 have f:((B m).toFinset.filter (fun w=>g9 M_sub w=AC)) =
   ((B m).filter (fun w=>g9 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>g9 M_sub w=AC)).card =
   ((B m).filter (fun w=>g9 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (U5 d1 d (le_refl 1))
def I4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g6
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g6) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g6) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (k6 e l) (beq len K))
       (beq (b6 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g6) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g6)
       (AA (motive:=fun _=>W g6) []
        (I4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g6) []
       (R3 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g6) []
         (R3 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g6) []
           (I4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g6:=I4 h e K g M d (J5 AC d) 0 f 0 []
lemma fL (d c:W J):g1 (d++c)=g1 d+g1 c:=by
 induction d with
 | nil=>simp[g1]
 | cons w e ih=>change w.c+g1 (e++c)=(w.c+g1 e)+g1 c;omega
lemma At {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e7 M c e w) (r:ℕ) (j:c.length<=r):(b6 d g).testBit r=AB:=by
 rw[m8];simp only[BG];intro w h;have i:=Jo (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Hy {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e7 M c e w) (h:b6 AB g=2^c.length - 1):b6 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m8,bt] at o;obtain ⟨w,j,d⟩:=o;rw[m8,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[At f r i,aw];simp[l]
lemma Hm {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e7 M c d w) (g:∀ w ∈ f,e7 M c d w) (e:b6 AC (l++p)=2^c.length - 1):lor (b6 AC l) (b6 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((b6 AC l)|||(b6 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,A7,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[m8,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(b6 AC f).testBit r=AC:=by
      rw[m8,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[At h r j,At g r j,aw];simp[q]
lemma cO {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e7 M l c w) (s:∀ w ∈ q,e7 M l c w) (v:(p++q).length<=K+1) (hg:(l7 K c - g1 (p++q))&&&g4 c.length=g4 c.length):(l7 K c - g1 p)&&&g4 c.length=g4 c.length:=by
 have y:=S9 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e7 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=N6 o (by omega);have i:=N6 m (by simp at v;omega)
 have h:=n1 c.length (l7 K c) (g1 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n1 c.length (l7 K c) (g1 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[v7 c.length _ h.1] at hg;rw[v7 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i3 p e<=i3 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i3]
  | cons w ws ih=>simp only[cd,i3];exact Nat.add_le_add_left ih _
 omega
lemma Hn {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e7 M d lanes w)->O8 M c3 (c.reverse++l2)=AC->z8 (2^d.length - 1) (g4 lanes.length) (l7 K lanes) K (c.reverse++l2)=AC->(⟨0,l7 K lanes - g1 (c.reverse++l2),c.reverse++l2⟩:g6) ∈ I4 (2^d.length - 1) (g4 lanes.length) K c3 M s (J5 AC s) c.length (l7 K lanes - g1 c.reverse) (b6 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold z8 at v;simp only[ag,ce,ble_eq,beq_eq,i4] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:b6 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Hy t l
  unfold I4
  have h0:(!c.isEmpty&&beq (b6 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (k6 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (b6 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[i5];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,l7 K lanes - g1 c.reverse,c.reverse⟩:g6) ∈
   AA (motive:=fun _=>W g6) [] [⟨0,l7 K lanes - g1 c.reverse,c.reverse⟩]
    (AA
     (AA AC (k6 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (b6 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e7 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e7 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e7 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e7 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold z8 at h;simp only[ag,ce,ble_eq,beq_eq,i4] at h
  have m:b6 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Hy k1 l
  rw[fJ AC (w::s)];unfold I4;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (b6 AC c.reverse) (b6 AC s)=2^d.length - 1 :=
    Hm hsub' g i m
   simp only[a1,j,Nat.beq_refl]
   have hnd':((c.reverse++s).map J.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map J.tt)
   have hwf':∀ x ∈ c.reverse++s,e7 M d lanes x:=fun x hx=>by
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
   have d3:g1 (w::c).reverse=g1 c.reverse+w.c:=by
    rw[ba,fL];change g1 c.reverse+(w.c+0)=_;omega
   have e2:sub (l7 K lanes - g1 c.reverse) w.c =
     l7 K lanes - g1 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e7 M d lanes x:=fun x hx=>by
    rw[ba,bk,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e7 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(l7 K lanes - g1 (w::c).reverse)&&&g4 lanes.length =
     g4 lanes.length:=by
    apply cO o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (b6 AC c.reverse) w.s1=b6 AC (w::c).reverse:=by
    rw[ba,A7];change (b6 AC c.reverse)|||w.s1=(b6 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (b6 AC (w::c).reverse) (b6 AC s)=2^d.length - 1:=by
    apply Hm hsub' o i;rw[q];exact m
   simp only[y,i5,↓reduceIte,Cz,e2,i4,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e7 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma dS {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:B0 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(u8 c2 j f K k2 M m).all (fun s=>!k7 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):V M A K k2:=by
 have m1:=b2;unfold B0 at b2
 simp only[ag,ce,beq_eq,ble_eq,i4,w8,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v0 M d (AH i9)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Bs M d (AH i9)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f5 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=h5&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e7 M a1 c w:=fun w hw=>U8 (x w hw);apply Jd m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g1 l,l⟩:g6) ∈ u8 c2 j f K k2 M m:=by
  unfold u8;rw[d3,r,t]
  have h1:=Hn p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g1,b6] using h1
 have c3:∀ w ∈ l,e7 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o4 d2
 have p1:l.length<=K+1:=by
  have:=p8 htr';rw[bv e1,bx] at this;omega
 have o0:=S9 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=N6 c3 (by omega)
 have z:=n1 c.length (l7 K c) (g1 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p5 (fun t2=>l9 t2 A) c K 1 (f - g1 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g8:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,l9 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g8.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ip (avM_fn:=fun t2=>l9 t2 A) s0 r2 h3 o K AC 0
  (f - g1 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g1 l,l⟩ c1;change !k7 M d a2 c2 j K AC 0 (f - g1 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:e5 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u8 i e g K j M (l5 M c d A)).all (fun s=>!k7 M c f i e K AC s.ls s.pz s.ws)=AC):V M A K j :=
 dS (Bp l) m h
lemma d8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e5 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u8 i e g K [] M (l5 M c d A)).all (fun s=>!k7 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 As (b8 j l h)
lemma A5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:e5 M c f i e g K d=AC) (m:∀ p ∈ d,d5 p.1 (p.2 - 1)) (h:(u8 i e g K [] M (l5 M c d a5)).all (fun s=>!k7 M c f i e K AC s.ls s.pz s.ws)=AC):d5 M K :=
 Im (d8 j (fun p l=>cV (m p l)) h)
lemma bP {M c e j g h K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {f:W J} (o:f=l5 M c d A) (l:e5 M c e j g h K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (i:([⟨0,sub h (g1 f),f⟩]:W g6).all (fun s=>!k7 M c e j g K AC s.ls s.pz s.ws)=AC):V M A K A:=by subst o;exact C3 l m i
abbrev y3 (cell target ngoal m60 guard k:ℕ) (s:g6):aa :=
 !k7 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev J3 (cell target ngoal m60 guard k:ℕ) (q:aa×g6):aa :=
 !k7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (u8 M60 GD BI K req M (l5 M T L A)).all (y3 M T NG M60 GD K)
lemma fD {K v t:ℕ} {g:W ℕ} (b0:e5 c7 h5 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AC) (a2:(u8 v 0 0 K [] c7 (l5 c7 h5 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,V c7 (B m) K (B m)):d5 c7 K:=by
 have c:=Bp (A:=a5) b0;have a0:=c;unfold B0 at c
 simp only[ag,ce,beq_eq,ble_eq,i4,w8,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v0 c7 h5 (AH i9)
 have i:∀ w ∈ l5 c7 h5 [] a5,e7 c7 r [] w :=
  fun w hw=>U8 (k w hw)
 apply Im;apply As;apply Jd a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (l5 c7 h5 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g1 l,l⟩:g6) ∈
   u8 v 0 0 K [] c7 (l5 c7 h5 [] a5):=by
  unfold u8
  have h1:=Hn (lanes:=[]) b1 (fun _ h=>by cases h)
   (l5 c7 h5 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g4,l7] using z)
  rw[q];simpa[g1,b6,g4,l7] using h1
 have h:=bo.mp a2 ⟨0,0 - g1 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact cF y (a1 m hm) zs hz hp
abbrev da:=[(46892497600,10)]
abbrev db:=[(41439879206,9)]
abbrev dc:=[(41886157287,10)]
abbrev dd:=[(39738146853,8)]
abbrev de:=[(7635468288,8)]
abbrev df:=[(7518028224,8)]
abbrev dg:=[(57996217782,10)]
abbrev dh:=[(51266715695,12)]
abbrev di:=[(50164064302,10)]
abbrev dj:=[(49073541165,10)]
abbrev dk:=[(42530402343,10)]
abbrev dl:=[(10905191040,5),(38168312000,7)]
abbrev dm:=[(49085156160,9)]
abbrev dn:=[(49085153280,9)]
abbrev dp:=[(45097159338,8)]
abbrev dq:=[(44711448617,9)]
abbrev dr:=[(39728599077,7),(9850917,7)]
abbrev ds:=B 4031
abbrev dt:=B 2047
abbrev du:=B 3583
abbrev dv:=B 4091
abbrev dw:=B 4063
abbrev dx:=B 4087
abbrev dy:=B 3071
abbrev dz:=B 3839
abbrev ea:=B 4079
abbrev eb:=B 4093
abbrev ec:=B 4094
abbrev ed:=B 3967
abbrev ee:=B 3069
abbrev ef:=B 3067
abbrev eg:=B 3551
abbrev eh:=B 4023
abbrev ei:=B 3567
abbrev ej:=B 3063
abbrev ek:=B 3999
abbrev el:=B 3835
abbrev em:=B 3807
abbrev en:=B 4029
abbrev eo:=B 3823
abbrev ep:=B 3582
abbrev er:=B 4030
abbrev es:=B 4015
abbrev et:=B 3581
abbrev eu:=B 4027
abbrev ev:=B 3579
abbrev ew:=B 3070
abbrev ex:=B 3831
abbrev ey:=B 2043
abbrev ez:=B 2015
abbrev fa:=B 3575
abbrev fb:=B 2031
abbrev fc:=B 3838
abbrev fd:=B 2039
abbrev fe:=B 3963
abbrev ff:=B 2045
abbrev fg:=B 2046
abbrev fh:=B 3966
abbrev fi:=B 3935
abbrev fj:=B 3965
abbrev fk:=B 3951
abbrev fl:=B 3055
abbrev fm:=B 3959
abbrev fo:=B 3837
abbrev fp:=B 3039
abbrev fq:=1056964608
abbrev fr:=67645734912
abbrev fs:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ft:=2181570690
abbrev fu:=8726282760
abbrev fv:=34905131040
abbrev fw:=1090785345
abbrev fx:=4363141380
abbrev fy:=0x7ffffffffffffffffffffffff
abbrev fz:=258048
abbrev ga:=16515072
abbrev gb:=0x7fffffffffffffff
abbrev gc:=51254587439
abbrev gf:=0xfffffffffffffffffffffffff
abbrev gg:=46892497643
abbrev gh:=46892497600
abbrev gi:=0x7ffffffffffffffffffffff
abbrev gj:=0xffffffffffffffff
abbrev gk:=17452565520
abbrev gl:=0xffffffffffffffffffffffffffffffffff
abbrev gm:=51266718703
abbrev gn:=49085153325
abbrev gp:=59992968695
abbrev gq:=41886317031
abbrev gr:=50164064302
abbrev gu:=0xfffffffffffffffffffffffffffffffffff
abbrev gv:=0xffffffffffffffffffffffffffffffffffff
abbrev gw:=0x5e351e81220638c0806985614df5a2
abbrev gx:=42540466215
abbrev gy:=0x20820820820820820820820820820820820820
abbrev gz:=0x820820
abbrev ia:=49073541165
abbrev ib:=58902408630
abbrev ic:=42540625920
abbrev ie:=49085156160
abbrev ig:=39728599077
abbrev ii:=0x820820820
abbrev ij:=0x7ffffffff
abbrev ik:=50478379055
abbrev il:=49085340480
abbrev im:=49085156205
abbrev ip:=42530402343
abbrev iq:=41886157287
abbrev ir:=58888252854
abbrev it:=50163878830
abbrev iu:=0xfffffffffffffff
abbrev iv:=47982837804
abbrev iw:=25087968704
abbrev ix:=0x820820820820820820
abbrev iy:=58902187446
abbrev iz:=44023582761
abbrev ja:=13864661152
abbrev jb:=57996217782
abbrev jc:=0x20820820820
abbrev jd:=41439723558
abbrev je:=39738298405
abbrev jf:=37664981007
abbrev jg:=33814218688
abbrev jh:=13589606432
abbrev ji:=40349356032
abbrev jj:=0x20820820
abbrev jk:=46903769792
abbrev jl:=46892494891
abbrev jm:=41439881638
abbrev jn:=41439879206
abbrev jo:=0xfffffffff
abbrev jp:=0x820820820820820
abbrev jq:=58902408576
abbrev jr:=54854815583
abbrev js:=13558349856
abbrev jt:=0x20820
abbrev ju:=721599211
abbrev jv:=40802344998
abbrev jw:=732868651
abbrev jx:=41439879168
abbrev jy:=49073356845
abbrev jz:=44034162729
abbrev kc:=43620761640
abbrev kd:=0x820820820820820820820820820
abbrev ke:=0x820820820820820820820820820820820
abbrev kf:=596377635
abbrev kg:=41886314535
abbrev kh:=37597874763
abbrev ki:=10905191040
abbrev kj:=0x5e351e81220638c0806985a189528940f10371b4df
abbrev kk:=0x20820820820820
abbrev kl:=688033833
abbrev km:=587345955
abbrev kn:=56707203124
abbrev ko:=56707203072
abbrev kp:=54854683991
abbrev kq:=48330178605
abbrev kr:=45801971754
abbrev ks:=23628178816
abbrev kt:=9294622880
abbrev ku:=5138284704
abbrev kv:=49085153280
abbrev kx:=49073541120
abbrev ky:=46892494848
abbrev kz:=42540628416
abbrev la:=37674814287
abbrev lc:=37597874752
abbrev ld:=35526803469
abbrev lf:=22906404864
abbrev lg:=13591904416
abbrev lh:=688033792
abbrev li:=323749056
abbrev lj:=7635496960
abbrev lk:=5370040320
abbrev ll:=47982840620
abbrev lm:=46903593664
abbrev ln:=46892321515
abbrev lp:=45097328682
abbrev lq:=36574461966
abbrev lr:=23628088704
abbrev lu:=13589602336
abbrev lv:=0x7fffffffffffff
abbrev lw:=9294622848
abbrev lx:=0xfffff
abbrev ly:=0x5f35920b5170a380539d69128659211e88041870c0e13db
abbrev lz:=0x6301708b0d110511d7de7d280684c8800583608543883ce4020da6610550c96cf70311b4df64704d58189910a710
abbrev ma:=920350134
abbrev mb:=58902405120
abbrev md:=58902183990
abbrev me:=56706990132
abbrev mf:=47256174636
abbrev mg:=44722028544
abbrev mh:=41439725952
abbrev mi:=38168309795
abbrev mj:=23991420288
abbrev ml:=20486554944
abbrev mm:=16361718720
abbrev mn:=0x7d778b89180585d1d228c20025805410e0da65570f58d
abbrev mo:=0x1a32172512851dd81284c8807d854e5824da40335b701
abbrev mq:=637689894
abbrev mr:=630607872
abbrev ms:=0x69808051e38c8122065e34df71b1035a140f895289
abbrev mt:=53764295958
abbrev mu:=44722031168
abbrev mv:=41876093415
abbrev mw:=37674942464
abbrev mx:=37591058759
abbrev my:=21480161280
abbrev mz:=16110060480
abbrev nd:=7635468288
abbrev nf:=5138112672
abbrev ng:=738377772
abbrev nh:=596379840
abbrev ni:=56707206400
abbrev nj:=5453905920
abbrev nl:=4295258272
abbrev nm:=40359055360
abbrev nn:=39738298368
abbrev np:=39738146853
abbrev nq:=37591056399
abbrev nr:=35517497357
abbrev ns:=25088062912
abbrev nt:=25087967232
abbrev nv:=23997186048
abbrev nx:=13589545120
abbrev ny:=13556043808
abbrev nz:=12887322656
abbrev oa:=0xffffffffffffffffffffffff
abbrev ob:=596520960
abbrev oc:=732695275
abbrev od:=698613760
abbrev oe:=630456320
abbrev og:=57996438966
abbrev oh:=56720621568
abbrev oi:=51254397935
abbrev oj:=50164064256
abbrev ok:=49404185518
abbrev ol:=47994372140
abbrev oo:=47994372096
abbrev oq:=47982837760
abbrev os:=42540468672
abbrev ot:=39738146816
abbrev ou:=37674811399
abbrev ov:=37664980999
abbrev ow:=35526937408
abbrev ox:=306709632
abbrev oy:=13558403072
abbrev oz:=13558349824
abbrev pa:=0xcc11815208605e55159d50b4e36cf10371b59568966171038a36264d80768e
abbrev pb:=10385895
abbrev pc:=0xffffffffffff
abbrev pd:=0x820820820820
abbrev pe:=0x69808038c20651e8125a24df5615e3
abbrev pf:=0x5e351e81220638c0806985a189528940f10371b89f59328740d1017195a2
abbrev pg:=0x4a079430e61a0021885e35614df5a2
abbrev ph:=0x2027e34d735165d1c504b243180284
abbrev pk:=784001966
abbrev pl:=4865683456
abbrev pm:=4865654816
abbrev pn:=4865421344
abbrev po:=187433664
abbrev pp:=0xffffffffffffff
abbrev pr:=0xffffffff
abbrev ps:=58888252800
abbrev pt:=57996435456
abbrev pu:=47994374912
abbrev pv:=46903590955
abbrev pw:=46171077355
abbrev px:=44711451200
abbrev py:=41886316992
abbrev ra:=41886314496
abbrev rb:=39728447525
abbrev rc:=38177484800
abbrev rd:=16361717760
abbrev re:=11814044352
abbrev rf:=0x89f59328740d101719
abbrev rg:=817889328
abbrev rh:=805503024
abbrev ri:=7518056896
abbrev rj:=4601413760
abbrev rk:=13110450
abbrev rl:=0x7e34d734b0511c565d30600c38808e3c90cf04704d40a110
abbrev rm:=0xa351720b69180539d01e60c0e16cf11f59328770d881419
abbrev rn:=0xa316011e0220e105f20b28669174e70c6106cf64d517592
abbrev ro:=9850917
abbrev rp:=9175075
abbrev rq:=66521911357
abbrev rr:=58902187392
abbrev rs:=51266715695
abbrev rt:=50478189551
abbrev ru:=50175937454
abbrev rv:=4793472
abbrev rx:=46892318763
abbrev ry:=42540468711
abbrev rz:=40802347392
abbrev sc:=40358903808
abbrev sd:=38654708004
abbrev se:=38168312000
abbrev sf:=37590927687
abbrev sg:=35526806349
abbrev sh:=35526806336
abbrev si:=29451093696
abbrev sj:=23997276160
abbrev sk:=21810462720
abbrev sn:=20486555456
abbrev so:=15267266560
abbrev sp:=14180156224
abbrev sq:=13962052416
abbrev sr:=13962051584
abbrev ss:=13555990560
abbrev su:=13327663232
abbrev sv:=11998593035
abbrev sw:=11998593024
abbrev sx:=11995755200
abbrev sy:=10737459840
abbrev s2:=920346678
abbrev s3:=903303221
abbrev s4:=688036457
abbrev s5:=170394240
abbrev s6:=13844532
abbrev s7:=0x7d38d71887944a000261a30e24a8565620c46dc3d0
abbrev s8:=0x69808038c20651e8126dc0c43d024a5628564df5e3
abbrev s9:=0x4585c08de74c1522c639a5023594c13db54341c584
abbrev ta:=7518056448
abbrev tb:=7518028224
abbrev tc:=7516221888
abbrev td:=5100355584
abbrev te:=4601507968
abbrev tf:=4295229600
abbrev tg:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev th:=0x259e49e28e38e38e39249249659659669a8a28
abbrev ti:=0x1041040040000000041000001040000001001
abbrev tj:=0x1041040001040040040040041000041040000
abbrev tk:=0x1040000000040001000000040000001000040
abbrev tm:=0x1000000000040000000000000000000040041
abbrev tn:=58888031670
abbrev tp:=57811402805
abbrev tq:=57811402752
abbrev tr:=55848209716
abbrev ts:=55629843699
abbrev tu:=53754334486
abbrev tv:=51130368
abbrev tw:=51118083
abbrev tx:=46892321472
abbrev ty:=45097159296
abbrev tz:=44711448617
abbrev ua:=44711448576
abbrev ub:=40802347430
abbrev uc:=39738149221
abbrev ud:=39268122624
abbrev ue:=39258687744
abbrev uf:=37606787648
abbrev ug:=36574464262
abbrev uh:=36574333710
abbrev ui:=35443048453
abbrev uj:=30072111104
abbrev uk:=23991510400
abbrev ul:=16361718735
abbrev um:=11995710144
abbrev uo:=11995709451
abbrev uq:=0x75914144d2c78df5d375b14344f2c98e15d5
abbrev ur:=0x7456006826c3641704
abbrev ut:=920346624
abbrev uu:=872628276
abbrev uv:=869010675
abbrev uw:=855850227
abbrev ux:=707047456
abbrev uy:=698613801
abbrev uz:=596379875
abbrev va:=587345920
abbrev vb:=323747859
abbrev vc:=0x40041000000000000000041041000001001
abbrev vd:=0x40040000000000000000001040000001001
abbrev ve:=0x1000000000000001041000000000000041
abbrev vf:=0xa29a28a68a28a638e49259639259638a4
abbrev vg:=9296982144
abbrev vh:=6543114246
abbrev vi:=5133918368
abbrev vj:=4865417376
abbrev vk:=4295249952
abbrev vl:=0x40001001040000000000000040040000
abbrev vm:=0x1040001000000040000041001041000
abbrev vn:=25821195
abbrev vo:=1835456
abbrev vp:=0x8e38e38a29249a79a49a29e79e78a3
abbrev vq:=0x820820820820820820820820820820
abbrev vr:=0x7d38d71887944a000261a30e896855
abbrev vs:=0x69808051e38c8122065e34df5615a2
abbrev vt:=0x2e322019e2a21e125f04334f65b4d5
abbrev vu:=0x2e319e2201e14d57c934f04365b2a2
abbrev vv:=0x2142931921d62d725540d71989f101
abbrev vw:=0x10a00614775944d2c15d38df0c9088
abbrev vx:=0x41000000001001040000001000041
abbrev vy:=920350080
abbrev vz:=903086133
abbrev wc:=886259764
abbrev wd:=872628224
abbrev we:=869010624
abbrev wf:=855641331
abbrev wg:=834928689
abbrev wh:=834928640
abbrev wi:=801042479
abbrev wj:=681574440
abbrev wk:=596377600
abbrev wl:=587204835
abbrev wm:=562434048
abbrev wn:=323749075
abbrev wo:=323747840
abbrev wp:=208050
abbrev wq:=187432971
abbrev wr:=187432960
abbrev wt:=145635
abbrev wu:=119275520
abbrev wv:=57996217728
abbrev ww:=57982062006
abbrev wx:=56720834560
abbrev wy:=56707206452
abbrev wz:=55848422708
abbrev xb:=53764292608
abbrev xc:=53764164886
abbrev xd:=51606850816
abbrev xe:=51606847508
abbrev xf:=51539804208
abbrev xg:=51266908160
abbrev xh:=51254590447
abbrev xi:=51254590400
abbrev xj:=50175934510
abbrev xk:=46903767040
abbrev xl:=46182349504
abbrev xm:=45801974400
abbrev xn:=45801802410
abbrev xo:=45097331328
abbrev xp:=45097159338
abbrev xq:=44711280681
abbrev xr:=42530404800
abbrev xt:=42530402304
abbrev xu:=42530242599
abbrev xv:=41439881600
abbrev xw:=41439723520
abbrev xx:=40349204480
abbrev xy:=39738300736
abbrev xz:=39728601408
abbrev ya:=38177484835
abbrev yc:=37664852815
abbrev yd:=37597872139
abbrev ye:=37590141155
abbrev yf:=36574461952
abbrev yg:=36507353098
abbrev yh:=35442130977
abbrev yi:=34426847244
abbrev yj:=31632654365
abbrev yk:=27924104832
abbrev yl:=25776096768
abbrev ym:=25088062935
abbrev yn:=23997187456
abbrev yo:=23622411648
abbrev yp:=22906490880
abbrev yq:=19328926976
abbrev yr:=16357786560
abbrev yu:=15267267470
abbrev yv:=15036056448
abbrev yw:=13962051597
abbrev yx:=0x8618e29249659659659659a28a6
abbrev yy:=0x218629659e79e39e79e68a58a3
abbrev yz:=0x20820820820820820820820820
abbrev za:=0x1041000001000001041041040
abbrev zb:=9294622752
abbrev zd:=7635468295
abbrev ze:=7518028231
abbrev zf:=6543138816
abbrev zg:=5138112512
abbrev zi:=5138022560
abbrev zj:=5100355616
abbrev zk:=3222012096
abbrev zm:=13110400
abbrev zn:=11182122
abbrev zo:=0x218618a29249268a1924926
abbrev zp:=0x20820820820820820820820
abbrev zq:=0x1040000000001040001040
abbrev zr:=920128950
abbrev zu:=920128896
abbrev zv:=906194358
abbrev zw:=903303168
abbrev zx:=886263040
abbrev zy:=886259712
abbrev zz:=855850176
abbrev F2:=851971250
abbrev L0:=766955565
abbrev St:=749912108
abbrev aa0:=721599168
abbrev aa1:=704688288
abbrev aa2:=664535079
abbrev aa3:=637536678
abbrev aa4:=596520995
abbrev aa5:=391906752
abbrev aa6:=374957440
abbrev aa7:=184550091
abbrev aa8:=0xfffffffffffffffffffff
abbrev aa9:=9699365
abbrev ab0:=5768576
abbrev ab1:=1864128
abbrev ab2:=(iz,6)
abbrev ab3:=(lh,5)
abbrev ab4:=(ki,5)
abbrev ab5:=(jb,10)
abbrev ab6:=(ky,8)
abbrev ab7:=(ji,6)
abbrev ab8:=(gh,9)
abbrev ab9:=(jq,11)
abbrev ac0:=(kc,5)
abbrev ac1:=(jv,6)
abbrev ac2:=(jn,8)
abbrev ac3:=(jd,7)
abbrev ac4:=(iv,7)
abbrev ac5:=(ig,7)
lemma h9:a5.all (fun x=>(Nat.land x c7==x)&&(x != 0)&&(x != c7))=AC:=by decide +kernel
lemma i1:a5.Nodup:=by decide +kernel
abbrev bB:List (ℕ×ℕ):=[]
abbrev Zs:List (ℕ×ℕ):=[]
abbrev Zt:=[(rb,5)]
abbrev Zu:=[(jz,7),(rb,5),(mf,7)]
abbrev Zv:=[(ue,5),(mh,7),(oh,7),(wv,7),(yn,9)]
abbrev Zw:List (ℕ×ℕ):=[]
abbrev Zx:=[(ab0,5)]
abbrev Zy:=df
abbrev Zz:=dd
abbrev aA:=[(rp,5),(vo,5),(zk,5),(aa9,5),(yh,5),(ot,5),(5370019845,5)]
abbrev aB:=df
abbrev aC:=[(vo,5),(aa9,5),(ot,5),(rp,5),(ye,7),(ze,7)]
abbrev aD:=[(ue,5),(mh,7),ac3,(oh,7),(rr,10),(yn,9),(vh,5),(me,7),(mj,7),(nv,7),(41439725990,9),(56720621620,9),ab5,(tn,10),(md,10)]
abbrev aE:=[(oe,5),(wm,5)]
abbrev aG:List (ℕ×ℕ):=[]
abbrev Oh:List (ℕ×ℕ):=[]
abbrev Oi:List (ℕ×ℕ):=[]
abbrev Oj:=[ac0]
abbrev Pt:List (ℕ×ℕ):=[]
abbrev Ok:=[(ud,5),(ko,6)]
abbrev Ol:=[(ox,5),(zm,5)]
abbrev Om:List (ℕ×ℕ):=[]
abbrev Qx:=[(ko,6)]
abbrev On:=[(jd,8),(vh,5),(ue,5),(15270937472,9),(15270936590,8),(ol,9),(pu,8),(sd,5)]
abbrev Oo:List (ℕ×ℕ):=[]
abbrev Op:=[(nv,6),(lf,6)]
abbrev Oq:=[(ox,5),(zm,5),(wh,5),(li,7)]
abbrev Os:=[(rv,5),(my,5),(yo,6)]
abbrev Ot:=[(lk,5),(ab1,6),(nm,8),(xv,9),(lj,9),(ri,9),(604129536,5)]
abbrev Ou:=dh
abbrev Ov:=[(xw,5),(637689856,5)]
abbrev Ow:=[(va,5),(ji,7),(nd,8),(ob,8)]
abbrev Ox:=[(it,11)]
abbrev Oy:=[(im,12)]
abbrev Oz:=[(46903593707,12)]
abbrev Pa:=[(oc,11)]
abbrev Pb:=[ac3,(kf,7),(nd,8),(sc,8),(np,8)]
abbrev Pc:=[(gx,11)]
abbrev Rj:List (ℕ×ℕ):=[]
abbrev Qw:List (ℕ×ℕ):=[]
abbrev Rw:=[(wq,5),(uo,4)]
abbrev Mu:=[(mu,7),(pu,7)]
abbrev Mv:=[(oq,5),(od,5)]
abbrev Pd:=de
abbrev Pe:=de
abbrev Pf:=[(kf,8)]
abbrev Pg:=[(aa2,9)]
abbrev Ph:=dd
abbrev Pi:=[(wk,5),(wu,5),(oe,5),(kf,7),(zd,7),(rp,5),(aa9,5)]
abbrev Pj:=[(lk,5)]
abbrev Pk:=[(lj,9)]
abbrev Pl:=[(rk,8)]
abbrev Pm:=[(lj,9)]
abbrev Pn:=de
abbrev Po:=[(664694784,9)]
abbrev Pp:=[(ob,7),ab7,(mr,6),(wk,5),(lk,5),(oe,5),(tv,5)]
abbrev Pq:=[(mm,10)]
abbrev My:=[(mu,7),(sp,7)]
abbrev Mz:List (ℕ×ℕ):=[]
abbrev Pr:=[(783813550,9),(os,10),(kf,7),(iq,10),(mf,6),(od,5),(nj,5),(zk,5),(uz,9),(tw,5),(yh,5),(s5,5),(uy,7),(po,7),(gx,10),(ul,11),(im,11)]
abbrev Ps:=[(kl,7),(ng,7),ac4,(iz,7),(ji,7),ac5]
abbrev Pu:=[(mq,6),(jd,6),(jx,6),ac1]
abbrev Pv:=[ac0,(lp,6)]
abbrev Pw:=[(oq,5),ac2,(kr,8),ac4,(ng,7),(jv,7)]
abbrev Px:=[(rh,5),(rg,5),(s6,7)]
abbrev Py:=[(km,8),(ia,10),(gr,10),ac5]
abbrev Pz:=[(wd,5),(sk,5)]
abbrev Qa:=[(rh,5),(xf,5),(uu,7),(ko,7)]
abbrev Qb:=db
abbrev Qc:=[(ua,6)]
abbrev Qd:=[ab2,(kl,7),(ng,7),(kx,8)]
abbrev Qe:=dj
abbrev Qf:=[ac3]
abbrev Qg:=[(jv,7),(mq,6),(xu,8),ac5]
abbrev Qh:=[(jd,8)]
abbrev Qi:=[ac1,(jx,7),(mq,7),(ig,6)]
abbrev Qj:=[(jx,8)]
abbrev Qk:=[(xt,9)]
abbrev Ql:=[(jx,7),(xx,5),ac3]
abbrev Qm:=dk
abbrev Qn:=[(km,8)]
abbrev Qo:=dq
abbrev Qp:=[(jx,6)]
abbrev Qq:=[(oj,7),ac1,ab2,(km,7),(ng,7)]
abbrev Qr:=[(me,6),(rh,5)]
abbrev Qs:=db
abbrev Qt:=di
abbrev Qu:=dq
abbrev Qv:=dj
abbrev Qy:=[(s6,7),(vz,7),(ro,7)]
abbrev Qz:=dj
abbrev Ra:List (ℕ×ℕ):=[]
abbrev Rb:=[(iz,8)]
abbrev Rc:=dk
abbrev Rd:=[(jy,7),(jv,7),(iz,7)]
abbrev Mq:=[ac2,ac5]
abbrev Mr:=[ab7,(ig,6),ac2,(km,6),(mi,7)]
abbrev Re:=[ac4]
abbrev Rf:=db
abbrev Rg:=[(50163875886,9)]
abbrev Rh:=[(jd,8)]
abbrev Ri:=[ac1,ac3,(vh,5),ac4]
abbrev Rx:=[(km,6),(wt,6),(wl,5),(wf,7)]
abbrev Mg:=[ac3,(ip,9),ab2,ab7,(jy,8),(rx,7),(jl,9)]
abbrev Mh:=di
abbrev Rk:=[(ta,6),(nn,5)]
abbrev Rl:=[ab3,(kr,8)]
abbrev Rm:=db
abbrev Rn:=[(ng,7),ac4,(kr,8),(oj,7)]
abbrev Ro:=[(jx,8)]
abbrev Rp:=[(jd,6),(mq,6),(iv,6),(kr,8),(so,5),(jx,6)]
abbrev Rq:=[(jy,7),ab3,(ji,7),(16357785615,7),(jl,9),(gr,10)]
abbrev Mo:=[(kl,7)]
abbrev Sh:List (ℕ×ℕ):=[]
abbrev Nc:=[(s4,7),(174762,6),(aa0,7)]
abbrev Nd:=[(s4,7),(174762,6)]
abbrev Rr:=[ac2,ac1,(jd,6),(mq,6),(zf,5),(jl,9)]
abbrev Rs:=dk
abbrev Rt:=di
abbrev Ru:=[(ng,7),(kl,7)]
abbrev Rv:=[(jy,8)]
abbrev Mp:=[(ji,7),ab3]
abbrev Nf:=[ac5,(iz,7)]
abbrev Sa:=[(mr,6)]
abbrev Ng:=[ab7,(kl,6),(iv,6),ab2,(jy,7),(kx,7)]
abbrev Ry:=[(ia,9),ab7,(ip,9),ab3,ab2,(kl,6),(uo,4),(rx,7),(jy,7),(jl,9)]
abbrev Rz:=[(ua,6)]
abbrev Sb:=[ac2,(lp,6),(iv,6),(kr,7),(oj,7)]
abbrev Sc:=[(kx,8),ab6,(kl,6),ab2,ac0,(oj,7),(gr,9)]
abbrev Sd:=[ac2,ab7,(ia,9),(jx,6),(lp,6),(iv,6),(kl,6),(15267266574,5)]
abbrev Se:=[(jd,6),(rg,5)]
abbrev Sf:=[ab6,ab4,ab3,(xm,8)]
abbrev Sg:=[ab6,(sy,5),(sx,8),ab3]
abbrev Si:List (ℕ×ℕ):=[]
abbrev Sj:=[ab4,(sy,5),(aa0,7),(px,8)]
abbrev Sk:=[ab6,ab4,(sy,5),(46171077312,8),(tx,8)]
abbrev Sl:=[ab4,(ua,6),ab6,(sy,5)]
abbrev Ms:=dp
abbrev Mt:=da
abbrev Sm:=da
abbrev Sn:=[(pw,10)]
abbrev So:=dq
abbrev Sp:=[(ty,5),ab6]
abbrev Mi:=[(tx,8)]
abbrev Mj:=dl
abbrev Mk:=[(tx,8)]
abbrev Ml:=dl
abbrev Mm:=[ab6]
abbrev Mn:=[(um,5),(xo,5)]
abbrev Sq:=[(px,7),ab8,(wt,6),(ln,9),(ju,9)]
abbrev Sr:=[(jl,9),ab8,ab2,(mi,7),(ln,9)]
abbrev Ss:=[(um,5),ab8,(ju,9),(jl,9),ab3,(va,5),(rx,7),(uo,4),(aa7,4)]
abbrev Su:=[(kr,8),(kl,7),(iz,7),(mi,8)]
abbrev Sv:=[(jl,10),(ju,10)]
abbrev Sw:=[(mi,7),(ln,9),ab4,ab8,(lp,6),ab2]
abbrev Sx:=[(pw,10)]
abbrev Sy:=da
abbrev Sz:=da
abbrev Ta:=[(kr,7),(mi,7),(wt,6),(174762,6),ab2,ab8,(xo,5),(um,5),(xq,5),(wl,5),(s4,7),(ln,8)]
abbrev Tb:=[(rq,11),ab9,(pk,11),(iq,10),(jl,10),(gr,10),(kq,9),(s3,10)]
abbrev Tc:=[(sj,8),(ko,7),(my,5),(ut,8)]
abbrev Td:=[(uk,8),(ko,7),(sk,5),(yo,6),(19327427712,4),(wd,5)]
abbrev Te:=[(my,5),(rv,5),(ks,9),(sj,8),(ko,7),(sk,5),(aa6,8),(mb,10),(ps,10),(vy,10)]
abbrev Tf:=[(ma,12)]
abbrev Tg:=[(tr,7)]
abbrev Th:=[(rk,8),(rv,5),(lr,8),(tr,7),(wp,6),(wz,9),(ww,7)]
abbrev Ti:=[(iy,12)]
abbrev Tj:=[(jq,12)]
abbrev Tk:=[(og,12)]
abbrev Tl:=[(pt,8),(my,5),(ut,8),(nv,6),(zy,6)]
abbrev Tm:=[(rv,5),(my,5),ab9,ab5,(51552190512,5),(21480079380,5),(s2,10),(zy,6),(rg,5),(ox,5)]
abbrev Tn:=[(iy,12)]
abbrev To:=[(mi,7),(rc,7),(aa4,8)]
abbrev Tp:=[(tn,10)]
abbrev Tq:=[ac1,(ta,6),(je,8)]
abbrev Tr:=[(xv,9)]
abbrev Ts:=[(mq,8)]
abbrev Tt:=db
abbrev Tu:=[(rz,5),(ub,8),(mq,7)]
abbrev Tv:=[(wp,6),(xf,5),(uk,8),(uu,7),(57982283190,9),(jm,10)]
abbrev Tw:List (ℕ×ℕ):=[]
abbrev Tx:=[(872631604,8),(mj,6),(wp,6),(ni,8),(ww,7)]
abbrev Ty:=[(wy,9),(me,6),(kn,8),(rh,5),(sk,5),(zv,9),(ps,9)]
abbrev Tz:=[(vy,10),(my,5),(ut,8),(rg,5),(ox,5),(kn,8),(rv,5),(md,9),ab5,(57996435510,9),(wy,9),(ir,11)]
abbrev Ua:=[ac4,(mg,6),(oo,6),ac0,(wj,5),(so,5),ab4,(xn,9),(kv,9),(715655850,9),(rd,9),(sw,6)]
abbrev Ub:=[(xw,5),(ud,5),(xx,5),(sc,8),(nd,8),ac3]
abbrev Uc:=[(ok,11)]
abbrev Ud:=[(ok,11)]
abbrev Ue:=dh
abbrev Uf:=dh
abbrev Ug:=[(mg,6),(oo,6)]
abbrev Uh:=[(sq,5),(mu,7),(kv,8)]
abbrev Ui:=dp
abbrev Uj:=[(xn,9)]
abbrev Uk:=dp
abbrev Ul:=[(kq,9),(od,5),ac4,(oe,5),(uy,7)]
abbrev Um:=[(ll,7),ac0,ab4,(ty,5),(yu,7)]
abbrev Un:=dn
abbrev Uo:=dn
abbrev Up:=dn
abbrev Uq:=[(ol,9)]
abbrev Ur:=[(kv,8),(oo,6),(kq,8),ac0,(mg,6),(wj,5)]
abbrev Us:=[ab4,(s5,5),(sw,6),(mu,7)]
abbrev Ut:=[(ie,9),(it,10),ab4,(ty,5),(wj,5),ac0,(gn,10),(mg,6),(kq,8),(oo,6),(s5,5),(sw,6),(rd,8),(mz,8),(mm,10),(oc,10),(pv,9),(50175937408,9),(lm,9),(xj,9)]
abbrev Uu:=[(li,7)]
abbrev Uv:=[(ut,8),(uu,7),(rh,5),(s6,6)]
abbrev Uw:=[(aa6,8),(rh,5),(rv,5),(s6,6),(199728,5),(wd,5),(uu,7),(13315250,8),(s2,10),(vy,10)]
abbrev Ux:=[(gg,12)]
abbrev Uy:=[(rq,11),(wi,11),(ma,11),(mb,10),(nt,9),(mj,7),(tq,9),ab5,(os,10)]
abbrev Uz:=[(gc,11),(gg,11),(pk,11),ab9,(15267267456,7),ab5,(po,7),(mz,9),(si,10),(zf,5)]
abbrev Va:=[(ie,9),(kx,8)]
abbrev Vb:=[ab7,ab3,(lk,5),(ie,9)]
abbrev Vc:=[(ji,7),(ie,9)]
abbrev Vd:=[(nm,8)]
abbrev Ve:=dm
abbrev Vf:=[(sq,5),(mr,6),(nn,5),(px,7),(749914880,7),(sp,7)]
abbrev Vg:=[(mr,6),(nn,5),(kx,7),(ie,8)]
abbrev Vh:=[(ta,6),(kg,9),(je,8),(ab1,6),(tc,6),(ub,8),(ri,8),(9320675,8),(mv,9)]
abbrev Vi:=[(uv,10)]
abbrev Vj:=[(iy,11),(ts,11)]
abbrev Vk:=dc
abbrev Vl:=dg
abbrev Vm:=[(ry,11),(iy,11)]
abbrev Vn:=[ab5,(ry,11)]
abbrev Vo:=[(uz,9),ab5]
abbrev Vp:=dg
abbrev Vq:=dc
abbrev Vr:=dg
abbrev Vs:=dc
abbrev Vt:=dc
abbrev Vu:=[(tq,9)]
abbrev Vv:=[(ox,5),(nt,8)]
abbrev Vw:=[(lf,7)]
abbrev Vx:=[(vo,5),(wo,5),(lf,6)]
abbrev Vy:=[(nv,7)]
abbrev Kd:=[(aa5,8)]
abbrev Ke:=[(lf,6),(nv,6),(mj,6),(li,6)]
abbrev Kf:=[(jz,7),(mf,6)]
abbrev Kg:=[(jy,7),(ud,5),(od,5)]
abbrev Kh:=[(766771245,8)]
abbrev Ki:=[(kq,8)]
abbrev Kj:=[(jy,8)]
abbrev Kk:=[(jy,7),(mf,6),(jz,6),(yw,5)]
abbrev Kl:=[(pb,9),(mv,9)]
abbrev Km:=[(kg,9),(mv,9)]
abbrev Kn:=[(kg,9),(pb,9)]
abbrev Ko:=[(jv,7)]
abbrev Kp:=[(kg,9)]
abbrev Kq:=[(py,9)]
abbrev Kr:=dr
abbrev Ks:=[(nn,5),ac1,(ro,6),(rz,5),(wt,6),(py,8)]
abbrev Nb:=dm
abbrev Nj:=dm
abbrev Nk:=[(gn,10)]
abbrev Nl:=[(jz,6),(ll,7),(mf,6),(sq,5),(xq,5),(698616425,7),(mu,7),(sp,7),(pu,7)]
abbrev Mf:=[(gn,9)]
abbrev Kt:=[(aa3,5),(tp,9),(iw,9),(wl,5),(li,6),(wg,6),(jd,6),(mh,6),(me,6),(lf,6),(mj,6),(nh,6),(834931825,7),(wn,7),(uv,9),(zr,8),(iy,10),(937168375,10)]
abbrev Ku:=dr
abbrev Kv:=dd
abbrev Kw:=dd
abbrev Kx:=[ac5,(rb,5),(ro,7)]
abbrev Ky:=[(nm,9)]
abbrev Kz:=[(ob,8)]
abbrev La:=[(kl,6),(kf,7),(km,6),(9318435,7)]
abbrev Lb:=[(kf,8)]
abbrev Lc:=[(km,7),(ob,7),(tv,5),(kl,7)]
abbrev Ld:=[(ob,7),ab3,(tv,5),(rp,5),(kf,7),(va,5)]
abbrev Le:=de
abbrev Lf:=[(11998593728,9)]
abbrev Lg:=df
abbrev Lh:=df
abbrev Li:=[(iw,9),(mm,9),(re,6),(lf,6),(wu,5),(vo,5),(wr,5),(si,9),(yr,7)]
abbrev Lj:=da
abbrev Lk:=[(ji,7),(mh,6)]
abbrev Ll:=[(jz,7),(rx,7),(kf,7),(sv,7)]
abbrev Lm:=[(il,10),(gp,12),(rt,11),(L0,9),(ip,9),(ic,10),(gg,11),(16361717775,9),(uw,9),(oc,10),(jw,10),(66537652285,11),(jg,11),(798912,5),(kl,6),ab7,(ig,6),(wo,5),(wt,6),(jz,6),(tv,5),(km,6)]
abbrev Ln:=[(ic,10)]
abbrev Lo:=[(it,10)]
abbrev Lp:=[(gr,10),(rq,11),(ts,11),ab9,(pk,11),(869216307,10),(gh,10),(ir,11),(16361780160,11),(im,11)]
abbrev Lq:=[(sw,6),ab6,(mg,6)]
abbrev Mw:=[(ks,9)]
abbrev Mx:=[(uk,8),(tc,6),(lj,8),(ri,8),(yp,8),(323826880,7),(392000960,9)]
abbrev Lr:=[(ns,11)]
abbrev Ls:=[(jk,11),(gq,11),(sx,8),(sj,8),(56720834612,10),(jm,10),(je,8),(lj,8),(238609280,8),(596523235,10),(ym,12)]
abbrev Lt:=[(lf,7)]
abbrev Me:=[(lm,10)]
abbrev Na:=da
abbrev Nh:=[ab8,(2663040,5),(xl,9),(po,7)]
abbrev Ni:=[(nh,6),ab8,(2663040,5),(re,7),(mu,7),(lm,9),(xl,9)]
abbrev Lu:=[(mz,9),(im,10),ab9,(gg,11),(pk,11),(62292233914,10),(jk,11),(187433675,7),(yu,7),(sp,7),(tp,9),(ll,7)]
abbrev Lv:=[ab2,(zn,6),(kg,9),(ta,6)]
abbrev Lw:=[(jz,7),(jv,7)]
abbrev Lx:=[(jz,6),(mf,6),(zn,6),(sr,5),(41886154791,7),(ro,6)]
abbrev Ly:=[ac5]
abbrev Lz:=[(kq,8)]
abbrev Ma:=[(kg,9)]
abbrev Mb:=[(jz,6),(lp,6),(ig,6)]
abbrev Mc:=[(lp,6),(zn,6),(nn,5),(yw,5),(ig,6),(jz,6)]
abbrev Md:=[(yk,6),(60129771576,6),(lf,6),(aa4,8),ac2,(L0,9),(tp,9),(iw,9),(mm,9),(it,9),(66588500030,10),(gq,10),(66588503936,10),(il,10),(rq,11),(wi,11),(937390135,11),(gg,11),(pk,11),ab9,(gp,12),(255591360,7),(50478382016,10),(yr,7),ab8]
lemma b5:(((((((((((Z (a3 0x6017046c368074264548758a5495065c84cb6937166d575265461764d7106cf60c68e75161969875a79f81e8e0) tw 8915106 ea ec)&&(Z (a3 0x11b59941a89d2984040835013828052005153547d71d238f85124c88a8097c78488cb8c67a3) ab0 tw dy ea))&&((Z (a3 0x449618a31061c7a200349518930f61b7a1) vo ab0 ds dy)&&(Z (a3 0x60660c64764d68868e6c96cf70a71074b751) wu vo ds ds)))&&((Z (a3 uq) oe wu ds ds)&&(Z (a3 0x1815d05a6427e034e4d41c80db11c) rp oe ds ds)))&&((Z (a3 0x44c8c07581525c62de39180569d09750b22384385584988489688a38d50169921380709f) rb rp dt ds)&&(Z (a3 0x52354b4d148559d69e5926c664c6007188487ce68289a1cf6c329b641419704) nj rb dx dt)))&&(((((Z (a3 0x3938126962170957cc6501d104f21a1d98d875c2dd15b8e21a30212ca109144) ot nj dz dx)&&(Z (a3 0x8d47d381279689785588e7cd8cc81079184f2da1d921819c29d25b16005f09e0221230e108804700610a14b0c9102140) sd nj dw dx))&&((Z (a3 0x7456826007046c364175168e60c7106cf64d) ue sd dw dw)&&(Z (a3 0x1a379730b61148501d31e19260600c1e07d434864e4c205a3611d564904f7c34db65f3530472a229640a710704) nh ig ds dt)))&&((Z (a3 0x44a35c3c43163a25c64d854051e7476c169f2452230a1) nh nh dx ds)&&(Z (a3 0x4d73517e365d0c904b00608810a147) kf nh dx dx)))&&((Z (a3 0x31619461779501345c2da8db15928e88f10d1c27c3809) kf kf ds dx)&&(Z (a3 pe) jd kf dz ds))))&&(((((Z (a3 0x85478e8da8827c86d761170564b48f5834c940034689f59340d719101107284) me jd dw dz)&&(Z (a3 0x8a328b5855024805c45434c15d150e48c59054f4cd71d597) oh me dw dw))&&((Z (a3 0x7e22142d71921d629325565c044350) mh oh dw dw)&&(Z (a3 0x7e27e11ca1c904404335034f65c65b4d64d5) jd me dw dw)))&&((Z (a3 0x7e38977cb79180585d4de59288658c5005581e02947c888e7c225a3614154c958f88359b05f11328d899716) wv uc dw dt)&&(Z (a3 0x2d744b1923068602543c854e0c26da3d53c91d334729640a) jz ig dt dt)))&&((Z (a3 0x5e32d744b51e21238680c0806985602543c884e0c26da3e13d53c94df1d33475a229640a) mf ig dt dt)&&(Z (a3 pa) uz kq dx dt))))&&(((((Z (a3 0x7947d38128d689785530e45061a75c02005f09e1621230e11882ca002144) yn uz dw dx)&&(Z (a3 0x1c31b19979a49d4032818825852963551d37d41d719229044f2cd8ce1d118c1c98488e18df) wk wm ds ea))&&((Z (a3 0x89608020681269851e38c8d77d3855) xw wk dz ds)&&(Z (a3 0x7d48ce85a7828887a30571510dd00510b7e14d504f4db4835897de65264c4d84c070635305940741611011c) vh ot dw dz)))&&((Z (a3 0x7947d38128d689785580e7cd78c8908d184f61a75c7a08e21882ca002144) mj nh dw dx)&&(Z (a3 0x7e37de4d74d21cb1c665d65804504035134c) nv oh dw dw)))&&((Z (a3 0x8558d78127948967d384f8d178c80e8907cd81e698206080) 41439725990 uz dw dx)&&(Z (a3 rl) mz kq ed dt))))&&((((((((Z (a3 0x80751369f20109938d8cb7637456880a078661e60084a5566e22440dc3d06c90e1) nt mz dz ed)&&(Z (a3 uq) tq nt dz dz))&&((Z (a3 0x8d484e89a7827c855159d4854cb41b303349118046299) 56720621620 tq dw dz)&&(ee.all (fun a=>dy.contains a))))&&((Z (a3 0x85e5522463cc0c06d88a159528940f10371b) tb lr en ee)&&(Z (a3 0x5f20b5170a380569d39101e1220e1) rk lr ee ee)))&&((Z (a3 0x3cc8406d85520c625e39180569d51708b22340f88371b5951092a138d20169951380709f) np rk er ee)&&(Z (a3 0x1425d42c844e75a8e0) zm ab0 dy dy)))&&(((((Z (a3 0x4d434e7da81979889c8dd85b1e021f19e2a22e32611c8042) zk nj dx dx)&&(Z (a3 0x59c55b49951a5dd4d800130d18779f) tw tw dx ea))&&((Z (a3 0x38d08169951320781f) aa9 rp ds ds)&&(Z (a3 0x54c5c05984c651e0d111d04b0a341b3493a164a6a238d0816995137c781f808) yh rp dx ds)))&&((Z (a3 pg) ot ot ds dz)&&(Z (a3 0x9a05901811c15d0db08804700610a14b0c9) 5370019845 nj dx dx)))&&((eh.all (fun a=>ds.contains a))&&(eh.all (fun a=>dx.contains a)))))&&(((((Z (a3 0x2e325e5528463cc0c06d81e04d47c834e04265a2a159588940f10371b2a2) tb lr ek ee)&&(Z (a3 0x1a301778b31148561d1e00547c834e4c265a7e14d51c934f04365b1df0532a2116) ye uc ds dt))&&((Z (a3 0x3db8593dc25855a0dd32179f26219e4a00233551933161d219405740f24d28c28e11128920608b103001080) zd wv ds dw)&&(Z (a3 0x19818c21a20e29c2901d91cd25b24f2dd2d1) ze zd ds ds)))&&((ds.all (fun a=>a==fr||ek.contains a))&&([63,4032,ga,fr].all (fun r=>(fr::[63,4032,ga]).contains r))))&&((ds.all (fun a=>a==ga||eh.contains a))&&([63,4032,ga].all (fun r=>(ga::[63,4032]).contains r)))))&&(((((ds.all (fun a=>a==63||er.contains a))&&([63,4032].all (fun r=>(63::[4032]).contains r)))&&((ds.all (fun a=>a==4032||en.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&((Z (a3 0x71810040c28689e592) jb iq dy ds)&&(Z (a3 0x7c48168ca85079c0931470cd01939544931b6927465c8) jb jb dw dy)))&&((Z (a3 0x5328b1178a358571d4110940120d5) tn rr dw dw)&&(Z (a3 0x7e34d704b1d134565d00600c08808e0c90cf34704d10a110) md rr dw dw)))))&&((((((((h8 iy 11 14 ez)&&(ez.all (fun a=>dw.contains a)))&&((Z (a3 0x5d81408de44c7522c651a4d955b59c) oe oe dt ds)&&(fb.all (fun a=>dt.contains a))))&&((fb.all (fun a=>ea.contains a))&&(Z (a3 0x540931521160170d564e68d74c7106116cf09a05901811c15d0db0a005f01e1221630e104808714610a00b0c9) kf mr eh fb)))&&((Z (a3 gw) jd kf em eh)&&(Z (a3 0x1442ca7565dc8e24501402c65d27588de44c6947576536d5) oq uj dt dy)))&&(((((Z (a3 0x6946537526167176d544c45071875c8de8e22c62ca140144) ud nj ea dx)&&(Z (a3 0x4e37d734b0511c565d7de4d20461cc3406584e07d41c834e04265a5a189540910f28371b34704d10a110) li iv ed dt))&&((Z (a3 0x4875df50159954d78b80589d85100811a0ce29824c6d0) li li dx ed)&&(Z (a3 pf) wg iv a5 a5)))&&((Z (a3 0x2841802021c504b4d765d7e3351243) li wg a5 a5)&&(Z (a3 0x71688a71008169380750d39921f08339520968f51b8211407528c65cc4582de808457751) ko li a5 a5)))&&((Z (a3 0x5d455674e64d60c6d069170f8da7d979885c81d89b16005f01e0e20a312108804700610a14b0c91420c4) ol wx em fb)&&(Z (a3 0x4d74d24d635134c3507e37de7e265d65865c0c904b14608800a107105040) 15270937472 ol em em))))&&(((((Z (a3 0x7a319700b61148531d0120068602540c86ce5423da0d50c91d304764d29610a710) lk kc ds dt)&&(Z (a3 0x71810040c28689e592) my lk dy ds))&&((Z (a3 0x88a41c7863180427c84d435a1e064e0451cb4d765d7e33517c73598493db) ox my dy dy)&&(ej.all (fun a=>dy.contains a))))&&((Z (a3 0x2e01e319e2a221f2615d44d71c81cb45a35d31841c3993db3423853004044413c3) pt zu ej ej)&&(Z (a3 0x3950972126948166930d124c6ce8506cd6e10631de6607e269f0db15d2d815a05c09900b0081ca007105042) 15270936590 pt em ej)))&&((Z (a3 0x3952170926948166932510cc6ce8506cd2612e315e7602e221f0db19d01801a15c09928b106148107105040) pu pt em ej)&&(Z (a3 0x7977cb89180585d4c658c50055804810e0da64970f28d) iv iv dw dt))))&&(((((Z (a3 0x4a05235de5a24df5615d449718818b61a61d00200530e311) re yv a5 a5)&&(Z (a3 0x10028640c59271889e10228840e59471a8a0) yk re a5 a5))&&((Z (a3 0x48431600a19061c7a25c14531472cd7598df50339508920f69b8213001924422d45c814e75a8e0) ig yk a5 a5)&&(Z (a3 0x8605542483ce0c26da) iz ig a5 a5)))&&((Z (a3 0x40c10071859288629e8cb34f04365b4d57c91e1808) wp iz a5 a5)&&(Z (a3 0x18a61c3100044967a2) wt wp a5 a5)))&&((Z (a3 0xa321e6a23a151f00b60a3094871056826007044035814116d054d71d5d9597) jy ni a5 a5)&&(Z (a3 pf) vz jy a5 a5)))))&&((((((((Z (a3 0x6dc55b3d90da85d2580c45033818052003d64d53533947d71d235089128c84a7c98878088cb8c67e27e17a3) yu vz a5 a5)&&(Z (a3 0x7977cb89180585d7de1921c628c20025821404810e0da25564970f1d358d296) ll jy a5 a5))&&((em.all (fun a=>dw.contains a))&&(Z (a3 0x1d51972522d429621304f0110cc14e11008d6616236de76072269f09b0dd05801a11c15900908b14604810a0c7043005040042) kz ru fb em)))&&((h8 kz 11 14 fb)&&(Z (a3 vs) lk lk dz ds)))&&((Z (a3 0x5984c054c5c651e89a7c284e8c86446d074a0cd147449) sr lk dx ds)&&(Z (a3 0x59559759440f41140e7216e361e7606a265f69b71d28928b288103105102) wh sr dx dx)))&&(((((Z (a3 gw) oo mg du du)&&(Z (a3 0x7948ce7da8428888a31972d11dd24528b8a131528f35b28340918c4d81805861cd1c1707284) tc oo dv du))&&((Z (a3 0x5e34a051e5a25614df1885c55024805845434c130e5dd49a51859c55b4d9) ab1 tc dv dv)&&(Z (a3 0x6a372061e7626e165f20b2887057426006846c364151158e48c5d054f4cd597594) lf ig a5 a5)))&&((Z (a3 0x4d804034c1c67de65251a59c55b5dd) nv lf a5 a5)&&(Z (a3 0x3c435630a39039c46254148750d5195df6c351560968f39b76160020c2182de382160745751) 13315250 nt dv dy)))&&((Z (a3 0x400318a18949649531030f61c61b7a27a1) 9320675 13315250 dv dv)&&(Z (a3 0x6006816426c37047457868077c884988a8cb38d513) nm 9320675 dv dv))))&&(((((ej.all (fun a=>dx.contains a))&&(Z (a3 0x1a32172512851dd81284c8807d854e5824da8a15952890cf10305b04d701110) xv we el ej))&&((Z (a3 0x41c31835945d3db39a) rv ox dy dy)&&(Z (a3 0x89e28610040c718592) yo tc dv dv)))&&((ef.all (fun a=>dy.contains a))&&(ef.all (fun a=>dv.contains a))))&&((Z (a3 0x4a079430e01a1826085e315d2c55610db24359e89240c1182807064df0591c15a2) lj ks el ef)&&(Z (a3 0x5e355e8522463cc0c06d88605542483ce0c26da5a189528940f10371b4df) ri ks el ef))))&&(((((Z (a3 0x4543533923164173d540e44c2da1d921819c29d25b2a01df2de2221a32611882862ca142140144) 604129536 nj dv dx)&&(el.all (fun a=>dz.contains a)))&&((el.all (fun a=>dv.contains a))&&(Z (a3 0x2841ca2162dc1a22501807c68128d884c2024c85da54e1c504b4d71dd7e30d16476cd2436c9) rs kz fa el)))&&((Z (a3 0x449618a31079c6220c15532473cd8596df00349518930f61b7a108051220638c81869e81a8dd) wo uj ds dy)&&(Z (a3 0x6dc0c43d024a862556) wr wo ds ds)))&&((Z (a3 0x48c1412c75cd4537598df1422c844e5d475a8e054f1442ca5d045675c8e2) lh wr ds ds)&&(Z (a3 0x34f04365b4d51c97e135004465c4d61ca7e2) va lh ds ds)))))=AC:=by decide +kernel
abbrev q5d:=E (E (G b5))
abbrev q5h:=N (F (E (E b5)))
abbrev q5i:=F b5
abbrev q5p:=G b5
abbrev uF:=E b5
abbrev yE:=H b5
abbrev uS:=N q5d
abbrev uV:=E q5i
abbrev uW:=G q5i
abbrev uX:=O q5d
abbrev rC:=F q5i
abbrev vD:=G q5p
abbrev wA:=O (H (E q5p))
abbrev wF:=H q5i
abbrev wG:=H q5p
abbrev xD:=H uF
abbrev xG:=F q5p
abbrev xZ:=O (G uV)
abbrev yA:=O (E uV)
abbrev qY:=H yE
abbrev qZ:=F yE
abbrev yV:=E yE
abbrev yW:=G yE
abbrev yX:=G rC
abbrev yZ:=F uF
abbrev zA:=G uF
abbrev zR:=N (F wF)
abbrev zS:=F uW
abbrev zT:=O (H uW)
abbrev zU:=E uF
abbrev zV:=O (F wG)
abbrev zW:=O (F vD)
abbrev rR:=E q5p
abbrev qp:=N (H vD)
lemma b7:(((((((((((Z (a3 0x6236d764b69174571d8527c680c6008983d434868241a4c96c359b641299704) ji ig ea dt)&&(Z (a3 0x59240c21a1d929819c2dd25b89e100) nd lr es ee))&&((Z (a3 0x7d87808de84c8128861dd8852e325121728b05a2828a00ce2941087c11df6cd1d3707843261255409884296) ki va dw ds)&&(Z (a3 0x52022309e3a269f52149419701231661309518814644a74714909a15d0d83dc6d901b3024451004043c13833cc350) oq ki dz dw)))&&((Z (a3 0x3a03944634573617d54cf65b0431c94de3527cc6580401c6422416) 637689856 oq dz dz)&&(eo.all (fun a=>dz.contains a))))&&((Z (a3 gw) ob jx es eo)&&(es.all (fun a=>ds.contains a))))&&(((((es.all (fun a=>ea.contains a))&&(Z (a3 0x540d315201609711564e6cd74c61069170f7da8598d879c81d89b1e025f2de1a22232a10c810708614a04b009) it ic ez es))&&((Z (a3 0x547d31d23567d765510e88d28c89170f0da85925885d1608df2de08814708610a04b0c9002) im oi fd ez)&&(Z (a3 0x7947d38128968d785530e61a188002) 46903593707 ru eh em)))&&((Z (a3 0x2d42531d221619729574e6cd64c69061170f19a2992582dc1dd21b1600df05e0a20231212482c72462ca0021010c0144) oc ic fm es)&&(Z (a3 0x44c7401588d25c62de35164505d7d74cb1e36c385584939068409c81650a222641214808) nd rk ex ee)))&&((Z (a3 0x5864035e1cc7d24c615d4632d12d70da6c23e024e8545481df4cd11b70342128f89558911c5a2590296) sc rk ex ee)&&(Z (a3 0x1c04c634c7d265805e4c17c72c25c844e8d475a1602435498555c48ca45015675c2e28c58cb8d7) np lr ex ee))))&&(((((ex.all (fun a=>dz.contains a))&&(ex.all (fun a=>dx.contains a)))&&((Z (a3 gw) od oq dt dt)&&(Z (a3 0x6dc0c43d024a862556) wq vb a5 a5)))&&((Z (a3 0x6580404de34c1d27c65e32d765a0421e034e7d44c85612555a2296) 37590282240 xz a5 a5)&&(Z (a3 0x2552d71d219429621334c34e2612e321e1e02a219f25b2dd19821a29c1d91c61c8040042) 10119552 37590282240 a5 a5)))&&((Z (a3 0x4c15845035c05424852092c664d71068f74c6ce6118218de) aa7 10119552 a5 a5)&&(Z (a3 0x78678c7920c184724d3d36d955f80880e81454984f88a8908968cb8d18d7) uo aa7 a5 a5))))&&(((((Z (a3 0x148460318030278560754a6c96c63c884b6d36d66556123547d730d31068f68c8117997dc75b85881a8dd85f8e2) wf sv ds ec)&&(Z (a3 0x2ca1dc2d01842562228c67d820c78085281e74774d7c16d369f44b2053d73a320969b38f8038150a1388814) se wf dw ds))&&((Z (a3 0x65b1e125f2a219e2202e33553d3416312394457043) mu se eb dw)&&(Z (a3 0x2e31a021e2a21e125f5cb48850658a4c95470020435d148e50c5904cf54d61a65b) pu se eb dw)))&&((ff.all (fun a=>eb.contains a))&&(dt.all (fun a=>a==4032||ff.contains a))))&&((Z (a3 0x7d778b81188585d1d220c2802588a005428808e1020da6550cf70304d581110) ln ie dw dt)&&(Z (a3 0x4a05e351e5a24df56118861a00230e) 783813550 ln dx dw))))&&((((((((Z (a3 0x4d459234e40c1da21929819c2dd25b2201df19e2a22e32611c8286042100) nd lr ek ee)&&([63,ga,fq,fr].all (fun r=>(63::[ga,fq,fr]).contains r)))&&(([ga,fq,fr].all (fun r=>(ga::[fq,fr]).contains r))&&([fq,fr].all (fun r=>(fr::[fq]).contains r))))&&((ds.all (fun a=>a==fq||es.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((Z (a3 0x5c054658c4d851e2c124728d55325921f8c284888e85a14314910f5d52db8e144444a45c745) os gx dx ds)&&(Z (a3 0x2041d62ca25019c2e20810931470cd01921f38339544931b46168069274675e5025c81608cb) jb jb eb dy)))&&(((((Z (a3 0x1015874ca5494865085cb40d71989f) jb jb dx eb)&&(Z (a3 0x61c7a249631018a004) iq jb dx dx))&&((Z (a3 ur) ji ig a5 a5)&&(Z (a3 vs) mr ji a5 a5)))&&((Z (a3 0x49578f8d184c80e8907cd01b15d0d809a11c0590c914b00608810a047003) mf mr a5 a5)&&(Z (a3 0x5173916e16a361e76072265f20b085) od sr dx dx)))&&((Z (a3 0x1608d474e5da4422c802379761149d30518b62131578f01b48318949e61200c01805f05364d05912211671011c) 44711283305 xy dt dz)&&(Z (a3 0x5205e349e5a24df561) s5 ki dx dw))))&&(((((Z (a3 0x74069e6cc6527060a30d105710b84e7d48886d90c185f3cd3d340754f589590) so lk ea ds)&&(Z (a3 0x5d355644d3d07596dc8df8620881470060ca04b109) uy li dx dx))&&((Z (a3 0xc424a5563d06dc862) po li dx dx)&&(Z (a3 0x5d344d7598df08814700610a04b0c9) gx os dx dx)))&&((Z (a3 0x44c1402d85d27468de3d10c525d5576cb86340f10329b5957098a11d921a) lj ks eu ef)&&(Z (a3 0x60478a49631c02219030030631831e7428c85d445a1602ce6457cb4d735d0631d11c16477d935f6c38493db3e1) lj F2 ek ee)))&&((Z (a3 0x84f8d178c80e8907cd) St ol el em)&&(Z (a3 gw) tz St eu el))))&&(((((Z (a3 0x35b7d91dc4d805a7dd3a181f22251e0a00633d53932563d20d435730f0cd19000e01118920710810b003142) 664694784 tz eh eu)&&(Z (a3 0x31579719401661385124e0d06cd26182319e2200a269f69d1da05c20b14a085) ob po ds dx))&&((Z (a3 0x449660a31019c7a264700349518930f61b7a160668874b) tv rv ds dy)&&([fz,ga,fq,fr].all (fun r=>(ga::[fz,fq,fr]).contains r))))&&(([fz,fq,fr].all (fun r=>(fq::[fz,fr]).contains r))&&([fz,fr].all (fun r=>(fr::[fz]).contains r))))&&((ds.all (fun a=>a==fz||eu.contains a))&&([fz].all (fun r=>(fz::[]).contains r))))))&&((((((((Z (a3 0x4d858054c5c651e7da88284e8c805c0d014a6cd747449) mm ic dx ds)&&(Z (a3 0x7592842432c12021c51805d344d8df) im ul dx dx))&&((Z (a3 0x1802011c22432842c538d5137988197da85b89c8dd) sp sv eb ec)&&(a5.all (fun a=>a==4032||eb.contains a))))&&((dx.all (fun a=>a==fx||ex.contains a))&&([fw,ft,fx,fu,fv].all (fun r=>(fx::[fw,ft,fu,fv]).contains r))))&&((dx.all (fun a=>a==ft||fm.contains a))&&([fw,ft,fu,fv].all (fun r=>(ft::[fw,fu,fv]).contains r))))&&(((((dx.all (fun a=>a==fw||eh.contains a))&&([fw,fu,fv].all (fun r=>(fw::[fu,fv]).contains r)))&&((dx.all (fun a=>a==fv||fd.contains a))&&([fu,fv].all (fun r=>(fv::[fu]).contains r))))&&((dx.all (fun a=>a==fu||fa.contains a))&&([fu].all (fun r=>(fu::[]).contains r))))&&((h8 gm 12 14 fd)&&(fd.all (fun a=>dx.contains a)))))&&(((((Z (a3 0x2379748b61118531d09e81250668c20039852021408868e0e10d50c96cf05f05304764d12211610a710) km jx ey eo)&&(Z (a3 0x46345744b39e81250620c0806982203943e13d53c935f35334742241640a) kl iv dt dt))&&((Z (a3 0x46345744b31e3123063a03943883e13d53c935f35334742241640a) ng iv dt dt)&&(Z (a3 0x8605542483ce0c26da) iz ig dt dt)))&&((Z (a3 ur) ji ig dt dt)&&(Z (a3 0x65c65b0440433564153d33944573123d034f1ca1c97e27e1) km wg a5 a5)))&&((Z (a3 0x69808081e38c512206) mq km a5 a5)&&(Z (a3 0x8c07c17828438848052c62c874c64d60e6cf7106918127d38d485589679769875a) mh wt a5 a5))))&&(((((Z (a3 0x1472d38df5c175944d5cb15708809400601210a1160c90d5) jd mh a5 a5)&&(Z (a3 0x4d63507e265c1ca044) jx ko a5 a5))&&((Z (a3 0x586407de34c4d21c615d09a0db11c) jv ji a5 a5)&&(Z (a3 0x34c0406584d21c67de35004465c4d61ca7e2) lp iz a5 a5)))&&((Z (a3 0x7de4d21c634c0406587e14d51c934f04365b) jv ig dt dt)&&(Z (a3 0x10a11058400600c4801477592cd5c14538df5cb1510c90cf54308808e502) rh ox dy dy)))&&((Z (a3 0x10a11000600c1477592cd4415d38df44b1510c90cf08808e) rg ox dy dy)&&(Z (a3 0xd60541170150931523dc35a41d31b3994583103d10040c524a1c824b1898627e08637a1) s6 kf ec dx)))))&&((((((((ew.all (fun a=>dy.contains a))&&(ew.all (fun a=>ec.contains a)))&&((ey.all (fun a=>dt.contains a))&&(h8 gc 11 14 ey)))&&((Z (a3 0x34c7c04d81d264605e3d184555d2576cb0e340f88359b29570912139080451c21668a0a21d91d351a214) 46182173419 gx ff ex)&&(h8 46182173419 10 14 ff)))&&((Z (a3 ly) gq iy ec dw)&&(h8 gq 11 14 fg)))&&(((((fg.all (fun a=>ec.contains a))&&(Z (a3 0x46342039e3223e135f44b30840638a3c934710210071a718594592) xf sd dv dw))&&((Z (a3 0x4633a031e3e242135f44b38830640a3c93470c43d06dc556) uu iv dv dw)&&(Z (a3 0x4163d44573553133926da65b61934e30f0c20430012481c91878607e179f) wd wh dv dx)))&&((Z (a3 0x7166126947576536d5) sk my dy dy)&&(Z (a3 rf) jn kn fe ef)))&&((Z (a3 0x46332039e4223e135f44b38830640a3c934700230e61a494) kl iv dv dw)&&(Z (a3 0x3553d731239441645344f3517e17e365b65d0490cb00608810a147143045) km po dv dx))))&&(((((Z (a3 0x800c120624738c3cd5125536986d981e85f) ng km dv dv)&&(Z (a3 0x45744b3123063943883d53c935334741640a) ua mg du du))&&((ev.all (fun a=>dv.contains a))&&(ev.all (fun a=>du.contains a))))&&((Z (a3 0xa316001e0621210df20b1ca1c90c404369174e60c65070f6cd6dc65b5174d64d5) jv me ec dw)&&(Z (a3 0x230d704b09111d8527c680c8983d434841a4c959b299) ig ig ec dt)))&&((fc.all (fun a=>ec.contains a))&&(fc.all (fun a=>dz.contains a)))))&&(((((Z (a3 pe) jx ob dz ds)&&(Z (a3 0x8020638c51269881e) mq km dv dv))&&((Z (a3 0x6a351720b39180509d61e6000a06826e16c365f641722704) xx rb dz dt)&&(dz.all (fun a=>a==fq||eo.contains a))))&&(([63,fz,fq,fr].all (fun r=>(fq::[63,fz,fr]).contains r))&&(dz.all (fun a=>a==fz||el.contains a))))&&(([63,fz,fr].all (fun r=>(fz::[63,fr]).contains r))&&(dz.all (fun a=>a==fr||em.contains a))))))=AC:=by decide +kernel
abbrev q5l:=F b7
abbrev q5m:=G b7
abbrev q5r:=E b7
abbrev q5t:=E (H q5l)
abbrev q5u:=H b7
abbrev uR:=E q5m
abbrev uT:=G q5l
abbrev uU:=N (F (H q5r))
abbrev vA:=H q5m
abbrev vS:=H q5u
abbrev wH:=F q5r
abbrev wI:=G q5m
abbrev rI:=N q5t
abbrev wP:=F q5u
abbrev wQ:=G q5u
abbrev wR:=N (G uT)
abbrev xJ:=E q5u
abbrev xK:=F q5l
abbrev xL:=E q5l
abbrev xM:=E q5r
abbrev xN:=G q5r
abbrev xO:=F q5m
abbrev yB:=N (E vS)
abbrev yC:=O (G uR)
abbrev yJ:=O (F uR)
abbrev yS:=O (F vA)
abbrev yT:=H q5l
abbrev yU:=H q5r
abbrev zY:=N (E wH)
abbrev qo:=O q5t
abbrev qr:=O (G uT)
abbrev qs:=O (H vA)
abbrev qt:=O (E wI)
abbrev qu:=N (F uR)
lemma a8:((((((((((([63,fr].all (fun r=>(fr::[63]).contains r))&&(dz.all (fun a=>a==63||fc.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(dv.all (fun a=>a==fw||eu.contains a))))&&(([fw,ft,fx,fu,fv].all (fun r=>(fw::[ft,fx,fu,fv]).contains r))&&(dv.all (fun a=>a==fv||ey.contains a))))&&(([ft,fx,fu,fv].all (fun r=>(fv::[ft,fx,fu]).contains r))&&(dv.all (fun a=>a==fx||el.contains a))))&&((((([ft,fx,fu].all (fun r=>(fx::[ft,fu]).contains r))&&(dv.all (fun a=>a==fu||ev.contains a)))&&(([ft,fu].all (fun r=>(fu::[ft]).contains r))&&(dv.all (fun a=>a==ft||fe.contains a))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(Z (a3 rn) me ig a5 a5)))&&((Z (a3 rf) jn kn fh ew)&&(Z (a3 0x5e351e81220638c0806984e17d51c934f04365b59f89328740d1017195a2) tz wc ep ew))))&&(((((Z (a3 0x1600a311e02205f0e15d459208814b00610a0470c945a39d41831c3593db142100) ro oh ec dw)&&(Z (a3 ms) ia s3 er fc))&&((Z (a3 0x61961c79f7a249349630d31018718a001004) iz lp fg fg)&&(Z (a3 0x2309704b0d111d8127c684c8988603943483ce0c241a3d54c959b353299416) iz ig ec dt)))&&((ec.all (fun a=>a==fx||fc.contains a))&&([fz,fw,ft,fx,fu,fv].all (fun r=>(fx::[fz,fw,ft,fu,fv]).contains r))))&&((ec.all (fun a=>a==fv||fg.contains a))&&([fz,fw,ft,fu,fv].all (fun r=>(fv::[fz,fw,ft,fu]).contains r)))))&&(((((ec.all (fun a=>a==fw||er.contains a))&&([fz,fw,ft,fu].all (fun r=>(fw::[fz,ft,fu]).contains r)))&&((ec.all (fun a=>a==fu||ep.contains a))&&([fz,ft,fu].all (fun r=>(fu::[fz,ft]).contains r))))&&((ec.all (fun a=>a==ft||fh.contains a))&&([fz,ft].all (fun r=>(ft::[fz]).contains r))))&&((Z (a3 0x32079448e61a0021884634573e13d549e31235f353422416) s4 ll a5 a5)&&(Z (a3 0x7868cb34f04365b4d57c91e135004465c4d61ca7e27c7808) mi s4 a5 a5))))&&((((((((a5.all (fun a=>a==63||ec.contains a))&&(Z (a3 0x7d778b89180585d7de4d24c658c50055805404810e0da65564970f1d328d296) jy ll dw dt))&&((Z (a3 rm) jn kn fi ew)&&(Z (a3 0x4e37d704b1d134565d51e81208620c38069838808e5a189510928f40371b34704d40a110) 50163875886 we eg ej)))&&((ez.all (fun a=>dt.contains a))&&(dw.all (fun a=>a==fx||em.contains a))))&&(([ft,fx,fu,fv].all (fun r=>(fx::[ft,fu,fv]).contains r))&&(dw.all (fun a=>a==fv||ez.contains a))))&&((((([ft,fu,fv].all (fun r=>(fv::[ft,fu]).contains r))&&(dw.all (fun a=>a==fu||eg.contains a)))&&((dw.all (fun a=>a==ft||fi.contains a))&&(Z (a3 0x20450a09639c6a28102c05c615245875e8cc50250881a3a01c54cb05735d6637d12435493db3e1) 10385856 wf dt ds)))&&((Z (a3 0x48779319f00161930d5cb8d77881944a000261a30e58a896549855) ra 10385856 dt dt)&&(Z (a3 0x7a301748b61118531d1920068600d45486ce2423da2550c905304764d11610a710) rx ra ds dt)))&&((Z (a3 0x18079820108738d51381969f24385b28489c2c58dd) sq wq a5 a5)&&(Z (a3 0x22351e6a209f3a119761601331574a14744911941b343) nn sq a5 a5))))&&(((((Z (a3 0x6580407de34c1d24c62d7214255296) rz nn a5 a5)&&(Z (a3 0xa316001e1220e105f20b69174e60c7106cf64d517) aa3 rz a5 a5))&&((Z (a3 0x1884947a000261a30e) wl aa3 a5 a5)&&(Z (a3 0x24a6dc3d00c4556862) ju uw ds ds)))&&((Z (a3 0xc17868478087c988a8cb3cd7927d38148558968d76d985f) jl ju ds ds)&&(ek.all (fun a=>dw.contains a))))&&((ek.all (fun a=>ds.contains a))&&(dw.all (fun a=>a==fw||ek.contains a)))))&&((((([fw].all (fun r=>(fw::[]).contains r))&&(Z (a3 0x6d56977526147166536cf61168c74e71064d6e176361e6a072265f69d69820b206085080) lh sr ea dx))&&((Z (a3 0x6a375760b7116456dd09e65200610c0400d85206d464858e4c255a6e14c988f7c365f65304728d5a271610a) 16357785615 44711283305 ea dt)&&(Z (a3 0x817868077c884988a8cb38d5137987d981a85b89c8dd81f) ta ab1 dv dv)))&&((Z (a3 0x6147933161970156ce84d00c3d02510cf8196dc21d09b2208df19e2622e31612c714a0490c4) mu ra du dv)&&(Z (a3 lz) kr kx ea du)))&&((Z (a3 rm) jn kn fk ef)&&(Z (a3 0xa316001e0e212105f14b08800610a0c90470850c469174e60c6d070f64d517556) ng ko ei ef)))))&&((((((((Z (a3 0x60c60079869138581d51720b0a370f40389b59528912189070464d6417d980e682) iv ko ei ef)&&(Z (a3 0x6607d434e4da0421c87637576e16d54de65234c7d80401c6722716) zf lk ed dz))&&((Z (a3 s7) 15267267456 li ed ed)&&(ei.all (fun a=>ea.contains a))))&&((ea.all (fun a=>a==fx||eo.contains a))&&(ea.all (fun a=>a==fv||fb.contains a))))&&((ea.all (fun a=>a==fu||ei.contains a))&&(ea.all (fun a=>a==ft||fk.contains a))))&&(((((Z (a3 0xc424a5563d06dc862) 174762 wp a5 a5)&&(Z (a3 0x8a159528940f10371b) aa0 zz et ee))&&((du.all (fun a=>a==4032||et.contains a))&&([4032,fz].all (fun r=>(4032::[fz]).contains r))))&&((du.all (fun a=>a==fz||ev.contains a))&&(Z (a3 0x5e32d749e1925202144e11d57c934f04365b1df1d35a2296) jl ju ed du)))&&((Z (a3 0x6d90c185f3cd553247) kl km a5 a5)&&(Z (a3 s7) kx zw a5 a5))))&&((((([63,fz,fq,fr].all (fun r=>(63::[fz,fq,fr]).contains r))&&(a5.all (fun a=>a==fq||ea.contains a)))&&((a5.all (fun a=>a==fr||dw.contains a))&&(a5.all (fun a=>a==fz||dv.contains a))))&&((Z (a3 0xe355724b3d18456dd01e0a005f122) kc kc du dt)&&(Z (a3 lz) kr kx a5 a5)))&&((Z (a3 s8) 15267266574 vb a5 a5)&&(a5.all (fun a=>a==fu||du.contains a)))))&&((((([63,fz,fq,fr,fw,ft,fx,fu,fv].all (fun r=>(fu::[63,fz,fq,fr,fw,ft,fx,fv]).contains r))&&(a5.all (fun a=>a==fw||ds.contains a)))&&(([63,fz,fq,fr,fw,ft,fx,fv].all (fun r=>(fw::[63,fz,fq,fr,ft,fx,fv]).contains r))&&(a5.all (fun a=>a==fv||dt.contains a))))&&(([63,fz,fq,fr,ft,fx,fv].all (fun r=>(fv::[63,fz,fq,fr,ft,fx]).contains r))&&(a5.all (fun a=>a==fx||dz.contains a))))&&(([63,fz,fq,fr,ft,fx].all (fun r=>(fx::[63,fz,fq,fr,ft]).contains r))&&(a5.all (fun a=>a==ft||ed.contains a))))))&&(((((((([63,fz,fq,fr,ft].all (fun r=>(ft::[63,fz,fq,fr]).contains r))&&([63,fz,fr].all (fun r=>(fr::[63,fz]).contains r)))&&(([63,fz].all (fun r=>(63::[fz]).contains r))&&(Z (a3 rf) rq gc a5 a5)))&&((Z (a3 0x5e349e5205a189528940f10371b89f59328740d1017195a2) rg kc dt dt)&&(Z (a3 0x2319778b61148531d0de2528466cc5403d82600d45486ce8423da12129588970f58341b11f29388770d5814195a210a) pb md ds dt)))&&((Z (a3 0x3cc0c06d885224655e8d740f10371b8952895a139008469c81620a5227d3) pw pb du ds)&&(Z (a3 0x85955c3d825a0dd4e235e1e006341229411718e01108b) ki so du ea)))&&(((((Z (a3 0x79780b7d188585d81e1922061cc2802582144ce58255a25564f7031d3401296) xm ky ea du)&&(ei.all (fun a=>du.contains a)))&&((Z (a3 0x3cc0c02588526c655e3d10c56dd55724b86325b85529c8961d97d321a814) sy tv du ds)&&(Z (a3 0x3db35941c39845a31d81e8e05125d444c44e2062c8080142) sx xm dv ea)))&&((Z (a3 0x3db31935c41845a39d3e141f32235e3a04633d535341631245439730d31018718a2c8001004142) lh so dv ea)&&(Z (a3 ms) px zx et ee)))&&((et.all (fun a=>du.contains a))&&(Z (a3 0x2e32d721e81250638c0806981e07d44c834e04265a2a189558940f10371b5a2296) 46171077312 pt eg ej))))&&(((((Z (a3 0x1a379748b61130501d21e81250668c3800981e07d44c864e34205a2a189558970f40311b1df1d364d6415a2296110704) tx pt eg ej)&&(eg.all (fun a=>du.contains a)))&&((du.all (fun a=>a==fr||eg.contains a))&&([4032,fz,fq,fr].all (fun r=>(fr::[4032,fz,fq]).contains r))))&&(([4032,fz,fq].all (fun r=>(4032::[fz,fq]).contains r))&&([fz,fq].all (fun r=>(fz::[fq]).contains r))))&&((du.all (fun a=>a==fq||ei.contains a))&&(Z (a3 0x18031e48c65d1c53634d17d704b2023a050e4df4cd71b28342158f8951095a2590) xp rk ep ee))))&&(((((du.all (fun a=>a==63||ep.contains a))&&(Z (a3 vu) gg gg ed du))&&((Z (a3 0x7d880084c8928c61dd20525129705a0ce1146cd713415) gh gh dv du)&&(Z (a3 0x7a318b00561168e74c7106cf64d497) gh gh ea dv)))&&((Z (a3 0xe316009e02212105f24b24824624a1050c21000c46d174e68c61070f64d71d6da7186dc557554552556) pw tn ec dw)&&(er.all (fun a=>ec.contains a))))&&((Z (a3 vt) px se eb dw)&&(Z (a3 0x24a6dc3d00c48565622466d83cc0c055285e7d38d7855814) ty zm du dy)))))=AC:=by decide +kernel
abbrev q5e:=E a8
abbrev q5g:=G a8
abbrev q5j:=F a8
abbrev q5o:=H a8
abbrev q5s:=E q5e
abbrev uE:=G q5e
abbrev uL:=N (H (F q5g))
abbrev uO:=E q5g
abbrev xI:=O (H (H q5j))
abbrev uY:=F q5o
abbrev vB:=E q5j
abbrev yD:=F q5s
abbrev yF:=G q5g
abbrev rD:=H q5o
abbrev vH:=F q5j
abbrev vU:=F q5e
abbrev wJ:=H q5e
abbrev rJ:=H q5j
abbrev rK:=G q5j
abbrev wL:=N (H q5s)
abbrev wM:=N (G q5s)
abbrev wT:=H q5g
abbrev wU:=N (E uE)
abbrev wV:=N (F uE)
abbrev wW:=N (H uE)
abbrev wX:=F q5g
abbrev xP:=E q5o
abbrev xQ:=G q5o
abbrev yH:=O (F rD)
abbrev yI:=O (E uY)
abbrev yK:=N (G uE)
abbrev yL:=N (E yF)
abbrev ql:=O yD
abbrev zZ:=N (F wJ)
abbrev qS:=O (F uY)
abbrev q16:=O (F vU)
abbrev rP:=N yD
abbrev rQ:=N (E vB)
abbrev qT:=O (G vB)
abbrev qU:=N (H vH)
abbrev qa:=O (G uO)
abbrev qb:=O (F uO)
abbrev qc:=N (H uO)
abbrev qd:=O (H yF)
abbrev qv:=O (H rK)
abbrev qw:=O (G wX)
lemma c9:(((((((((((Z (a3 0x81778b7d188585d2121cc2802584ce58255a64f703401) gh gh ea du)&&(Z (a3 0x7a381778b7d188585d19e2121cc2802582204ce58255a1e14d57c934f40335b64d7012a2710) gh gh dv du))&&((Z (a3 0x1a30204a232161f1485ca4497475043836815506cd4dc) gh gh ds dw)&&(Z (a3 0x14a0dc0500960222c62581cc1402122de7476d96cd0c169325f8cb85d2518173db39580839a) gh gh eb ds)))&&(([4032,fz,fq,fu].all (fun r=>(fu::[4032,fz,fq]).contains r))&&(Z (a3 0x7a386086218b24824a0050c20c46116ce74c69070f64d71a6dc497554556) um rz a5 a5)))&&((Z (a3 0x6580407de34c1d24c62d76da0c28603ce254548296) xo nn a5 a5)&&([4032,fz,fq,fr,fu].all (fun r=>(fu::[4032,fz,fq,fr]).contains r))))&&(((((Z (a3 vt) ln ln eb dw)&&(en.all (fun a=>eb.contains a)))&&((en.all (fun a=>ds.contains a))&&([63,4032,fz,fq,fr].all (fun r=>(fr::[63,4032,fz,fq]).contains r))))&&(([63,4032,fz,fq].all (fun r=>(4032::[63,fz,fq]).contains r))&&([63,fz,fq].all (fun r=>(fz::[63,fq]).contains r))))&&(([63,fq].all (fun r=>(63::[fq]).contains r))&&(Z (a3 0x62319778b01148531d69e21280608c5003980a06943886611d57c904f4c335b35f35364764172229670a110704) rc ll ds dt))))&&(((((Z (a3 s9) mi rc dt ds)&&(Z (a3 0xd808c10605e1523da4083604546dc0c43d06ca6627568598478d325b2d52dd) xq vb a5 a5))&&((Z (a3 0x2e32d719e1922202141e17d54c934f04365b4df1d32a2296) ju jl dt dt)&&(fi.all (fun a=>ed.contains a))))&&(([fw,ft,fu,fv].all (fun r=>(fv::[fw,ft,fu]).contains r))&&([fw,ft,fu].all (fun r=>(fw::[ft,fu]).contains r))))&&((Z (a3 vu) gg gg eb dw)&&(Z (a3 0x31519779461601325184e6d00cd2236a209f0db1dd01809a65c0591ca147044) py ie a5 a5))))&&(((((Z (a3 ly) zr py a5 a5)&&(Z (a3 0x6dc61a0c40028568957d37948d781289084f7cd80e8d178c24a1888627a0) ln zr a5 a5))&&(([63,4032,fz,fq,fr,fw,ft,fu,fv].all (fun r=>(fz::[63,4032,fq,fr,fw,ft,fu,fv]).contains r))&&([63,4032,fq,fr,fw,ft,fu,fv].all (fun r=>(fq::[63,4032,fr,fw,ft,fu,fv]).contains r))))&&(([63,4032,fr,fw,ft,fu,fv].all (fun r=>(63::[4032,fr,fw,ft,fu,fv]).contains r))&&([4032,fr,fw,ft,fu,fv].all (fun r=>(fr::[4032,fw,ft,fu,fv]).contains r))))&&(([4032,fw,ft,fu,fv].all (fun r=>(4032::[fw,ft,fu,fv]).contains r))&&([ft,fu].all (fun r=>(ft::[fu]).contains r)))))&&((((((((Z (a3 gw) pk gg a5 a5)&&(Z (a3 0x7807c18c28838448052c828960c64d74e70f6d06915d4595) jq pk a5 a5))&&((Z (a3 0x44c5c07581522c68de5435844c1502) iq iq dt ds)&&(Z (a3 ms) s3 ia dt dt)))&&((h8 iy 11 14 fp)&&(fp.all (fun a=>dw.contains a))))&&((Z (a3 0x7a379784b8917c581d61e8126c670c64069869454858e4c27218953c940f34359b59f71340728d401899110) yp kx dv du)&&(Z (a3 0x6d575765269471661334c7de1c6040) sj yp dv dv)))&&(((((Z (a3 0x5e34a051e5625a14df18824a5c55024805845434c130e3d061a6dc494556) aa6 sx dv dv)&&(Z (a3 kj) ut ky dy du))&&((Z (a3 vv) uk sj dv dv)&&(Z (a3 0x2e345719e3122203941e13557c94cf04365b2a2416) 19327427712 yl ef ej)))&&((Z (a3 kj) vy gh dy du)&&(Z (a3 0xa351720b69180539d01e60c0e16cf05f64d122710) ma jq fl ef)))&&((h8 ma 11 14 fl)&&(Z (a3 0x10028640c59271889e10328940f59571b8a1) 23628088726 ze dy ds))))&&(((((Z (a3 0x2842c15d314744d7598df1435d52c944f75b8e12c05d214644c7588de202) tr 23628088726 dy dy)&&(Z (a3 0x2041d619c2e22505001c64d24d85de54c05405a1600ce7d77dd8516536cd6d5) ww tr eb dy))&&((ee.all (fun a=>eb.contains a))&&(Z (a3 0x22351708b69180539d19e00660c1e04d404864e7c235a2610c96cf64d2a210a710) iy og ew ee)))&&((Z (a3 0x5e35a051e4a25614df5cb48858650a5494c71021005d150e48c59054f4cd5dd59a51849c55b4d9494592) 51552190512 sd dx dw)&&(Z (a3 0x59240c09a05911801c15d0db89e08804700610a14b0c9100) 21480079380 nj dx dx)))&&((Z (a3 0x3a046342159588f71b10328989e59240c71810028641f59388d719101287) zy oo dy du)&&(Z (a3 0xa351780b69120539d01e00660c2200880e10c96cf05f04764d12210a710) s2 mb ej ej))))&&(((((Z (a3 rf) kn jn a5 a5)&&(Z (a3 0x8a311728b41158571d0120940d5053) md md dy dt))&&((Z (a3 s9) rc mi a5 a5)&&(Z (a3 0x28b5978a310571d41128659289e10071840c) mj mh a5 a5)))&&((Z (a3 0x78665a04234e7c81e04d488a8498cb) kg pb ds ds)&&(Z (a3 0x71810089e40c59228671b1038a140f595289) 57996435510 kg dy ds)))&&((Z (a3 gw) aa4 jn a5 a5)&&(Z (a3 0x2e32d721e81250638c08069852021426125529f89358740d1017195a2296) wy ya dy ed)))))&&((((((((Z (a3 0x41c8843187803597c120b39d6918055170a33db843) ir ir ec dw)&&(Z (a3 0xdb15d01809a11c0590c914b00608810a047) je nm dv dv))&&((Z (a3 0x2d77de1d24c634c040658214255296) mv kg dv dv)&&(Z (a3 0x89e28610040c718592) 57982283190 mv dv dv)))&&((Z (a3 0x5305f35920b09752380539d6911880144a078231a60e31811612241c0d50e13db) mq ob ey es)&&(Z (a3 0x2141931d22962d725530d09a01905811c15d0db79f) ub nm dv dv)))&&(([ft,fx,fv].all (fun r=>(ft::[fx,fv]).contains r))&&([fx,fv].all (fun r=>(fv::[fx]).contains r))))&&((((([fx].all (fun r=>(fx::[]).contains r))&&(Z (a3 0x7c18848437808c28052c85d464d7106cf60c74e691) ir ir ea dv))&&((fl.all (fun a=>ea.contains a))&&(Z (a3 0x5d474e64d60c7106916cf16005f01e1220a30e12c8) 872631604 ni ee ee)))&&((Z (a3 0x81e51220638c0806988a159528940f10371b) zv ju dy du)&&(Z (a3 0x5d441c45a39d3db3593188848c28058437c17802c8) ps zv dy dy)))&&((dy.all (fun a=>a==4032||ee.contains a))&&([63,4032,fz,fq,fr].all (fun r=>(4032::[63,fz,fq,fr]).contains r)))))&&(((((dy.all (fun a=>a==fq||fl.contains a))&&(dy.all (fun a=>a==fz||ef.contains a)))&&((dy.all (fun a=>a==63||ew.contains a))&&([63,fr].all (fun r=>(63::[fr]).contains r))))&&((dy.all (fun a=>a==fr||fp.contains a))&&([fr].all (fun r=>(fr::[]).contains r))))&&(([63,4032,fz,ga,fq,fr].all (fun r=>(fr::[63,4032,fz,ga,fq]).contains r))&&(dy.all (fun a=>a==ga||ej.contains a)))))&&((((([63,4032,fz,ga,fq].all (fun r=>(ga::[63,4032,fz,fq]).contains r))&&(h8 ib 12 14 ej))&&((h8 jq 11 14 ef)&&(h8 og 11 14 ee)))&&((h8 iy 11 14 ew)&&(h8 ib 12 14 dy)))&&((Z (a3 0x2841ca1962dc2222501804c65d851e54c2027c88da84e1c504b4d71dd7e30d16476cd2436c9) rs kz eg el)&&(h8 rs 11 14 eg)))))&&((((((((Z (a3 0xe385724b3d15456dd01e0120a00945610d505f053122116) wj kc du dt)&&(Z (a3 0x1a379700b61148531d21e81208668c5003981e07d404864e4c235a2a189510970f58341b122296) xn ks ei ef))&&((Z (a3 0x2232d718b2511c529d39e2523063cc34041821438884e7c289a7e11d53490cf04311b05334759929640a110) kv ks ei ef)&&(Z (a3 0x1a349700b61178531d21e51208668c8003981e04d404864e7c235a2a159510970f88341b1df04712210a) 715655850 ks ei ef)))&&((Z (a3 0x2231d718b25118529d39e3523063cc2404187d438884e84289a0550cf11b34704d59940a110) rd ks ei ef)&&(Z (a3 0x7e34d71cb35104565d7e04d41c834e04265a) sw mg du du)))&&((Z (a3 0x89670a7101418d37472cd4595df1435d544974f2db8e108081268620c39851e38868e8d7) sc tb eo en)&&(Z (a3 0x89670a7107d364764d8556c96cf08081268620c39851e38868e8d774b751) nd tb eo en)))&&(((((eo.all (fun a=>ea.contains a))&&(Z (a3 0x7d778b89180585d1d228c20025805410e0da8a135528940f10341b58d599710) ok gx ep eo))&&((Z (a3 0x7e37d778b89180585d05e81200610c0800d81e005408828e25a36189510940f28341b4df58d899710) ok gx et eo)&&(Z (a3 0x31e48c4635d13a050e35f4cd71b10342158f8952895a2590) xp rk et ee)))&&((Z (a3 gw) uy iv dt dt)&&(Z (a3 mn) it gn dw dt)))&&((eg.all (fun a=>dw.contains a))&&([63,4032,fq,fr].all (fun r=>(fr::[63,4032,fq]).contains r)))))&&((((([63,4032,fq].all (fun r=>(4032::[63,fq]).contains r))&&([63,fq].all (fun r=>(fq::[63]).contains r)))&&((Z (a3 0x2231972511c529d39e3122463cc34041839484e7c289a7e13551c90cf04311b89f41328710d641719716110) kv ks fa ef)&&(Z (a3 0x1a32172511c529d31e3922463cc3404183a054e4c259a3614d51c90cf04311b41f59328710d641719722110) kv ks eg ef)))&&((Z (a3 0x2e344b19e3062203881e14d53497cf04365b29f59340788d101719) ol wc ep ew)&&(Z (a3 0xa321e3a26a151f00b30a6094874447435c175168e60c3d06cf54d6dc599556) kq ub du dv)))&&(([ga,fq,fr].all (fun r=>(fr::[ga,fq]).contains r))&&(du.all (fun a=>a==ga||fa.contains a)))))&&((((([ga,fq].all (fun r=>(ga::[fq]).contains r))&&(Z (a3 0xc455624a6d03dc86264d60c68e751) s5 rv du dy))&&((Z (a3 0x7e34d71cb35104565d) rd kv du du)&&(Z (a3 ph) mz kq du du)))&&((Z (a3 ph) mm gn du du)&&(Z (a3 gw) oc it du du)))&&((Z (a3 0x4e37d704b1d134565d51e81208620c38069838808e5610c90cf34704d5a210a110) xj lm du du)&&(Z (a3 pg) pv xj du du)))))=AC:=by decide +kernel
abbrev q5q:=H c9
abbrev q5v:=E c9
abbrev q5w:=G c9
abbrev uD:=F c9
abbrev uZ:=F q5q
abbrev vV:=E q5v
abbrev vW:=E q5w
abbrev wN:=E q5q
abbrev wY:=F q5v
abbrev wZ:=G q5w
abbrev xE:=H uD
abbrev xR:=H q5q
abbrev xS:=G q5q
abbrev xT:=H q5v
abbrev xV:=G q5v
abbrev xW:=H q5w
abbrev xX:=F q5w
abbrev yM:=O (G uZ)
abbrev yN:=E uD
abbrev qm:=F uD
abbrev qJ:=G uD
abbrev qx:=N (E xE)
abbrev qy:=H vW
lemma d4:(((((((((((Z (a3 gw) 50175937408 lm du du)&&([63,4032,ga,fq,fr].all (fun r=>(fr::[63,4032,ga,fq]).contains r)))&&(([63,4032,ga,fq].all (fun r=>(ga::[63,4032,fq]).contains r))&&(h8 gm 12 14 ei)))&&((h8 rs 11 14 fa)&&(Z (a3 0x59240c89e0db15d11809a01c0590c914b00608810a047100) s6 mr a5 a5)))&&((Z (a3 0x4403d841234639e0dd11704b0a37156496a14ca52221f) 199728 rp dv ds)&&(Z (a3 s8) gg ma ev ef)))&&(((((h8 xh 12 14 ev)&&(h8 ok 10 14 et))&&((h8 ok 10 14 ep)&&(h8 gm 12 14 du)))&&((h8 iy 11 14 em)&&(h8 gx 10 14 eo)))&&((h8 gx 10 14 ex)&&(h8 kz 11 14 el))))&&(((((Z (a3 0x4a079430e61a0021885e356159e89240c7181002864df5a2) gq og fo ee)&&(h8 gq 11 14 fo))&&((h8 gq 11 14 fc)&&(Z (a3 gw) wi gc a5 a5)))&&((Z (a3 0x10328940f59571b8a1) ma pk a5 a5)&&(Z (a3 0x52321708b69180539d21e09280638c5006980a009408868e5a129510970f88341b4df1d304764d2a2116) mb jl dz dt)))&&((Z (a3 0x20008638c81269851e28110740d89371959f2438552c414a4508d675c5e22c58d7) mj kf dz ds)&&(Z (a3 0x8420a81669c5223907928d77d3855) jb jb dz dy))))&&(((((Z (a3 0x69381239621709570d88c29110f7d81dd05b1a3021149) os os dz dx)&&(h8 iy 11 14 fi))&&((fi.all (fun a=>dw.contains a))&&(Z (a3 vv) jq jq fe ef)))&&((Z (a3 0x88441c7803188c22c85d445a16074e7c13598433db) ma jq fk fe)&&(h8 ma 11 14 fk)))&&((h8 gm 12 14 fm)&&(fm.all (fun a=>dx.contains a)))))&&((((((((h8 jq 11 14 fe)&&(Z (a3 0x2d48d345215675528e88d40c11015170f25a8597180dc1e089e06228608a100) 51266718656 ru fj em))&&((h8 51266718656 11 14 fj)&&(h8 gq 11 14 fh)))&&((fh.all (fun a=>ec.contains a))&&(Z (a3 0x444ca1d665c7e23504865085cb549) jb jb ed dy)))&&((Z (a3 0xc455624a3d06dc862) po li ed ed)&&(Z (a3 0x7e335704b4d11c565d3120067e04d41c834e04265a3d50c989f41310758d281719) si jl ed dt)))&&(((((Z (a3 pe) gx gx ek ex)&&(h8 gx 10 14 ek))&&((h8 ic 10 14 es)&&(h8 gm 12 14 eh)))&&((Z (a3 gw) kz kz eu el)&&(h8 kz 11 14 eu)))&&((Z (a3 0x89e59240c718100286) gq og en ee)&&(h8 gq 11 14 en))))&&(((((h8 gq 11 14 er)&&(Z (a3 0x7a361718b31100549d6946d5653716) ie ie ds dt))&&((Z (a3 0x52369720b39108581d69e81220638c0805185616d54df6535a2716) ie ie dz dt)&&(Z (a3 0x2e31a021e2a21e125f5cb48850658a4c95475c54825005844c354130e34f61a65b) 749914880 se eb dw)))&&(([4032,fz,fw,fx,fu,fv].all (fun r=>(4032::[fz,fw,fx,fu,fv]).contains r))&&([fz,fw,fx,fu,fv].all (fun r=>(fx::[fz,fw,fu,fv]).contains r))))&&(([fz,fw,fu,fv].all (fun r=>(fz::[fw,fu,fv]).contains r))&&([fw,fu,fv].all (fun r=>(fv::[fw,fu]).contains r)))))&&((((([fw,fu].all (fun r=>(fw::[fu]).contains r))&&(Z (a3 0x7006cc74669e65288284e8c87d40d014a05654d5c7449) lj rd dv du))&&((Z (a3 0x25b2dd19821a29c1d9) ri lj dv dv)&&(Z (a3 rn) iy gq ea dv)))&&((Z (a3 0x30a41c3d038435646231824c2001d22de35954d5015df45d8518053db68339a) uv mm ea du)&&(Z (a3 pa) ry rt ec ds)))&&((Z (a3 vw) iy iy ec eb)&&(Z (a3 0x2582002de28c1d285d8058917d70da10e05455958d70f) ry rt eb ds)))))&&((((((((Z (a3 0x4a054e59a5c24c80230d111d04b32141b3498987c6299) iq iq dw ds)&&(Z (a3 0x6a321e52209f3a121461719219601331568874b74660a14744971d11941b10510034341140c) lf oh dz dw))&&((Z (a3 0x4e350b55148559d05e0860cc1181e024e29a6615952896cf10371b64d899710) wn jy a5 a5)&&([fr,fw,ft,fx,gk].all (fun r=>(ft::[fr,fw,fx,gk]).contains r))))&&(([fr,fw,fx,gk].all (fun r=>(fr::[fw,fx,gk]).contains r))&&([fw,fx,gk].all (fun r=>(fw::[fx,gk]).contains r))))&&(([fx,gk].all (fun r=>(fx::[gk]).contains r))&&(a5.all (fun a=>a==gk||dy.contains a))))&&((((([gk].all (fun r=>(gk::[]).contains r))&&(Z (a3 0x1475d38df2c175944d08800610a0c9) tp iw a5 a5))&&((Z (a3 vr) nh mh a5 a5)&&(Z (a3 vw) 834931825 wn a5 a5)))&&((Z (a3 0x2309704b0d111d8127c684c8984c854e59a7e14d51c91cf04329b34741940a) jz ig ec dt)&&(Z (a3 0x7606146ce6427087978517c588b3153434094c0586107) od lk ea dz)))&&((Z (a3 0x5e34d750b59148555d4de7d280688c4c08587e005408810e4c20da5616550c970f64305f1d328d5a229610a) 766771245 ll dx dt)&&(Z (a3 pg) jz mf a5 a5))))&&(((((Z (a3 0x79808120738d51381969f85b89c8dd) yw wq a5 a5)&&([63,ga,fq,fr,fu].all (fun r=>(fr::[63,ga,fq,fu]).contains r)))&&(([63,ga,fq,fu].all (fun r=>(fu::[63,ga,fq]).contains r))&&(a5.all (fun a=>a==ga||dx.contains a))))&&(([63,ga,fq].all (fun r=>(ga::[63,fq]).contains r))&&(Z (a3 mn) it gn a5 a5)))&&((Z (a3 0x5e34a051e5625a14df18824a0020c45d150e48c59054f4cd61a6dc494556) uv it a5 a5)&&(Z (a3 0x404c648750854958a5cb34c6587de) pb pb ed ds))))&&(((((Z (a3 vr) mv pb ed ed)&&(Z (a3 0x80751321f08169938d8cb78688a849) kg pb dz ed))&&((Z (a3 0x51538f82169b209083) mv pw dz du)&&(Z (a3 0x1a32172512851dd81284c8807d854e5824da40335b89f59328740d101119704) py ie eb dt)))&&((Z (a3 gw) ro ig dt dt)&&(Z (a3 0x11c09a15d0db059018) ro mr a5 a5)))&&(([63,4032,fz,fw,ft,fx,fv].all (fun r=>(fv::[63,4032,fz,fw,ft,fx]).contains r))&&([63,4032,fz,fw,ft,fx].all (fun r=>(4032::[63,fz,fw,ft,fx]).contains r))))))&&(((((((([63,fz,fw,ft,fx].all (fun r=>(fz::[63,fw,ft,fx]).contains r))&&([63,fw,ft,fx].all (fun r=>(63::[fw,ft,fx]).contains r)))&&(([fw,ft,fx].all (fun r=>(fw::[ft,fx]).contains r))&&([ft,fx].all (fun r=>(fx::[ft]).contains r))))&&((Z (a3 ly) iy gq a5 a5)&&(Z (a3 0x48c5d154f5904cd50e) 698616425 s4 a5 a5)))&&((fo.all (fun a=>dz.contains a))&&(ff.all (fun a=>dt.contains a))))&&(((((eb.all (fun a=>a==fv||ff.contains a))&&([fw,fx,fv].all (fun r=>(fv::[fw,fx]).contains r)))&&((eb.all (fun a=>a==fx||fo.contains a))&&([fw,fx].all (fun r=>(fx::[fw]).contains r))))&&((eb.all (fun a=>a==fw||en.contains a))&&(Z (a3 0x5e34d750b55148559d51e1d220624c2002981e00540880ce11a5a16551096cf28371b4df58d899710) 937168375 im a5 a5)))&&(([63,4032,ga,fq,fr,fw,ft,fx,gk,fv].all (fun r=>(fx::[63,4032,ga,fq,fr,fw,ft,gk,fv]).contains r))&&([63,4032,ga,fq,fr,fw,ft,gk,fv].all (fun r=>(fv::[63,4032,ga,fq,fr,fw,ft,gk]).contains r)))))&&((((([63,4032,ga,fq,fr,fw,ft,gk].all (fun r=>(fw::[63,4032,ga,fq,fr,ft,gk]).contains r))&&([63,4032,ga,fq,fr,ft,gk].all (fun r=>(ft::[63,4032,ga,fq,fr,gk]).contains r)))&&(([63,4032,ga,fq,fr,gk].all (fun r=>(fr::[63,4032,ga,fq,gk]).contains r))&&([63,4032,ga,fq,gk].all (fun r=>(gk::[63,4032,ga,fq]).contains r))))&&((Z (a3 gw) L0 ia a5 a5)&&(Z (a3 0x4a079430e61a1820084e37d735165d1c504b5612435a2284) 16361717775 ie ds dz)))&&((Z (a3 0x8630d754b2513c56dd7de0524c61cc34065809408808e8a111558928f40371b35304729640a110) np lr fd ee)&&(Z (a3 0x5630d784b2513c56dd4de0527c61cc3406580603544c87ce1c265a5a111588928f40371b35f1d304704d42229610a110) np lr ez ee))))&&(((((dt.all (fun a=>a==fr||ez.contains a))&&([fz,ga,fr].all (fun r=>(fr::[fz,ga]).contains r)))&&((dt.all (fun a=>a==ga||fd.contains a))&&([fz,ga].all (fun r=>(ga::[fz]).contains r))))&&((dt.all (fun a=>a==fz||ey.contains a))&&(Z (a3 ur) nm je dt dt)))&&((Z (a3 0x1a301778b61130549d3126001e00547c864e3424da7e13551c94cf64305b1df65304d6412a2116710704) oc ic ds dt)&&(Z (a3 0xd505715209411601384f7d18cc80e89078d6e166375e6a072261f0c900b04608810a147) 9318435 nh ec dx)))))=AC:=by decide +kernel
abbrev q5x:=E d4
abbrev uG:=H d4
abbrev uH:=G d4
abbrev uJ:=F d4
abbrev wK:=E q5x
abbrev xA:=H q5x
abbrev xB:=F q5x
abbrev xY:=G q5x
abbrev yO:=H uG
abbrev yQ:=F uH
abbrev qK:=E uG
abbrev zH:=G uG
abbrev zI:=H uJ
abbrev zJ:=E uJ
abbrev zK:=G uJ
abbrev zL:=H uH
abbrev zM:=E uH
abbrev zN:=G uH
abbrev zP:=F uG
abbrev zQ:=F uJ
lemma g0:((((((((er.all (fun a=>ds.contains a))&&((eu.all (fun a=>dv.contains a))&&(eu.all (fun a=>ds.contains a))))&&(([63,fz,ga,fq].all (fun r=>(fz::[63,ga,fq]).contains r))&&((Z (a3 0x3637d704b4d11c565d4de3521c67cc0406587e04d404834e1c265a3e13d50c935f35342241610a) 11998593728 St eh el)&&(Z (a3 ph) mm gn a5 a5))))&&((Z (a3 0x88a59088478648c7808476d954d2413d30df0cb6dd3d184555726354f80850e802) si uw ds ds)&&((Z (a3 0x60465668a7106dc7627817d380774d8598df00379508960f01b16118081220668c0982de8028d48c814e2da5e02c57578d1) yr wn a5 a5)&&([4032,ga,fq,fr].all (fun r=>(fr::[4032,ga,fq]).contains r)))))&&(((([4032,ga,fq].all (fun r=>(4032::[ga,fq]).contains r))&&(Z (a3 0x2c12842431802021c55d344d7598df) 66537652285 jg ds ds))&&(Z (a3 mo) jk xi dv du))&&(Z (a3 rl) lm pv en er)))&&(((((Z (a3 0x31661419701579335c65a1dd05b7d979834e29110f88d8847c22057c38017801c81c98c77e1) 798912 wh ds dx)&&((h8 iy 11 14 dw)&&(Z (a3 kj) 869216307 gr ea ea)))&&((((Z (a3 0x14c5c04587528c62de5d174504f4c335b6557c91e14d064405c3561ca7e208d50139969380721f) ic oc ed du)&&(Z (a3 mo) 16361780160 xg ea ed))&&(Z (a3 mn) im oi ea du))&&(h8 gm 12 14 dx)))&&((Z (a3 0x2d719221425589f29358740d101719) 56720834612 jm dv dv)&&((Z (a3 0x8558d78127948967d338c698206080) 238609280 sx dv dv)&&(Z (a3 gw) 596523235 jm dv dv))))&&((((Z (a3 kj) 869216256 oj a5 a5)&&(Z (a3 0x31601419779561335c05a1dd7db10e29188f2058038c9) 323826880 869216256 a5 a5))&&(Z (a3 0x2231972912451dd51e58c5404d888e8427da8a159528940f40335b70d701110) 392000960 xk dv du))&&(dv.all (fun a=>a==gk||ef.contains a)))))&&(((((Z (a3 0x1a32172511c529d81284c7c089854e4c259a34341b119) mz je eb dt)&&((Z (a3 0x2582802de18c1d220655d5855e31d14d750b0da1025a028e0541088598814df88d58770356124f7094045a2) 62292233914 gx eb ds)&&(Z (a3 0x18020628c1d22582de1c150758d5595df20210e0da16028310940f59541b4617107622c5751) 2663040 wr eb ds)))&&((Z (a3 0x1a32d720b2511c529d19280684c7c089821454e4c259a25534341b1d3119296) re ig eb dt)&&((Z (a3 mo) lm xr eb dt)&&(Z (a3 0x7988c080c8867de85289a2c220e2881e025485c5c425058a4e25567d97414cd8476d385b44354f8dd2d15cb) xl yj eb dz))))&&((fj.all (fun a=>eb.contains a))&&((fj.all (fun a=>ed.contains a))&&(eb.all (fun a=>a==ft||fj.contains a)))))&&(((([fw,ft,fu].all (fun r=>(ft::[fw,fu]).contains r))&&(eb.all (fun a=>a==fu||et.contains a)))&&([fw,fu].all (fun r=>(fu::[fw]).contains r)))&&(Z (a3 0x6dc3db8590da55d2582443037810024851808563557d37947d71d23d088d24e85128c80718878b8df) 187433675 vz a5 a5))))&&(((((h8 gq 11 14 ec)&&((Z (a3 0x40c10071859228689e) 60129771576 iz a5 a5)&&(Z (a3 0xc10c45474ca5894865085cb5935563cd3d06d96dc85f862) zn wp a5 a5)))&&((((Z (a3 0x54c5c05985064de0d111d08b06341b38936168a662807) 41886154791 ye dx ds)&&([63,fz,ga,fr,fx,fu,fv].all (fun r=>(fr::[63,fz,ga,fx,fu,fv]).contains r)))&&([63,fz,ga,fx,fu,fv].all (fun r=>(fx::[63,fz,ga,fu,fv]).contains r)))&&([63,fz,ga,fu,fv].all (fun r=>(fu::[63,fz,ga,fv]).contains r))))&&(([63,fz,ga,fv].all (fun r=>(fv::[63,fz,ga]).contains r))&&(([63,fz,ga].all (fun r=>(ga::[63,fz]).contains r))&&(Z (a3 0x89e59228640c100718) 66588500030 ik a5 a5))))&&((((Z (a3 0x89484e7da7828c82972511dd18541535b30389e59240c4d8580286713701116) 66588503936 il a5 a5)&&(Z (a3 0x24a5568620c46dc3d0) 937390135 wi a5 a5))&&(Z (a3 0x7db35c4d805a1dd82105f3a251e0a022351531601419708f04d09000c0ce2510c904708a00610808b103142) 255591360 rc a5 a5))&&(Z (a3 0x5801018824037042855c62878c844974a54c40d84e6d05937946167197da89f) 50478382016 il a5 a5))))=AC:=by decide +kernel
abbrev rE:=H g0
abbrev wC:=E g0
abbrev wD:=G g0
abbrev wE:=F g0
abbrev qg:=H rE
lemma j9:((((((((e5 8915106 160 8914946 255 0 0 4 bB)&&(e5 ig 4294987808 35433611269 lx 0 0 6 Zs))&&((e5 uc 4295229472 35442919749 0x7ffffff 32 33 6 Zt)&&(e5 kq 12887261216 35442917389 ij jt 0x218e1 8 Zu)))&&((e5 rr 5138022528 53764164864 iu jj 0x208a28a4 9 Zv)&&(e5 wm 537137152 25296896 511 0 0 4 Zw)))&&((e5 lr 4299161728 yq 0x3ffff 32 34 7 Zx)&&(e5 iy zi xc gi zp zo 11 aD)))&&(((((e5 mr 537153536 93454336 lx 2080 2210 7 aE)&&(e5 uj 12891193344 17180917760 255 0 0 4 aG))&&((e5 yl 8596226048 17179870720 511 0 0 3 Oh)&&(e5 kc 9261023264 34359738376 255 0 0 4 Oi)))&&((e5 iv ss yi lx 32 33 6 Oj)&&(e5 iv ss yi lx 0 0 5 Pt)))&&((e5 wx 5104549888 51616284672 jo 2080 2211 8 Ok)&&(e5 zu 843055232 77073664 ij 2080 2210 7 Ol))))&&(((((e5 yv 12886999168 2149057280 lx 0 0 5 Om)&&(e5 ni td xd ij 32 32 6 Qx))&&((e5 ru 13591642272 36584295182 oa pd 0x9a38a38a69a3 11 On)&&(e5 mg 9263382528 35458646016 lx 0 0 5 Oo)))&&((e5 nt 4601413632 20486553600 ij 2080 2145 7 Op)&&(e5 we 843317376 25693248 jo gz 0x8638e3 8 Oq)))&&((e5 ks 4299251840 yq jo jt 0x228e3 8 Os)&&(e5 kz 4865683584 37674944832 oa jc 0x268a28a3966 11 Ot))))&&(((((e5 jx 4865417216 yf lx 2080 2210 7 Ov)&&(e5 oi nx yc gi 32 32 11 Ox))&&((e5 vb 306446336 17301523 lx 0 0 4 Rj)&&(e5 xz 4294987776 35433613632 0x3ffff 0 0 3 Qw)))&&((e5 sv 8760066048 3238526987 ij 2080 2209 6 Rw)&&(e5 aa2 570687520 93847559 pr 32 32 8 Pf)))&&((e5 xy 4295249920 35443050816 pr 32 33 6 Pj)&&(e5 F2 843055264 8915986 jo 32 32 8 Pl))))=AC:=by decide +kernel
abbrev qX:=H j9
abbrev yY:=F j9
abbrev zB:=E j9
abbrev zC:=G j9
lemma k4:((((((((e5 ul 13055033472 3306685263 gi 32 32 10 Pq)&&(e5 jn 4865417248 36574461958 jo gz 0x861861 7 Pu))&&((e5 kr 9294618656 yg ij 2080 2146 7 Pv)&&(e5 wc 809582624 76677140 jo jt 0x218e3 8 Px)))&&((e5 ko td 51606847488 lx 2080 2145 6 Pz)&&(e5 kn zj xe jo gz 0x8618e3 8 Qa)))&&((e5 kx 13556043776 35517497344 ij 32 33 7 Qc)&&(e5 xu 4865392672 37664849927 pr 32 32 7 Qf)))&&(((((e5 xt 4865421312 37664980992 jo 32 32 8 Qj)&&(e5 oj 13589602304 yf pr 32 32 6 Qp))&&((e5 kn zj xe jo 2080 2274 8 Qr)&&(e5 s3 809848864 93454357 gj jt 0x228a2 9 Qy)))&&((e5 lp 8589975584 yg lx 0 0 7 Ra)&&(e5 ll ss 34426850060 ij 32 32 7 Re)))&&((e5 uw 838938784 16911443 gj gz 0x8638a2 8 Rx)&&(e5 ra 4295258112 37591056384 ij 2080 2144 6 Rk))))&&(((((e5 jl zb yd gj 2080 2083 8 Rl)&&(e5 zz 838938752 16911424 ij 0 0 6 Sh))&&((e5 zw 809848832 93454336 ij 32 32 6 Sa)&&(e5 ky 9294622720 37597872128 ij 32 33 7 Rz)))&&((e5 md 5138022432 53764161558 iu 2080 2274 8 Se)&&(e5 zx 809582592 76680448 ij 0 0 7 Si)))&&((e5 jl zb yd gj gz 0x8628a1 9 Su)&&(e5 mb zg xb gj gz 0x8648a1 9 Tc))))&&(((((e5 ps 5133918336 53754334464 gj ii 0x9258e48a1 9 Td)&&(e5 jq 5138112640 53764295936 fy jp 0x8618639a48e29a6 11 Te))&&((e5 wz 4299243552 51549179156 0x3ffffffffffff 32 33 8 Tg)&&(e5 og 4299251872 53697187094 gi jc 0x248a59239a3 11 Th)))&&((e5 mb zg xb gj jj 0x238e1921 9 Tl)&&(e5 ya 570699808 37606785027 0x3fffffffffffff jt 0x20861 8 To)))&&((e5 kg 4295258144 37591056391 iu jt 0x208a2 8 Tq)&&(e5 ni td xd ij 0 0 7 Tw))))=AC:=by decide +kernel
abbrev zD:=H k4
abbrev zF:=F k4
abbrev zG:=E k4
abbrev qI:=G k4
lemma o3:(((((((e5 kv oz 35526803456 jo 2080 2145 7 Ug)&&(e5 lm 9296937088 37606656576 gb gz 0x8628e3 8 Us))&&(e5 aa5 306446464 85460288 ij 32 32 7 Uu))&&(e5 s2 843145248 77201430 gj gz 0x8e48a1 9 Uv))&&((((e5 ma 843145376 77204758 fy jp 0x8618e49a69669a3 11 Uw)&&(e5 xh 13589606560 37664983887 tg 32 32 12 Ux))&&(e5 ts 843317408 54786526291 gi 32 32 10 Vi))&&((e5 rt 12887261344 37590928207 aa8 32 32 10 Vk)&&(e5 iy zi xc gi 32 32 10 Vl))))&&((((e5 xi 13589606528 37664983872 gf 32 32 10 Lj)&&(e5 xr 4865421440 37664983360 gb 2080 2209 8 Lk))&&(e5 pv 9296936992 37606653963 gb gz 0x8a28a2 9 Ll))&&((e5 xg 13591965696 mw fy 32 32 10 Ln)&&(e5 oi nx yc gi 32 32 10 Lo))))&&((((e5 xk 9296982016 37606785024 gb jt 0x22822 8 Lq)&&(e5 ns te ml gf 32 33 10 Mw))&&(e5 ns te ml gf jc 0x218e28a2922 10 Mx))&&((e5 ym te 20486554967 gu 32 32 11 Lr)&&(e5 yj 13294108672 18338545693 gb 32 33 8 Lt))))=AC:=by decide +kernel
abbrev qz:=F o3
lemma b3:(((((((k8 iq tf sf pc)&&((k8 gm lg la gv)&&(k8 ic pl mw gb)))&&((k8 gx pm ou lv)&&(k8 ie oz sh iu)))&&((k8 ia ny nr gj)&&(k8 gr lu lq gb)))&&((((k8 gc jh jf gf)&&((k8 ip pn ov gb)&&(k8 ju aa1 16910923 gj)))&&((k8 gh lw lc gj)&&(k8 gg kt kh fy)))&&((k8 c7 ja jr fs)&&(k8 ib nf mt gu))))&&((((k8 ir vi tu fy)&&((k8 jm vj ug pp)&&(k8 it nx uh gb)))&&((k8 gn js ld gb)&&(k8 il oy ow fy)))&&((k8 gq nl mx gi)&&(k8 gp ku kp gl))))&&((((k8 iw rj ml iu)&&((k8 im js sg gi)&&(k8 je vk ui ij)))&&((k8 jw ux vn gb)&&(k8 jg su sn fy)))&&((k8 jk vg uf gf)&&(k8 ik nz nq fy))))=AC:=by decide +kernel
abbrev q5f:=F b3
abbrev q5k:=H b3
abbrev q5n:=E b3
abbrev uC:=G b3
abbrev uI:=E q5f
abbrev uK:=H q5f
abbrev uM:=O (F q5k)
abbrev uN:=O (E q5n)
abbrev xH:=G q5n
abbrev uQ:=G q5k
abbrev yG:=G q5f
abbrev vR:=N (G uC)
abbrev vT:=E q5k
abbrev vX:=N (F q5k)
abbrev vY:=O (F q5f)
abbrev vZ:=N (E q5n)
abbrev wB:=N uI
abbrev wO:=O uI
abbrev wS:=N uQ
abbrev xC:=N xH
abbrev xF:=E uC
abbrev xU:=F q5n
abbrev yP:=O xH
abbrev yR:=O (F uC)
abbrev zE:=O uQ
abbrev zO:=O yG
abbrev zX:=O vT
abbrev qe:=N yG
abbrev qf:=N (F uC)
abbrev qh:=O (G uC)
abbrev qV:=H q5k
abbrev rS:=H uC
abbrev qn:=N (F q5f)
abbrev qq:=N vT
lemma f6:((((((((((a9 iq 32 33 9 Zy)&&(a9 iq 32 33 9 Zz))&&(a9 iq jc 0x24924924924 9 aA))&&(a9 iq 32 33 9 aB))&&((((a9 iq ii 0x8a2924924 9 aC)&&(a9 gm 32 32 12 Ou))&&(a9 ic gz 0x8a28e5 10 Ow))&&(a9 gm 32 32 12 Oy)))&&((((a9 gm 32 32 12 Oz)&&(a9 gm 32 33 12 Pa))&&(a9 gx jj 0x228a28e3 10 Pb))&&(a9 gm 32 33 12 Pc)))&&((((a9 ie 2080 2145 8 Mu)&&(a9 ie 2080 2275 8 Mv))&&(a9 gx 32 33 9 Pd))&&(a9 gx 32 33 9 Pe)))&&(((((((a9 gx 32 32 9 Pg)&&(a9 gx 32 33 9 Ph))&&(a9 gx jc 0x249228a4924 9 Pi))&&(a9 ic 32 32 9 Pk))&&((((a9 ic 32 32 9 Pm)&&(a9 ic 32 33 9 Pn))&&(a9 ic 32 32 9 Po))&&(a9 ic jc 0x249249238e2 9 Pp)))&&((((a9 ie 2080 2080 7 My)&&(a9 ie 0 0 7 Mz))&&(a9 gm yz yy 12 Pr))&&(a9 ia ii 0x8a28a28a2 9 Ps)))&&((((a9 gr ii 0x8a28a1864 9 Pw)&&(a9 gc gz 0x921863 11 Py))&&(a9 gc 32 33 10 Qb))&&(a9 ia gz 0x8628a3 9 Qd))))&&(((((((a9 gc 32 32 10 Qe)&&(a9 ip gz 0x8a18e2 9 Qg))&&(a9 ip 32 33 9 Qh))&&(a9 ip gz 0x8e28a3 9 Qi))&&((((a9 ip 32 32 9 Qk)&&(a9 ip jt 0x22922 9 Ql))&&(a9 gc 32 32 10 Qm))&&(a9 gc 32 34 10 Qn)))&&((((a9 gc 32 33 10 Qo)&&(a9 gc jj 0x238e4923 10 Qq))&&(a9 gr 32 32 9 Qs))&&(a9 gc 32 32 10 Qt)))&&((((a9 ia 32 32 9 Qu)&&(a9 gc 32 32 10 Qv))&&(a9 gc 32 32 10 Qz))&&(a9 gc 32 34 10 Rb))))&&(((((((a9 gc 32 32 10 Rc)&&(a9 gc jt 0x238e3 10 Rd))&&(a9 ip 2080 2144 8 Mq))&&(a9 ip jj 0x218a08a2 8 Mr))&&((((a9 gr 32 32 9 Rf)&&(a9 gr 32 32 9 Rg))&&(a9 gr 32 33 9 Rh))&&(a9 gr gz 0x8a48a3 9 Ri)))&&((((a9 gc jc 0x218e2924863 10 Mg)&&(a9 gc 32 32 10 Mh))&&(a9 gr 32 32 9 Rm))&&(a9 gr gz 0x8a18a2 9 Rn)))&&((((a9 gr 32 33 9 Ro)&&(a9 gr ii 0x8e48638e3 9 Rp))&&(a9 gc ii 0x8218e3963 10 Rq))&&(a9 ju 32 33 8 Mo))))=AC:=by decide +kernel
abbrev vC:=H f6
abbrev vE:=F f6
abbrev vF:=E f6
abbrev vG:=G f6
lemma f7:((((((((((a9 ju jt 0x218a1 8 Nc)&&(a9 ju 2080 2209 8 Nd))&&(a9 gc ii 0x865924922 10 Rr))&&(a9 gc 32 32 10 Rs))&&((((a9 gc 32 32 10 Rt)&&(a9 ia 2080 2145 8 Ru))&&(a9 ia 32 32 8 Rv))&&(a9 ia 2080 2273 8 Mp)))&&((((a9 ia 2080 2145 8 Nf)&&(a9 ia ii 0x8618a28a2 8 Ng))&&(a9 gc jp 0x8638e6924961921 10 Ry))&&(a9 gr jj 0x218628a0 8 Sb)))&&((((a9 gc jc 0x218e59248a2 10 Sc)&&(a9 gc pd 0x964924921922 10 Sd))&&(a9 gh gz 0x864921 9 Sf))&&(a9 gh gz 0x921921 9 Sg)))&&(((((((a9 gh gz 0x862924 9 Sj)&&(a9 gh jj 0x21864921 9 Sk))&&(a9 gh gz 0x9218e4 9 Sl))&&(a9 gg 32 34 10 Ms))&&((((a9 gg 32 32 10 Mt)&&(a9 gg 32 32 10 Sm))&&(a9 gg 32 32 10 Sn))&&(a9 gg 32 33 10 So)))&&((((a9 gh 2080 2083 8 Sp)&&(a9 gh 32 32 8 Mi))&&(a9 gh 2080 2147 8 Mj))&&(a9 gh 32 32 8 Mk)))&&((((a9 gh 2080 2147 8 Ml)&&(a9 gh 32 32 8 Mm))&&(a9 gh 2080 2275 8 Mn))&&(a9 gg jj 0x21864863 10 Sq))))&&(((((((a9 gg jj 0x218e4861 10 Sr)&&(a9 gg kk 0x269a3965861865 10 Ss))&&(a9 gg 2080 2080 10 Sv))&&(a9 gg ii 0x924865863 10 Sw))&&((((a9 gg 32 32 10 Sx)&&(a9 gg 32 32 10 Sy))&&(a9 gg 32 32 10 Sz))&&(a9 gg ix 0x8a39659658649248e3 10 Ta)))&&((((a9 c7 pd 0x9259249238e3 14 Tb)&&(a9 ib 32 32 12 Tf))&&(a9 ib 32 32 12 Ti))&&(a9 ib 32 32 12 Tj)))&&((((a9 ib 32 32 12 Tk)&&(a9 ib jp 0x9e79a29e78a19e7 12 Tm))&&(a9 ib 32 32 12 Tn))&&(a9 ir 32 32 10 Tp))))&&(((((((a9 jm 32 32 9 Tr)&&(a9 jm 32 33 9 Ts))&&(a9 jm 32 32 9 Tt))&&(a9 jm jt 0x22864 9 Tu))&&((((a9 ir ii 0x8218e2964 10 Tv)&&(a9 ir jj 0x238a4922 10 Tx))&&(a9 ir jc 0x21865962921 10 Ty))&&(a9 ib ix 0x8638e28e79279e49e2 12 Tz)))&&((((a9 gm ix 0x9a38e38e79e79e69a5 12 Ua)&&(a9 gx ii 0x8e28a5965 10 Ub))&&(a9 gm 32 33 12 Uc))&&(a9 gm 32 33 12 Ud)))&&((((a9 gm 32 32 12 Ue)&&(a9 gm 32 32 12 Uf))&&(a9 ie jt 0x20863 8 Uh))&&(a9 it 32 33 9 Ui))))=AC:=by decide +kernel
abbrev vI:=H f7
abbrev vJ:=F f7
abbrev vK:=E f7
abbrev vL:=G f7
lemma f8:((((((((((a9 it 32 32 9 Uj)&&(a9 it 32 33 9 Uk))&&(a9 gn jj 0x22922920 9 Ul))&&(a9 it jj 0x22924922 9 Um))&&((((a9 gn 32 32 9 Un)&&(a9 gn 32 32 9 Uo))&&(a9 gn 32 32 9 Up))&&(a9 gn 32 32 9 Uq)))&&((((a9 gn ii 0x9239218e1 9 Ur)&&(a9 gm vq vp 12 Ut))&&(a9 c7 kk 0x249259e59238e3 14 Uy))&&(a9 c7 jp 0xa649679278e38e3 14 Uz)))&&((((a9 il 2080 2144 9 Va)&&(a9 il gz 0x824923 9 Vb))&&(a9 il 2080 2082 9 Vc))&&(a9 il 32 33 9 Vd)))&&(((((((a9 il 32 32 9 Ve)&&(a9 il ii 0x8a28a48e4 9 Vf))&&(a9 il gz 0x862923 9 Vg))&&(a9 gq kk 0x218a28a4922864 10 Vh))&&((((a9 gp 2080 2080 11 Vj)&&(a9 gp 2080 2080 11 Vm))&&(a9 gp 2080 2081 11 Vn))&&(a9 gp 2080 2146 11 Vo)))&&((((a9 gp 32 33 11 Vp)&&(a9 gp 32 33 11 Vq))&&(a9 gp 32 33 11 Vr))&&(a9 gp 32 33 11 Vs)))&&((((a9 gp 32 33 11 Vt)&&(a9 gp 32 34 11 Vu))&&(a9 iw 2080 2083 8 Vv))&&(a9 iw 32 33 8 Vw))))&&(((((((a9 iw jt 0x228e3 8 Vx)&&(a9 iw 32 33 8 Vy))&&(a9 iw 32 32 8 Kd))&&(a9 iw gz 0x8a28a2 8 Ke))&&((((a9 gn 2080 2209 8 Kf)&&(a9 gn jt 0x238e1 8 Kg))&&(a9 gn 32 32 8 Kh))&&(a9 gn 32 32 8 Ki)))&&((((a9 gn 32 32 8 Kj)&&(a9 gn gz 0x8e28a1 8 Kk))&&(a9 gq 2080 2080 9 Kl))&&(a9 gq 2080 2080 9 Km)))&&((((a9 gq 2080 2080 9 Kn)&&(a9 gq 32 34 9 Ko))&&(a9 gq 32 32 9 Kp))&&(a9 gq 32 32 9 Kq))))&&(((((((a9 gq 2080 2210 9 Kr)&&(a9 gq ii 0x8639238e4 9 Ks))&&(a9 im 32 32 9 Nb))&&(a9 im 32 32 9 Nj))&&((((a9 im 32 31 9 Nk)&&(a9 im kk 0x228a28a49238a3 9 Nl))&&(a9 im 32 32 9 Mf))&&(a9 gp kd yx 11 Kt)))&&((((a9 je 2080 2145 8 Ku)&&(a9 je 32 32 8 Kv))&&(a9 je 32 32 8 Kw))&&(a9 je jt 0x218e1 8 Kx)))&&((((a9 ic 32 32 9 Ky)&&(a9 jw 32 33 9 Kz))&&(a9 jw gz 0x8a38a3 9 La))&&(a9 jw 32 33 9 Lb))))=AC:=by decide +kernel
abbrev vM:=H f8
abbrev vN:=F f8
abbrev vO:=E f8
abbrev vQ:=G f8
lemma m5:(((((((a9 jw gz 0x8a48a2 9 Lc)&&((a9 jw ii 0x922924922 9 Ld)&&(a9 jg 32 34 10 Le)))&&(a9 jg 32 33 10 Lf))&&((a9 jg 32 34 10 Lg)&&(a9 jg 32 34 10 Lh)))&&((((a9 jg kk 0x23865965924861 10 Li)&&((a9 c7 ke vf 14 Lm)&&(a9 c7 jp 0x8e38e49238e38e4 14 Lp)))&&(a9 c7 0x20820820820820820 0x229269a69249a68e3 14 Ls))&&((a9 jk 32 32 10 Me)&&(a9 jk 32 32 10 Na))))&&((((a9 jk gz 0x8e1961 10 Nh)&&((a9 jk jc 0x218638e5864 10 Ni)&&(a9 c7 ix 0x9e59e79e39238e3925 14 Lu)))&&(a9 ik gz 0x8e08e3 9 Lv))&&((a9 ik 2080 2210 9 Lw)&&(a9 ik ii 0x8e29238e3 9 Lx))))&&((((a9 ik 32 34 9 Ly)&&((a9 ik 32 33 9 Lz)&&(a9 ik 32 32 9 Ma)))&&(a9 ik jt 0x238e3 9 Mb))&&((a9 ik ii 0x8e39248e3 9 Mc)&&(a9 c7 gy th 14 Md))))=AC:=by decide +kernel
abbrev qW:=H m5
abbrev qi:=F m5
abbrev qj:=E m5
abbrev qk:=G m5
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 8915106 160 8914946 255 0 0 4 [] bB ec)&&(a7 ig 4294987808 35433611269 lx 0 0 6 [] Zs dt))&&(a7 uc 4295229472 35442919749 0x7ffffff 32 33 6 [] Zt dt))&&(a7 kq 12887261216 35442917389 ij jt 0x218e1 8 [] Zu dt))&&((((a7 rr 5138022528 53764164864 iu jj 0x208a28a4 9 [] Zv dw)&&(a7 wm 537137152 25296896 511 0 0 4 [] Zw ea))&&(a7 lr 4299161728 yq 0x3ffff 32 34 7 [] Zx ee))&&(a7 iq tf sf pc 32 33 9 [] Zy en)))&&((((a7 iq tf sf pc 32 33 9 [4032] Zz er)&&(a7 iq tf sf pc 32 33 9 [63,4032,ga] aB ek))&&(a7 mr 537153536 93454336 lx 2080 2210 7 [] aE fb))&&(a7 uj 12891193344 17180917760 255 0 0 4 [] aG dy)))&&((((a7 yl 8596226048 17179870720 511 0 0 3 [] Oh ej)&&(a7 kc 9261023264 34359738376 255 0 0 4 [] Oi dt))&&(a7 iv ss yi lx 32 33 6 [] Oj dt))&&(a7 iv ss yi lx 0 0 5 [] Pt a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 wx 5104549888 51616284672 jo 2080 2211 8 [] Ok fb)&&(a7 zu 843055232 77073664 ij 2080 2210 7 [] Ol ej))&&(a7 yv 12886999168 2149057280 lx 0 0 5 [] Om a5))&&(a7 ni td xd ij 32 32 6 [] Qx a5))&&((((a7 mg 9263382528 35458646016 lx 0 0 5 [] Oo du)&&(a7 nt 4601413632 20486553600 ij 2080 2145 7 [] Op dy))&&(a7 we 843317376 25693248 jo gz 0x8638e3 8 [] Oq ej))&&(a7 ks 4299251840 yq jo jt 0x228e3 8 [] Os ef)))&&((((a7 gm lg la gv 32 32 12 [] Ou fa)&&(a7 jx 4865417216 yf lx 2080 2210 7 [] Ov eo))&&(a7 ic pl mw gb gz 0x8a28e5 10 [] Ow es))&&(a7 oi nx yc gi 32 32 11 [] Ox ez)))&&((((a7 gm lg la gv 32 32 12 [fu] Oy fd)&&(a7 gm lg la gv 32 32 12 [fu,fv] Oz eh))&&(a7 gm lg la gv 32 33 12 [fw,fu,fv] Pa fm))&&(a7 gm lg la gv 32 33 12 [fw,ft,fu,fv] Pc ex)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 vb 306446336 17301523 lx 0 0 4 [] Rj a5)&&(a7 xz 4294987776 35433613632 0x3ffff 0 0 3 [] Qw a5))&&(a7 sv 8760066048 3238526987 ij 2080 2209 6 [] Rw ec))&&(a7 ie oz sh iu 2080 2145 8 [] Mu ff))&&((((a7 ie oz sh iu 2080 2275 8 [4032] Mv dt)&&(a7 gx pm ou lv 32 33 9 [] Pd es))&&(a7 gx pm ou lv 32 33 9 [fq] Pe ek))&&(a7 aa2 570687520 93847559 pr 32 32 8 [] Pf eh)))&&((((a7 gx pm ou lv 32 32 9 [fq,fr] Pg eh)&&(a7 gx pm ou lv 32 33 9 [ga,fq,fr] Ph er))&&(a7 xy 4295249920 35443050816 pr 32 33 6 [] Pj dz))&&(a7 ic pl mw gb 32 32 9 [] Pk eu)))&&((((a7 F2 843055264 8915986 jo 32 32 8 [] Pl ee)&&(a7 ic pl mw gb 32 32 9 [fz] Pm ek))&&(a7 ic pl mw gb 32 33 9 [fz,fr] Pn es))&&(a7 ic pl mw gb 32 32 9 [fz,fq,fr] Po eh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v5:(((((a7 ul 13055033472 3306685263 gi 32 32 10 [] Pq dx)&&((a7 ie oz sh iu 2080 2080 7 [] My eb)&&(a7 ie oz sh iu 0 0 7 [4032] Mz a5)))&&((a7 ia ny nr gj ii 0x8a28a28a2 9 [] Ps dt)&&((a7 jn 4865417248 36574461958 jo gz 0x861861 7 [] Pu a5)&&(a7 kr 9294618656 yg ij 2080 2146 7 [] Pv dt))))&&((a7 gr lu lq gb ii 0x8a28a1864 9 [] Pw dt)&&((a7 wc 809582624 76677140 jo jt 0x218e3 8 [] Px ew)&&(a7 gc jh jf gf gz 0x921863 11 [] Py ey))))&&((((a7 ko td 51606847488 lx 2080 2145 6 [] Pz ef)&&(a7 kn zj xe jo gz 0x8618e3 8 [] Qa ef))&&(a7 gc jh jf gf 32 33 10 [] Qb fe))&&(a7 kx 13556043776 35517497344 ij 32 33 7 [] Qc du)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 ia ny nr gj gz 0x8628a3 9 [] Qd ev)&&(a7 gc jh jf gf 32 32 10 [ft] Qe ev))&&(a7 xu 4865392672 37664849927 pr 32 32 7 [] Qf dz))&&(a7 ip pn ov gb gz 0x8a18e2 9 [] Qg fc))&&((((a7 ip pn ov gb 32 33 9 [63] Qh em)&&(a7 ip pn ov gb gz 0x8e28a3 9 [63,fr] Qi el))&&(a7 xt 4865421312 37664980992 jo 32 32 8 [] Qj eo))&&(a7 ip pn ov gb 32 32 9 [63,fz,fr] Qk eo)))&&((((a7 gc jh jf gf 32 32 10 [ft,fu] Qm el)&&(a7 gc jh jf gf 32 34 10 [ft,fx,fu] Qn ey))&&(a7 gc jh jf gf 32 33 10 [ft,fx,fu,fv] Qo eu))&&(a7 oj 13589602304 yf pr 32 32 6 [] Qp a5)))&&((((a7 kn zj xe jo 2080 2274 8 [] Qr ew)&&(a7 gr lu lq gb 32 32 9 [] Qs fh))&&(a7 gc jh jf gf 32 32 10 [fz] Qt fh))&&(a7 ia ny nr gj 32 32 9 [] Qu ep)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 gc jh jf gf 32 32 10 [fz,ft] Qv ep)&&(a7 gc jh jf gf 32 32 10 [fz,ft,fu] Qz er))&&(a7 lp 8589975584 yg lx 0 0 7 [] Ra fg))&&(a7 gc jh jf gf 32 34 10 [fz,fw,ft,fu] Rb fg))&&((((a7 gc jh jf gf 32 32 10 [fz,fw,ft,fu,fv] Rc fc)&&(a7 ip pn ov gb 2080 2144 8 [] Mq ec))&&(a7 ip pn ov gb jj 0x218a08a2 8 [63] Mr a5))&&(a7 ll ss 34426850060 ij 32 32 7 [] Re dt)))&&((((a7 gr lu lq gb 32 32 9 [] Rf fi)&&(a7 gr lu lq gb 32 32 9 [ft] Rg eg))&&(a7 gr lu lq gb 32 33 9 [ft,fu,fv] Rh em))&&(a7 uw 838938784 16911443 gj gz 0x8638a2 8 [] Rx ds)))&&((((a7 gc jh jf gf 32 32 10 [fw] Mh dw)&&(a7 ra 4295258112 37591056384 ij 2080 2144 6 [] Rk dv))&&(a7 jl zb yd gj 2080 2083 8 [] Rl ea))&&(a7 gr lu lq gb 32 32 9 [] Rm fk)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 gr lu lq gb gz 0x8a18a2 9 [ft] Rn ei)&&(a7 gr lu lq gb 32 33 9 [ft,fu,fv] Ro eo))&&(a7 ju aa1 16910923 gj 32 33 8 [] Mo ev))&&(a7 zz 838938752 16911424 ij 0 0 6 [] Sh ee))&&((((a7 ju aa1 16910923 gj jt 0x218a1 8 [fz] Nc et)&&(a7 ju aa1 16910923 gj 2080 2209 8 [4032,fz] Nd du))&&(a7 gc jh jf gf 32 32 10 [] Rs dz))&&(a7 gc jh jf gf 32 32 10 [] Rt dt)))&&((((a7 ia ny nr gj 2080 2145 8 [] Ru dv)&&(a7 ia ny nr gj 32 32 8 [fz] Rv dw))&&(a7 ia ny nr gj 2080 2273 8 [fz,fr] Mp ea))&&(a7 ia ny nr gj 2080 2145 8 [fz,fq,fr] Nf ec)))&&((((a7 zw 809848832 93454336 ij 32 32 6 [] Sa a5)&&(a7 ia ny nr gj ii 0x8618a28a2 8 [63,fz,fq,fr] Ng a5))&&(a7 gr lu lq gb jj 0x218628a0 8 [] Sb a5))&&(a7 md 5138022432 53764161558 iu 2080 2274 8 [] Se dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 zx 809582592 76680448 ij 0 0 7 [] Si ee)&&(a7 gh lw lc gj jj 0x21864921 9 [4032,fz,fq] Sk eg))&&(a7 gg kt kh fy 32 34 10 [] Ms ep))&&(a7 gg kt kh fy 32 32 10 [63] Mt du))&&((((a7 gg kt kh fy 32 32 10 [] Sm ea)&&(a7 gg kt kh fy 32 32 10 [fq] Sn er))&&(a7 gg kt kh fy 32 33 10 [63,fq] So eu))&&(a7 gh lw lc gj 2080 2083 8 [] Sp du)))&&((((a7 gh lw lc gj 32 32 8 [] Mi eg)&&(a7 gh lw lc gj 32 32 8 [4032,fz,fq] Mk eg))&&(a7 gh lw lc gj 32 32 8 [4032,fz,fq,fr] Mm du))&&(a7 jl zb yd gj gz 0x8628a1 9 [] Su dt)))&&((((a7 gg kt kh fy 2080 2080 10 [] Sv dt)&&(a7 gg kt kh fy 32 32 10 [] Sx ec))&&(a7 gg kt kh fy 32 32 10 [63,4032,fr,fw,ft,fu,fv] Sy ea))&&(a7 gg kt kh fy 32 32 10 [63,4032,fq,fr,fw,ft,fu,fv] Sz dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a7 mb zg xb gj gz 0x8648a1 9 [] Tc ef)&&(a7 ib nf mt gu 32 32 12 [] Tf fl))&&(a7 wz 4299243552 51549179156 0x3ffffffffffff 32 33 8 [] Tg ee))&&(a7 ib nf mt gu 32 32 12 [fq] Ti ew))&&((((a7 ib nf mt gu 32 32 12 [63,fq] Tj ef)&&(a7 ib nf mt gu 32 32 12 [63,fz,fq] Tk ee))&&(a7 ib nf mt gu 32 32 12 [63,4032,fz,ga,fq] Tn fp))&&(a7 ya 570699808 37606785027 0x3fffffffffffff jt 0x20861 8 [] To ed)))&&((((a7 ir vi tu fy 32 32 10 [] Tp dw)&&(a7 kg 4295258144 37591056391 iu jt 0x208a2 8 [] Tq dv))&&(a7 jm vj ug pp 32 32 9 [] Tr el))&&(a7 jm vj ug pp 32 33 9 [fx] Ts ey)))&&((((a7 jm vj ug pp 32 32 9 [fx,fv] Tt fe)&&(a7 ir vi tu fy ii 0x8218e2964 10 [] Tv dv))&&(a7 ni td xd ij 0 0 7 [] Tw ee))&&(a7 gm lg la gv 32 33 12 [fq] Uc ep)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a7 gm lg la gv 32 33 12 [63,fq] Ud et)&&(a7 gm lg la gv 32 32 12 [63,4032,fq] Ue fa))&&(a7 gm lg la gv 32 32 12 [63,4032,ga,fq] Uf eg))&&(a7 kv oz 35526803456 jo 2080 2145 7 [] Ug du))&&((((a7 ie oz sh iu jt 0x20863 8 [] Uh du)&&(a7 it nx uh gb 32 33 9 [] Ui ep))&&(a7 it nx uh gb 32 32 9 [63] Uj ei))&&(a7 it nx uh gb 32 33 9 [63,fq] Uk et)))&&((((a7 gn js ld gb jj 0x22922920 9 [] Ul dt)&&(a7 gn js ld gb 32 32 9 [] Un ei))&&(a7 gn js ld gb 32 32 9 [fq] Uo fa))&&(a7 gn js ld gb 32 32 9 [ga,fq] Up eg)))&&((((a7 gn js ld gb 32 32 9 [ga,fq,fr] Uq ep)&&(a7 lm 9296937088 37606656576 gb gz 0x8628e3 8 [] Us du))&&(a7 aa5 306446464 85460288 ij 32 32 7 [] Uu ed))&&(a7 s2 843145248 77201430 gj gz 0x8e48a1 9 [] Uv ef)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a7 xh 13589606560 37664983887 tg 32 32 12 [] Ux ev)&&(a7 il oy ow fy 2080 2144 9 [] Va du))&&(a7 il oy ow fy gz 0x824923 9 [fu] Vb ds))&&(a7 il oy ow fy 2080 2082 9 [fw,fu] Vc dt))&&((((a7 il oy ow fy 32 33 9 [fw,fu,fv] Vd dv)&&(a7 il oy ow fy 32 32 9 [fz,fw,fu,fv] Ve dz))&&(a7 il oy ow fy ii 0x8a28a48e4 9 [fz,fw,fx,fu,fv] Vf eb))&&(a7 il oy ow fy gz 0x862923 9 [4032,fz,fw,fx,fu,fv] Vg a5)))&&((((a7 gq nl mx gi kk 0x218a28a4922864 10 [] Vh dv)&&(a7 ts 843317408 54786526291 gi 32 32 10 [] Vi ea))&&(a7 gp ku kp gl 2080 2080 11 [] Vj ea))&&(a7 rt 12887261344 37590928207 aa8 32 32 10 [] Vk ds)))&&((((a7 iy zi xc gi 32 32 10 [] Vl eb)&&(a7 gp ku kp gl 2080 2080 11 [fq] Vm ec))&&(a7 gp ku kp gl 2080 2081 11 [] Vn eb))&&(a7 gp ku kp gl 2080 2146 11 [] Vo dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a7 gp ku kp gl 32 33 11 [63,4032,ga,fq] Vp dy)&&(a7 gp ku kp gl 32 33 11 [63,4032,ga,fq,gk] Vq dw))&&(a7 gp ku kp gl 32 33 11 [63,4032,ga,fq,fr,gk] Vr ed))&&(a7 gp ku kp gl 32 33 11 [63,4032,ga,fq,fr,ft,gk] Vs ds))&&((((a7 gp ku kp gl 32 33 11 [63,4032,ga,fq,fr,fw,ft,gk] Vt dt)&&(a7 gp ku kp gl 32 34 11 [63,4032,ga,fq,fr,fw,ft,gk,fv] Vu dz))&&(a7 iw rj ml iu 2080 2083 8 [] Vv dy))&&(a7 iw rj ml iu 32 33 8 [gk] Vw dz)))&&((((a7 iw rj ml iu jt 0x228e3 8 [fx,gk] Vx ds)&&(a7 iw rj ml iu 32 33 8 [fw,fx,gk] Vy dw))&&(a7 iw rj ml iu 32 32 8 [fr,fw,fx,gk] Kd ed))&&(a7 iw rj ml iu gz 0x8a28a2 8 [fr,fw,ft,fx,gk] Ke a5)))&&((((a7 gn js ld gb 2080 2209 8 [] Kf ec)&&(a7 gn js ld gb jt 0x238e1 8 [63] Kg ea))&&(a7 gn js ld gb 32 32 8 [63,fq] Kh dx))&&(a7 gn js ld gb 32 32 8 [63,ga,fq] Ki du)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 gn js ld gb 32 32 8 [63,ga,fq,fu] Kj dw)&&(a7 gn js ld gb gz 0x8e28a1 8 [63,ga,fq,fr,fu] Kk a5))&&(a7 gq nl mx gi 2080 2080 9 [] Kl ed))&&(a7 gq nl mx gi 2080 2080 9 [ft] Km dz))&&((((a7 gq nl mx gi 2080 2080 9 [ft,fx] Kn ds)&&(a7 gq nl mx gi 32 34 9 [fw,ft,fx] Ko ec))&&(a7 gq nl mx gi 32 32 9 [63,fw,ft,fx] Kp dv))&&(a7 gq nl mx gi 32 32 9 [63,fz,fw,ft,fx] Kq eb)))&&((((a7 gq nl mx gi 2080 2210 9 [63,4032,fz,fw,ft,fx] Kr dt)&&(a7 im js sg gi 32 32 9 [] Nb en))&&(a7 im js sg gi 32 32 9 [fw] Nj fo))&&(a7 im js sg gi 32 31 9 [fw,fx] Nk ff)))&&((((a7 im js sg gi 32 32 9 [4032] Mf a5)&&(a7 je vk ui ij 2080 2145 8 [] Ku ey))&&(a7 je vk ui ij 32 32 8 [fz] Kv fd))&&(a7 je vk ui ij 32 32 8 [fz,ga] Kw ez)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 je vk ui ij jt 0x218e1 8 [fz,ga,fr] Kx dt)&&(a7 ic pl mw gb 32 32 9 [] Ky dt))&&(a7 jw ux vn gb 32 33 9 [] Kz es))&&(a7 jw ux vn gb gz 0x8a38a3 9 [fq] La er))&&((((a7 jw ux vn gb 32 33 9 [63,fq] Lb eh)&&(a7 jw ux vn gb gz 0x8a48a2 9 [63,ga,fq] Lc eu))&&(a7 jg su sn fy 32 34 10 [] Le es))&&(a7 jg su sn fy 32 33 10 [fq] Lf eh)))&&((((a7 jg su sn fy 32 34 10 [ga,fq] Lg en)&&(a7 jg su sn fy 32 34 10 [4032,ga,fq] Lh ek))&&(a7 xi 13589606528 37664983872 gf 32 32 10 [] Lj du))&&(a7 xr 4865421440 37664983360 gb 2080 2209 8 [] Lk dt)))&&((((a7 pv 9296936992 37606653963 gb gz 0x8a28a2 9 [] Ll er)&&(a7 xg 13591965696 mw fy 32 32 10 [] Ln ed))&&(a7 oi nx yc gi 32 32 10 [] Lo du))&&(a7 xk 9296982016 37606785024 gb jt 0x22822 8 [] Lq du)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v3:(((((a7 ns te ml gf 32 33 10 [] Mw ef)&&((a7 ns te ml gf jc 0x218e28a2922 10 [gk] Mx dv)&&(a7 ym te 20486554967 gu 32 32 11 [] Lr dv)))&&((a7 yj 13294108672 18338545693 gb 32 33 8 [] Lt dz)&&((a7 jk vg uf gf 32 32 10 [] Me en)&&(a7 jk vg uf gf 32 32 10 [fw] Na et))))&&((a7 jk vg uf gf gz 0x8e1961 10 [fw,fu] Nh fj)&&((a7 ik nz nq fy gz 0x8e08e3 9 [] Lv dv)&&(a7 ik nz nq fy 2080 2210 9 [fz] Lw ec))))&&((((a7 ik nz nq fy ii 0x8e29238e3 9 [63,fz] Lx dx)&&(a7 ik nz nq fy 32 34 9 [63,fz,ga] Ly dt))&&(a7 ik nz nq fy 32 33 9 [63,fz,ga,fv] Lz du))&&(a7 ik nz nq fy 32 32 9 [63,fz,ga,fu,fv] Ma dz)))=AC:=by decide +kernel
lemma s0:U 8915106 ec 4:=d8 (O (H qX)) a6 (H (H q7))
lemma s1:U tw ea 4:=a4 (O (H qY)) s0
lemma g8:U ab0 dy 4:=a4 (N (H qY)) s1
lemma R4:U vo ds 4:=a4 (O (F qY)) g8
lemma Hi:U wu ds 4:=a4 (N (F qY)) R4
lemma Ar:U oe ds 4:=a4 (O (E qY)) Hi
lemma E1:U rp ds 4:=a4 (N (E qY)) Ar
lemma R5:U rb dt 4:=a4 (O (G qY)) E1
lemma E2:U nj dx 4:=a4 (N (G qY)) R5
lemma bC:U ot dz 4:=a4 (O (H qZ)) E2
lemma Al:U sd dw 4:=a4 (N (H qZ)) E2
lemma Gv:U ue dw 4:=a4 (O (F qZ)) Al
lemma o9:U ig dt 6:=d8 (N (H qX)) a6 (F (H q7))
lemma Gw:U nh dx 6:=a4 (O (E qZ)) (a4 (N (F qZ)) o9)
lemma Am:U kf dx 6:=a4 (N (E qZ)) Gw
lemma L9:U kf ds 6:=a4 (O (G qZ)) Am
lemma R1:U jd dz 6:=a4 (N (G qZ)) L9
lemma An:U me dw 6:=a4 (O (H yV)) R1
lemma M0:U oh dw 6:=a4 (N (H yV)) An
lemma aH:U mh dw 6:=a4 (O (F yV)) M0
lemma Gx:U jd dw 6:=a4 (N (F yV)) An
lemma aI:U uc dt 6:=d8 (O (F qX)) (I R5 a6) (E (H q7))
lemma aJ:U wv dw 6:=a4 (O (E yV)) aI
lemma Ao:U kq dt 8:=d8 (N (F qX)) (I (a4 (N (E yV)) o9) (I R5 (I (a4 (O (G yV)) o9) a6))) (G (H q7))
lemma Ap:U uz dx 8:=a4 (N (G yV)) Ao
lemma aK:U yn dw 8:=a4 (O (H yW)) Ap
lemma Gy:U rr dw 9:=d8 (O (E qX)) (I Gv (I aH (I M0 (I aJ (I aK a6))))) (H (F q7))
lemma aL:U wm ea 4:=d8 (N (E qX)) a6 (F (F q7))
lemma Gz:U wk ds 4:=a4 (N (H yW)) aL
lemma aM:U xw dz 4:=a4 (O (F yW)) Gz
lemma Ha:U vh dw 4:=a4 (N (F yW)) bC
lemma aO:U nv dw 6:=a4 (N (E yW)) M0
lemma aP:U mz ed 8:=a4 (N (G yW)) Ao
lemma aQ:U nt dz 8:=a4 (O (H wF)) aP
lemma Hb:U tq dz 8:=a4 (N (H wF)) aQ
lemma C1:U lr ee 7:=d8 (O (G qX)) (I (b9 zR g8) a6) (E (F q7))
lemma Aq:U tb en 7:=a4 (O (E wF)) C1
lemma G7:U rk ee 7:=a4 (N (E wF)) C1
lemma aR:U np er 7:=a4 (O (G wF)) G7
lemma Hc:U zm dy 4:=a4 (N (G wF)) g8
lemma aS:U zk dx 4:=a4 (O (H rC)) E2
lemma Hd:U aa9 ds 4:=a4 (O (F rC)) E1
lemma aT:U yh dx 4:=a4 (N (F rC)) E1
lemma aU:U ot ds 4:=a4 (O (E rC)) bC
set_option maxHeartbeats 0 in
lemma q5a:a7 iq tf sf pc jc 0x24924924924 9 [63,4032] aA eh=AC:=by decide +kernel
lemma aV:U tb ek 7:=a4 (O (H uV)) C1
lemma aW:U ye ds 6:=a4 (N (H uV)) aI
lemma aX:U zd ds 6:=a4 (O (F uV)) aJ
lemma aY:U ze ds 6:=a4 (N (F uV)) aX
set_option maxHeartbeats 0 in
lemma q5b:a7 iq tf sf pc ii 0x8a2924924 9 [63,4032,ga,fr] aC ds=AC:=by decide +kernel
lemma R2:U iq ds 9:=i7 (c5 4032 (O zS) (b8 (b4 qV (H (H vC))) (I Aq a6) (G (F q7))) (c4 (N zS) (c5 63 zT (b8 (b4 qV (F (H vC))) (I aR a6) (H (E q7))) (c4 (N (H uW)) (c5 ga xZ (b8 (b4 qV (E (H vC))) (I (b9 (O yX) E1) (I (b9 (O yX) R4) (I (b9 (N yX) aS) (I (b9 (O yX) Hd) (I (b9 (N yX) aT) (I (b9 (O yX) aU) (I (b9 (N yX) (a4 (N (E rC)) E2)) a6))))))) q5a) (c4 (N (G uV)) (c5 fr yA (b8 (b4 qV (G (H vC))) (I aV a6) (F (E q7))) (c4 (N (E uV)) (b8 (b4 qV (H (F vC))) (I R4 (I Hd (I aU (I E1 (I aW (I aY a6)))))) q5b)))))))))
lemma M1:U jb dy 9:=a4 (O (E uW)) R2
lemma He:U tn dw 9:=a4 (O (G uW)) Gy
set_option maxHeartbeats 0 in
lemma q5c:a7 iy zi xc gi zp zo 11 [] aD dw=AC:=by decide +kernel
lemma G8:U iy dw 11:=d8 (N (G qX)) (I Gv (I aH (I Gx (I M0 (I Gy (I aK (I Ha (I An (I (a4 (O (E yW)) Gw) (I aO (I (a4 (O (G yW)) Ap) (I (a4 (O (F wF)) Hb) (I (a4 (N (E uW)) M1) (I He (I (a4 (N (G uW)) Gy) a6))))))))))))))) q5c
lemma aZ:U oe dt 4:=a4 (O (F xD)) Ar
lemma Hf:U kf eh 7:=a4 (N (E xD)) (d8 (O (H yY)) (I (b9 (N (F xD)) aZ) (I (b9 (O (E xD)) aL) a6)) (E (E q7)))
lemma Hg:U jd em 7:=a4 (O (G xD)) Hf
lemma bA:U uj dy 4:=d8 (N (H yY)) a6 (G (E q7))
lemma Hh:U oq dt 4:=a4 (N (G xD)) bA
lemma Dz:U ud ea 4:=a4 (O (H yZ)) E2
lemma J9:U kc dt 4:=d8 (N (F yY)) a6 (F (G q7))
lemma B7:U iv dt 6:=d8 (O (E yY)) (I J9 a6) (E (G q7))
lemma X0:U li ed 6:=a4 (N (H yZ)) B7
lemma Ea:U li dx 6:=a4 (O (F yZ)) X0
lemma P7:d5 iv 5:=A5 (N (E yY)) a6 (G (G q7))
lemma Et:d5 wg 5:=d9 (a4 (N (F yZ)) (c8 P7))
lemma Eu:d5 li 5:=d9 (a4 (O (E yZ)) (c8 Et))
lemma Ev:d5 ko 5:=d9 (a4 (N (E yZ)) (c8 Eu))
lemma Eb:U ol em 8:=a4 (O (G yZ)) (d8 (O (G yY)) (I (b9 (O (E xD)) Dz) (I (c6 2031 Ev) a6)) (H (H q8)))
lemma K0:U lk ds 4:=a4 (O (H zU)) J9
lemma D6:U my dy 4:=a4 (N (H zU)) K0
lemma D7:U ox dy 4:=a4 (O (F zU)) D6
lemma P2:U pt ej 7:=a4 (O (E zU)) (d8 (N (G yY)) (I (b9 q5h D7) (I (b9 q5h Hc) a6)) (F (H q8)))
lemma Ec:U iv dw 6:=a4 (N (G zU)) B7
lemma Vz:d5 re 5:=d9 (a4 (O (H zA)) (c8 (A5 (O (H zB)) a6 (E (H q8)))))
lemma Wa:d5 yk 5:=d9 (a4 (N (H zA)) (c8 Vz))
lemma B8:d5 ig 5:=d9 (a4 (O (F zA)) (c8 Wa))
lemma v4:d5 iz 5:=d9 (a4 (N (F zA)) (c8 B8))
lemma K1:d5 wp 5:=d9 (a4 (O (E zA)) (c8 v4))
lemma K2:d5 wt 5:=d9 (a4 (N (E zA)) (c8 K1))
lemma C0:d5 jy 6:=d9 (a4 (O (G zA)) (c8 (A5 (N (H zB)) (I Ev a6) (G (H q8)))))
lemma Fe:d5 vz 6:=d9 (a4 (N (G zA)) (c8 C0))
lemma Od:d5 yu 6:=d9 (a4 (O (H wG)) (c8 Fe))
lemma Z1:d5 ll 6:=d9 (a4 (N (H wG)) (c8 C0))
set_option maxHeartbeats 0 in
lemma sG:a7 ru 13591642272 36584295182 oa pd 0x9a38a38a69a3 11 [] On em=AC:=by decide +kernel
lemma Ed:U ru em 11:=d8 (O (F zB)) (I Hg (I (b9 zV Ha) (I (b9 zV Gv) (I (a4 (N (G yZ)) Eb) (I (a4 (N (E zU)) P2) (I Eb (I (a4 (O (G zU)) P2) (I (b9 zV Al) a6)))))))) sG
lemma X1:U lk dz 4:=a4 (N (E wG)) K0
lemma X2:U sr dx 4:=a4 (O (G wG)) K0
lemma Ee:U wh dx 4:=a4 (N (G wG)) X2
lemma D8:U mg du 5:=d8 (N (F zB)) a6 (H (F q8))
lemma K3:U oo du 5:=a4 (O (H xG)) D8
lemma X3:U tc dv 5:=a4 (N (H xG)) K3
lemma Ef:U ab1 dv 5:=a4 (O (F xG)) X3
lemma G2:d5 lf 5:=d9 (a4 (N (F xG)) (c8 B8))
lemma Eg:d5 nv 5:=d9 (a4 (O (E xG)) (c8 G2))
lemma Wb:U nt dy 7:=d8 (O (E zB)) (I (c6 3071 Eg) (I (c6 3071 G2) a6)) (F (F q8))
lemma Wc:U 13315250 dv 7:=a4 (N (E xG)) Wb
lemma Wd:U 9320675 dv 7:=a4 (O (G xG)) Wc
lemma X4:U nm dv 7:=a4 (N (G xG)) Wd
lemma We:U we ej 8:=d8 (N (E zB)) (I (b9 q5h D7) (I (b9 q5h Hc) (I (b9 wA Ee) (I (b9 wA Ea) a6)))) (E (F q8))
lemma Wf:U xv el 8:=a4 (N (H rR)) We
lemma D9:U rv dy 4:=a4 (O (F rR)) D7
lemma Wg:U yo dv 5:=a4 (N (F rR)) X3
lemma y4:U ks ef 8:=d8 (O (G zB)) (I (b9 uX D9) (I (b9 uX D6) (I (b9 uS Wg) a6))) (G (F q8))
set_option maxHeartbeats 0 in
lemma sH:a7 kz 4865683584 37674944832 oa jc 0x268a28a3966 11 [] Ot el=AC:=by decide +kernel
lemma X5:U kz el 11:=d8 (N (G zB)) (I (b9 qp X1) (I (b9 zW Ef) (I (b9 zW X4) (I Wf (I (a4 (O (G rR)) y4) (I (a4 (N (G rR)) y4) (I (b9 zW (a4 (O (H vD)) E2)) a6))))))) sH
lemma Eh:U rs fa 11:=a4 (N (F vD)) X5
lemma Ei:U wo ds 4:=a4 (O (E vD)) bA
lemma Ej:U wr ds 4:=a4 (N (E vD)) Ei
lemma P3:U lh ds 4:=a4 (O (G vD)) Ej
lemma X6:U va ds 4:=a4 (N (G vD)) P3
lemma Ek:U ji ea 6:=a4 (O (H vS)) o9
lemma X7:U nd es 7:=a4 (N (H vS)) C1
lemma P5:U ki dw 4:=a4 (O (F vS)) X6
lemma X8:U jx eo 7:=d8 (O (H zC)) (I (b9 yB aM) (I (b9 yB (a4 (O (E vS)) (a4 (N (F vS)) P5))) a6)) (F (E q8))
lemma El:U ob es 7:=a4 (O (G vS)) X8
lemma Em:U ic es 10:=d8 (b4 vX (E (F vC))) (I (b9 (N (G vS)) X6) (I (b9 (O (H wP)) Ek) (I X7 (I El a6)))) (E (E q8))
lemma sI:a7 gx pm ou lv jj 0x228a28e3 10 [] Pb ex=AC:=by decide +kernel
lemma X9:U gx ex 10:=d8 (b4 zX (E (E vC))) (I (b9 (O (H xJ)) R1) (I (b9 (N (H xJ)) Am) (I (a4 (N (E wP)) G7) (I (a4 (O (G wP)) G7) (I (a4 (N (G wP)) C1) a6))))) sI
lemma Wh:U od dt 4:=a4 (O (F xJ)) Hh
lemma Fi:d5 vb 4:=A5 (O (F zC)) a6 (H (H q9))
lemma Fj:d5 wq 4:=d9 (a4 (N (F xJ)) (c8 Fi))
lemma Xg:d5 aa7 3:=d9 (a4 (O (G xJ)) (c8 (d9 (a4 (N (E xJ)) (c8 (d9 (a4 (O (E xJ)) (c8 (A5 (N (F zC)) a6 (F (H q9)))))))))))
lemma Fo:d5 uo 3:=d9 (a4 (N (G xJ)) (c8 Xg))
lemma Fp:U sv ec 6:=d8 (O (E zC)) (I (c6 4094 Fj) (I (c6 4094 Fo) a6)) (E (H q9))
lemma Fq:U wf ds 6:=a4 (O (H wQ)) Fp
lemma L2:U se dw 6:=a4 (N (H wQ)) Fq
lemma W8:U mu eb 6:=a4 (O (F wQ)) L2
lemma Nz:U pu eb 6:=a4 (N (F wQ)) L2
lemma P4:U ie dt 8:=i7 (c5 4032 (N (E wQ)) (b8 (b4 qq (H (G vC))) (I (b9 (O (E wQ)) W8) (I (b9 (O (E wQ)) Nz) a6)) (G (H q9))) (c4 (N zS) (b8 (b4 qq (F (G vC))) (I Hh (I Wh a6)) (H (F q9)))))
lemma Y0:U ln dw 8:=a4 (O (G wQ)) P4
lemma sJ:a7 gx pm ou lv jc 0x249228a4924 9 [63,ga,fq,fr] Pi ds=AC:=by decide +kernel
lemma Wi:U gx ds 9:=i7 (c5 fq qo (b8 (b4 zX (E (G vC))) (I X7 a6) (F (F q9))) (c4 rI (c5 fr yA (b8 (b4 zX (G (G vC))) (I (a4 (O (H yT)) C1) a6) (E (F q9))) (c4 (N (F yT)) (c5 ga xZ (b8 (b4 zX (H (H vE))) (I (d8 (N (E zC)) (I Hf a6) (G (F q9))) a6) (H (E q9))) (c4 (O (F yT)) (c5 63 zT (b8 (b4 zX (F (H vE))) (I aR a6) (F (E q9))) (c4 (N (H yT)) (b8 (b4 zX (E (H vE))) (I Gz (I Hi (I Ar (I L9 (I aX (I E1 (I Hd a6))))))) sJ)))))))))
lemma En:U os dx 9:=a4 (O (G yT)) Wi
lemma Eo:U jb eb 9:=a4 (N (G yT)) M1
lemma Ep:U jb dx 9:=a4 (O (H xK)) Eo
lemma A0:d5 ji 5:=d9 (a4 (O (F xK)) (c8 B8))
lemma G3:d5 mr 5:=d9 (a4 (N (F xK)) (c8 A0))
lemma K4:d5 mf 5:=d9 (a4 (O (E xK)) (c8 G3))
lemma Y1:U so ea 4:=a4 (O (H xL)) K0
lemma Eq:U po dx 6:=a4 (O (F xL)) Ea
lemma Wj:U St el 8:=a4 (O (G xL)) Eb
lemma Er:U tz eu 8:=a4 (N (G xL)) Wj
lemma Y2:U ob ds 6:=a4 (N (H uT)) Eq
lemma P6:U tv ds 4:=a4 (O (F uT)) D9
set_option maxHeartbeats 0 in
lemma sK:a7 ic pl mw gb jc 0x249249238e2 9 [fz,ga,fq,fr] Pp ds=AC:=by decide +kernel
lemma Wk:U ic ds 9:=i7 (c5 fz qr (b8 (b4 vX (G (H vE))) (I (a4 (O (E xL)) y4) a6) (G (E q9))) (c4 wR (c5 fr yA (b8 (b4 vX (H (F vE))) (I (a4 (N (E xL)) (d8 (N (G zC)) (I G7 a6) (H (G q9)))) a6) (F (G q9))) (c4 (N (E uT)) (c5 fq qo (b8 (b4 vX (F (F vE))) (I X7 a6) (E (G q9))) (c4 (O (E uT)) (c5 ga xZ (b8 (b4 vX (E (F vE))) (I (a4 (O (H uT)) Er) a6) (G (G q9))) (c4 (N (F uT)) (b8 (b4 vX (G (F vE))) (I Y2 (I (c6 4031 A0) (I (c6 4031 G3) (I Gz (I K0 (I Ar (I P6 a6))))))) sK)))))))))
lemma Wl:U ul dx 10:=d8 (O (H zD)) (I (a4 (O (H yU)) Wk) a6) (O (H v5))
lemma Ai:U sp eb 6:=a4 (O (F yU)) Fp
lemma Xy:d5 ie 7:=d9 (i7 (c5 4032 uU (b8 (b4 qq (H (E vE))) (I W8 (I Ai a6)) (O (N (H v5)))) (c4 (N zS) (b8 (b4 qq (F (E vE))) a6 (N (N (H v5)))))))
set_option maxHeartbeats 0 in
lemma sL:a7 gm lg la gv yz yy 12 [fw,ft,fx,fu,fv] Pr dx=AC:=by decide +kernel
lemma Y3:U gm dx 12:=i7 (c5 fu (O (E wH)) (b8 (b4 uM (F (F vC))) (I Eh a6) (H (E q8))) (c4 zY (c5 fv (O (F wH)) (b8 (b4 uM (G (F vC))) (I (a4 (O (F wP)) (d8 (N (H zC)) (I (a4 (N (H wP)) Em) a6) (G (E q8)))) a6) (H (G q8))) (c4 (N (F wH)) (c5 fw (O (H wH)) (b8 (b4 uM (H (E vC))) (I (a4 (N (F wP)) Ed) a6) (F (G q8))) (c4 (N (H wH)) (c5 ft (O (G yU)) (b8 (b4 uM (F (E vC))) (I (a4 (O (E wP)) Em) a6) (E (G q8))) (c4 (N (G yU)) (c5 fx (O (E yU)) (b8 (b4 uM (G (E vC))) (I X9 a6) (G (G q8))) (c4 (N (E yU)) (b8 (b4 uM (E (E vE))) (I (a4 (N (G wQ)) Y0) (I En (I Am (I (a4 (N (H xK)) Ep) (I (c6 4087 K4) (I (a4 (N (E xK)) X2) (I E2 (I aS (I Ap (I (a4 (N (H rC)) s1) (I aT (I (a4 (N (G xK)) P5) (I (a4 (N (H xL)) Ea) (I Eq (I (a4 (N (F xL)) En) (I Wl (I (a4 (N (H yU)) Wl) a6))))))))))))))))) sL)))))))))))
lemma Wm:U km ey 7:=a4 (O (H xM)) X8
lemma Wn:U kl dt 6:=a4 (N (H xM)) B7
lemma Wo:U ng dt 6:=a4 (O (F xM)) B7
lemma Wp:U iz dt 6:=a4 (N (F xM)) o9
lemma Es:U ji dt 6:=a4 (O (E xM)) o9
lemma Wq:U ia dt 9:=d8 (b4 zE (G (E vE))) (I Wn (I Wo (I B7 (I Wp (I Es (I o9 a6)))))) (O (F v5))
lemma K5:d5 km 5:=d9 (a4 (N (E xM)) (c8 Et))
lemma Y4:d5 mq 5:=d9 (a4 (O (G xM)) (c8 K5))
lemma P8:d5 mh 5:=d9 (a4 (N (G xM)) (c8 K2))
lemma P9:d5 jd 5:=d9 (a4 (O (H xN)) (c8 P8))
lemma Y5:d5 jx 5:=d9 (a4 (N (H xN)) (c8 Ev))
lemma G4:d5 jv 5:=d9 (a4 (O (F xN)) (c8 A0))
lemma B9:d5 jn 7:=A5 (N (H zD)) (I Y4 (I P9 (I Y5 (I G4 a6)))) (O (N (F v5)))
lemma L1:d5 lp 5:=d9 (a4 (N (F xN)) (c8 v4))
lemma Wr:U kr dt 7:=d8 (O (F zD)) (I J9 (I (c6 2047 L1) a6)) (N (N (F v5)))
lemma Q0:U gr dt 9:=d8 (b4 wS (H (G vE))) (I Hh (I (c6 2047 B9) (I Wr (I B7 (I Wo (I (a4 (O (E xN)) o9) a6)))))) (O (E v5))
lemma K6:U rh dy 4:=a4 (N (E xN)) D7
lemma Ew:U rg dy 4:=a4 (O (G xN)) D7
lemma Ws:U s6 ec 6:=a4 (N (G xN)) Am
lemma Wt:U wc ew 8:=d8 (N (F zD)) (I (b9 qs K6) (I (b9 qs Ew) (I (b9 (N (H vA)) Ws) a6))) (O (N (E v5)))
lemma Q1:U gq ec 11:=a4 (O (G vA)) G8
lemma Wu:U xf dv 4:=a4 (N (H xO)) Al
lemma Y6:U uu dv 6:=a4 (O (F xO)) Ec
lemma Ey:U wd dv 4:=a4 (N (F xO)) Ee
lemma Y7:U sk dy 4:=a4 (O (E xO)) D6
lemma K7:U ko ef 6:=d8 (O (E zD)) (I (b9 uS Ey) (I (b9 uX Y7) a6)) (H (G v5))
lemma Wv:U kn ef 8:=d8 (N (E zD)) (I (b9 uX K6) (I (b9 uS Wu) (I (b9 uS Y6) (I K7 a6)))) (F (G v5))
lemma Ww:U jn fe 8:=a4 (N (E xO)) Wv
lemma Y8:U kl dv 6:=a4 (O (G xO)) Ec
lemma Y9:U km dv 6:=a4 (N (G xO)) Eq
lemma Ez:U ng dv 6:=a4 (O (H uR)) Y9
lemma Fa:U ua du 5:=a4 (N (H uR)) D8
lemma Q2:U kx du 7:=d8 (O (G zD)) (I Fa a6) (G (G v5))
lemma Z0:U jv ec 6:=a4 (O (E uR)) An
lemma Fb:U ig ec 6:=a4 (N (E uR)) o9
lemma Wx:U jx dz 6:=a4 (O (H wI)) Y2
lemma Wy:U mq dv 6:=a4 (N (H wI)) Y9
lemma Wz:U xx dz 4:=a4 (O (F wI)) R5
set_option maxHeartbeats 0 in
lemma sM:a7 ip pn ov gb jt 0x22922 9 [63,fz,fq,fr] Ql dz=AC:=by decide +kernel
lemma Fc:U ip dz 9:=i7 (c5 63 (N (H rD)) (b8 (b4 vY (F (H vF))) (I (b9 yC Z0) (I (c6 3838 Y4) (I (b9 (N (G uR)) (d8 (N (G zD)) (I R1 a6) (E (H r3)))) (I (b9 yC Fb) a6)))) (G (H r3))) (c4 yH (c5 fr (N (G wI)) (b8 (b4 vY (E (H vF))) (I Hg a6) (H (F r3))) (c4 (O (H rD)) (c5 fz (N (E wI)) (b8 (b4 vY (G (H vF))) (I (c6 3835 G4) (I (b9 qp Wx) (I (b9 zW Wy) (I (c6 3835 B8) a6)))) (F (F r3))) (c4 (O (G wI)) (c5 fq (N (F wI)) (b8 (b4 vY (H (F vF))) (I (d8 (O (H zF)) (I X8 a6) (E (F r3))) a6) (G (F r3))) (c4 qt (b8 (b4 vY (F (F vF))) (I Wx (I Wz (I R1 a6))) sM)))))))))
lemma Q3:d5 oj 6:=A5 (N (H zF)) (I Y5 a6) (G (E r3))
lemma sN:a7 gc jh jf gf jj 0x238e4923 10 [fw,ft,fx,fu,fv] Qq dv=AC:=by decide +kernel
lemma Fd:d5 me 5:=d9 (a4 (N (E uY)) (c8 B8))
lemma Xa:U kn ew 8:=d8 (O (F zF)) (I (c6 3070 Fd) (I (b9 qs K6) a6)) (H (G r3))
set_option maxHeartbeats 0 in
lemma sO:a7 s3 809848864 93454357 gj jt 0x228a2 9 [] Qy fc=AC:=by decide +kernel
lemma Xb:U iz ec 6:=a4 (N (F xP)) o9
set_option maxHeartbeats 0 in
lemma sP:a7 gc jh jf gf jt 0x238e3 10 [fz,fw,ft,fx,fu,fv] Rd ec=AC:=by decide +kernel
lemma Q4:d5 s4 6:=d9 (a4 (O (G xQ)) (c8 Z1))
lemma K8:d5 mi 6:=d9 (a4 (N (G xQ)) (c8 Q4))
lemma Ff:d5 ip 8:=d9 (i7 (c5 63 xI (b8 (b4 vY (E (H vG))) (I (c6 4094 B9) (I Fb a6)) (F (F r4))) (c4 yH (b8 (b4 vY (G (H vG))) (I (c8 A0) (I (c8 B8) (I (c8 B9) (I (c8 K5) (I (c8 K8) a6))))) (E (F r4))))))
lemma Fg:U ll dt 7:=d8 (N (E zF)) (I B7 a6) (G (F r4))
lemma Fh:U jy dw 7:=a4 (N (H rJ)) Fg
set_option maxHeartbeats 0 in
lemma sQ:a7 gr lu lq gb gz 0x8a48a3 9 [ft,fx,fu,fv] Ri dw=AC:=by decide +kernel
lemma Z5:U rx ds 6:=a4 (N (E vH)) (a4 (O (E vH)) (a4 (N (F vH)) Fq))
lemma Z4:d5 sq 4:=d9 (a4 (O (G vH)) (c8 Fj))
lemma G5:d5 nn 4:=d9 (a4 (N (G vH)) (c8 Z4))
lemma Z6:d5 rz 4:=d9 (a4 (O (H vB)) (c8 G5))
lemma Xh:d5 aa3 4:=d9 (a4 (N (H vB)) (c8 Z6))
lemma Fr:d5 wl 4:=d9 (a4 (O (F vB)) (c8 Xh))
lemma Fs:U uw ds 8:=d8 (O (G zF)) (I (c6 4031 K5) (I (c6 4031 K2) (I (c6 4031 Fr) (I Fq a6)))) (G (E r4))
lemma Ft:U ju ds 8:=a4 (N (F vB)) Fs
lemma Z7:U jl ds 8:=a4 (O (E vB)) Ft
set_option maxHeartbeats 0 in
lemma jZ:a7 gc jh jf gf jc 0x218e2924863 10 [] Mg ek=AC:=by decide +kernel
lemma Z2:U lh ea 4:=a4 (N (H rK)) X2
lemma Z3:U ta dv 5:=a4 (N (F rK)) Ef
lemma Xc:U mu du 6:=a4 (O (E rK)) (d8 (N (G zF)) (I Z3 (I (c6 4091 G5) a6)) (F (G r4)))
lemma Fk:U kr ea 7:=a4 (N (E rK)) Q2
lemma Xd:U iv ei 6:=a4 (O (H wJ)) K7
lemma Xe:U zf ed 4:=a4 (N (H wJ)) X1
set_option maxHeartbeats 0 in
lemma sR:a7 gr lu lq gb ii 0x8e48638e3 9 [ft,fx,fu,fv] Rp ea=AC:=by decide +kernel
lemma Fl:U gr ea 9:=i7 (c5 ft (N (G wJ)) (b8 (b4 wS (E (E vG))) (I (a4 (O (G rK)) Wv) a6) (G (G r4))) (c4 yI (c5 fu (O (G wJ)) (b8 (b4 wS (G (E vG))) (I (a4 (N (G rK)) K7) (I Xd (I (b9 zZ Fk) (I (c6 3567 Q3) a6)))) (H (H r5))) (c4 qS (c5 fv (N (E wJ)) (m2 [ft,fu] (b9 (N (F xD)) Q0)) (c4 (O (H vH)) (c5 fx (O (E wJ)) (b8 (b4 wS (H (G vG))) (I X8 a6) (F (H r5))) (c4 (O (G rJ)) (b8 (b4 wS (F (G vG))) (I (c6 4079 P9) (I (c6 4079 Y4) (I (c6 4079 P7) (I Fk (I Y1 (I (c6 4079 Y5) a6)))))) sR)))))))))
set_option maxHeartbeats 0 in
lemma sS:a7 gc jh jf gf ii 0x8218e3963 10 [] Rq ea=AC:=by decide +kernel
lemma Fm:d5 174762 5:=d9 (a4 (O (H vU)) (c8 K1))
lemma Xl:U aa0 et 6:=a4 (N (H vU)) (d8 (N (H zG)) a6 (G (H r5)))
lemma Xf:U ju du 8:=i7 (c5 fz (O (E vU)) (b8 (b4 qn (G (G vG))) (I (b9 yJ Y8) a6) (E (H r5))) (c4 wR (c5 4032 q16 (b8 (b4 qn (H (H vI))) (I (c6 3581 Q4) (I (c6 3581 Fm) (I Xl a6))) (H (F r5))) (c4 (N (F vU)) (b8 (b4 qn (F (H vI))) (I (c6 3583 Q4) (I (c6 3583 Fm) a6)) (F (F r5)))))))
set_option maxHeartbeats 0 in
lemma sT:a7 gc jh jf gf ii 0x865924922 10 [63,fz,fq,fr] Rr ed=AC:=by decide +kernel
lemma K9:d5 kl 5:=d9 (a4 (O (G vU)) (c8 K5))
lemma Fu:d5 kx 6:=d9 (a4 (N (G vU)) (c8 (A5 (O (F zG)) (I G3 a6) (H (G r5)))))
lemma Fn:d5 ia 8:=d9 (i7 (c5 fz rP (b8 (b4 zE (F (F vI))) (I Ez (I Y8 a6)) (H (E r5))) (c4 wR (c5 fr ql (b8 (b4 zE (E (F vI))) (I Fh a6) (F (E r5))) (c4 (N (E uT)) (c5 fq wL (b8 (b4 zE (G (F vI))) (I Ek (I Z2 a6)) (E (E r5))) (c4 (O (E uT)) (c5 63 xI (b8 (b4 zE (H (E vI))) (I Fb (I Xb a6)) (G (E r5))) (c4 (O (H q5s)) (b8 (b4 zE (F (E vI))) (I (c8 A0) (I (c8 K9) (I (c8 P7) (I (c8 v4) (I (c8 C0) (I (c8 Fu) a6)))))) (F (G r5))))))))))))
set_option maxHeartbeats 0 in
lemma sU:a7 gc jh jf gf jp 0x8638e6924961921 10 [63,fz,fq,fr,ft,fx,fv] Ry ds=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sV:a7 ky 9294622720 37597872128 ij 32 33 7 [] Rz du=AC:=by decide +kernel
lemma A3:U ky du 7:=d8 (N (F zG)) (I Fa a6) sV
lemma Q5:U kc du 4:=a4 (O (E q5s)) J9
lemma Xi:d5 kr 6:=d9 (a4 (N (E q5s)) (c8 Fu))
set_option maxHeartbeats 0 in
lemma sW:a7 gc jh jf gf jc 0x218e59248a2 10 [63,fz,fq,fr,fw,ft,fx,fv] Sc du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sX:a7 gc jh jf gf pd 0x964924921922 10 [63,fz,fq,fr,fw,ft,fx,fu,fv] Sd a5=AC:=by decide +kernel
lemma q11:V gc a5 10 []:=c5 fz rP (c5 ft (N (F uY)) (b8 (b4 uK (E (G vE))) (I Ww a6) (E (G v5))) (c4 yI (c5 fu (N (H uY)) (b8 (b4 uK (H (H vF))) (I (d8 (b4 zE (G (G vE))) (I (c6 3579 v4) (I (b9 yJ Y8) (I (b9 yJ Ez) (I (b9 qu Q2) a6)))) (H (H r3))) a6) (F (H r3))) (c4 qS (c5 fx (N (G rD)) (b8 (b4 uK (E (F vF))) (I (b9 qp Fc) a6) (H (E r3))) (c4 (O (H uY)) (c5 fv (N (E rD)) (b8 (b4 uK (G (F vF))) (I Wm a6) (F (E r3))) (c4 (O (G rD)) (c5 fw (N (F rD)) (b8 (b4 uK (H (E vF))) (I Er a6) (E (E r3))) (c4 (O (E rD)) (b8 (b4 uK (F (E vF))) (I (c6 4091 Q3) (I (c6 4091 G4) (I (c6 4091 v4) (I Y9 (I Ez a6))))) sN))))))))))) (c4 wR (c5 63 xI (c5 ft (O (E xQ)) (b8 (b4 uK (G (E vF))) (I (d8 (b4 wS (E (E vF))) (I (a4 (O (G uY)) Xa) a6) (F (G r3))) a6) (E (G r3))) (c4 (N (E xQ)) (c5 fu (O (F xQ)) (b8 (b4 uK (F (G vF))) (I (d8 (b4 zE (H (G vF))) (I (a4 (N (G uY)) Wt) a6) (G (G r3))) a6) (H (H r4))) (c4 (N (F xQ)) (c5 fw (O (H xQ)) (b8 (b4 uK (E (G vF))) (I (a4 (N (H xP)) (d8 (N (F zF)) (I (b9 yC Ws) (I (c6 3838 Fe) (I (b9 yC (a4 (O (H xP)) M0)) a6))) sO)) a6) (F (H r4))) (c4 (N (H xQ)) (c5 fv (O (G xP)) (b8 (b4 uK (G (G vF))) (I (a4 (O (F xP)) (d8 (O (E zF)) a6 (E (H r4)))) a6) (G (H r4))) (c4 (N (G xP)) (c5 fx (O (E xP)) (b8 (b4 uK (H (H vG))) (I (b9 (N (G uR)) Fc) a6) (H (F r4))) (c4 (N (E xP)) (b8 (b4 uK (F (H vG))) (I (c6 4094 C0) (I Z0 (I Xb a6))) sP))))))))))) (c4 (O (F wT)) (c5 fr ql (m2 [63,fz] (i7 (c5 fw (N (G vB)) (b8 (b4 uK (H (E vG))) (I (b9 rQ Gx) (I (c6 3999 Ff) (I (c6 3999 v4) (I (c6 3999 A0) (I (b9 rQ Fh) (I (b9 qT Z5) (I (b9 qT Z7) a6))))))) jZ) (c4 qv (b8 (b4 uK (F (E vG))) (I (i7 (c5 ft (O (F vH)) (b8 (b4 wS (H (F vG))) (I (a4 (O (F rJ)) Xa) a6) (H (E r4))) (c4 yI (c5 fu qU (b8 (b4 wS (F (F vG))) (I (a4 (N (F rJ)) We) a6) (F (E r4))) (c4 qS (c5 fv (N (G rJ)) (m2 [ft,fu] (b9 (O (E rJ)) Q0)) (c4 (O (H vH)) (c5 fx (N (E rJ)) (b8 (b4 wS (E (F vG))) (I Hg a6) (E (E r4))) (c4 (O (G rJ)) (b8 (b4 wS (G (F vG))) (I (c6 4063 G4) (I Gx (I Ha (I Ec a6)))) sQ)))))))))) a6) (H (G r4))))))) (c4 (N (H wT)) (c5 fq wL (m2 [63,fz,fr] (d8 (b4 uK (E (G vG))) (I (c6 4079 C0) (I Z2 (I Ek (I (a4 (O (F rK)) (a4 (O (G xK)) (d8 (O (G zC)) (I X1 a6) (E (E q9))))) (I (d8 (O (H zG)) (I Z2 (I Fk a6)) (E (G r4))) (I Fl a6)))))) sS)) (c4 qt (c5 ft yK (b8 (b4 uK (E (H vI))) (I (c6 3967 B9) (I (c6 3967 G4) (I (c6 3967 P9) (I (c6 3967 Y4) (I Xe (I (a4 (N (E vU)) Xf) a6)))))) sT) (c4 (O (H wT)) (c5 fx wU (m2 [63,fz,fq,fr,ft] (d8 (b4 uK (G (H vI))) (I Fc a6) (E (F r5)))) (c4 (O (G uE)) (c5 fv wV (m2 [63,fz,fq,fr,ft,fx] (d8 (b4 uK (H (F vI))) (I Q0 a6) (G (F r5)))) (c4 (O (E uE)) (c5 fw wW (b8 (b4 uK (E (E vI))) (I (c6 4031 Fn) (I (c6 4031 A0) (I (c6 4031 Ff) (I P3 (I (c6 4031 v4) (I (c6 4031 K9) (I (c6 4031 Fo) (I Z5 (I (c6 4031 C0) (I Z7 a6)))))))))) sU) (c4 (O (F uE)) (c5 fu wM (b8 (b4 uK (H (G vI))) (I Q2 (I A3 (I (c6 3583 K9) (I (c6 3583 v4) (I Q5 (I (c6 3583 Q3) (I (c6 3583 (A5 (b4 wS (G (E vI))) (I B9 (I L1 (I P7 (I Xi (I Q3 a6))))) (E (G r5)))) a6))))))) sW) (c4 (O (H uE)) (b8 (b4 uK (F (G vI))) (I (c8 B9) (I (c8 A0) (I (c8 Fn) (I (c8 Y5) (I (c8 L1) (I (c8 P7) (I (c8 K9) (I (c8 (d9 (a4 (O (G q5s)) (c8 Fi)))) a6)))))))) sX))))))))))))))))))
lemma Fv:d5 gc 10:=d9 (i7 q11)
lemma Z8:d5 rq 10:=d9 (a4 (N (F wT)) (c8 Fv))
lemma Xj:U md dt 8:=d8 (O (E zG)) (I (c6 2047 P9) (I (a4 (O (E wT)) J9) a6)) (G (G r5))
lemma Z9:U pb ds 8:=a4 (N (E wT)) Xj
lemma E0:U ki du 4:=a4 (N (G wT)) Y1
lemma Xk:U xm ea 7:=a4 (O (H wX)) A3
set_option maxHeartbeats 0 in
lemma sY:a7 gh lw lc gj gz 0x864921 9 [] Sf ei=AC:=by decide +kernel
lemma Aa:U sy du 4:=a4 (O (F wX)) P6
lemma Ab:U sx dv 7:=a4 (N (F wX)) Xk
set_option maxHeartbeats 0 in
lemma sZ:a7 gh lw lc gj gz 0x921921 9 [fq] Sg ev=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tA:a7 gh lw lc gj gz 0x862924 9 [fz,fq] Sj et=AC:=by decide +kernel
lemma Fw:U tx eg 7:=a4 (O (H uO)) P2
set_option maxHeartbeats 0 in
lemma tB:a7 gh lw lc gj gz 0x9218e4 9 [4032,fz,fq,fr] Sl du=AC:=by decide +kernel
lemma Q6:U gh du 9:=i7 (c5 fq qa (b8 (b4 wO (E (G vI))) (I (b9 uL A3) (I (b9 uL E0) (I (b9 zZ Z2) (I (b9 zZ Xk) a6)))) sY) (c4 rI (c5 fz (O (E vU)) (b8 (b4 wO (G (G vI))) (I (b9 qu A3) (I (b9 qu Aa) (I (b9 yJ Ab) (I (b9 yJ (a4 (O (E wX)) Y1)) a6)))) sZ) (c4 (N (E uO)) (c5 4032 q16 (b8 (b4 wO (H (H vJ))) (I (b9 qw E0) (I (b9 qw Aa) (I Xl (I (a4 (N (E wX)) (d8 (N (E zG)) a6 (H (H r6)))) a6)))) tA) (c4 (O (E uO)) (c5 fr qb (b8 (b4 wO (F (H vJ))) (I (b9 qc A3) (I (b9 qc E0) (I (b9 qc Aa) (I (a4 (N (G wX)) P2) (I Fw a6))))) (F (H r6))) (c4 (N (F uO)) (b8 (b4 wO (E (H vJ))) (I E0 (I Fa (I A3 (I Aa a6)))) tB)))))))))
lemma Za:U xp ep 7:=a4 (N (G uO)) G7
lemma Xm:V gg du 10 []:=c5 63 qd (b8 (b4 wB (G (H vJ))) (I Za a6) (E (H r6))) (c4 yH (b8 (b4 wB (H (F vJ))) (I Q6 a6) (G (H r6))))
lemma Xn:U gg du 10:=i7 Xm
lemma Fx:U gg ed 10:=a4 (N (H yF)) Xn
lemma Xo:U gh dv 9:=a4 (O (F yF)) Q6
lemma Fy:U gh ea 9:=a4 (N (F yF)) Xo
lemma Xp:U pw ec 9:=a4 (O (E yF)) He
lemma Xq:U px eb 6:=a4 (O (G yF)) L2
lemma Fz:U ty du 4:=a4 (N (G yF)) Hc
lemma Xr:U gh du 8:=d8 (b4 wO (H (E vJ))) (I Fz (I A3 a6)) (G (F r6))
set_option maxHeartbeats 0 in
lemma kA:a7 gh lw lc gj 2080 2147 8 [fu] Mj dw=AC:=by decide +kernel
lemma Xs:U gh dw 8:=i7 (c5 fu qU (b8 (b4 wO (F (E vJ))) (I Fw a6) (H (E r6))) (c4 zY (b8 (b4 wO (E (E vJ))) (I P5 (I L2 a6)) kA)))
lemma Xt:U gh ds 8:=a4 (O (F xR)) Xs
set_option maxHeartbeats 0 in
lemma kB:a7 gh lw lc gj 2080 2147 8 [4032,fz,fq,fu] Ml dw=AC:=by decide +kernel
lemma Ga:d5 um 4:=d9 (a4 (N (E xR)) (c8 Z6))
lemma Xu:d5 xo 4:=d9 (a4 (O (G xR)) (c8 G5))
set_option maxHeartbeats 0 in
lemma kC:a7 gh lw lc gj 2080 2275 8 [4032,fz,fq,fr,fu] Mn a5=AC:=by decide +kernel
lemma L3:d5 gh 8:=d9 (i7 (c5 fq wL (m2 [] (a4 (O (H xR)) Xr)) (c4 rI (c5 fz rP (m2 [fq] (a4 (N (H xR)) Xr)) (c4 (N (E uO)) (c5 4032 uU (m2 [fz,fq] (a4 (N (F xR)) Xt)) (c4 (O (E uO)) (c5 fr ql (c5 fu qU (b8 (b4 wO (G (E vJ))) (I Fw a6) (F (E r6))) (c4 (O (E xR)) (b8 (b4 wO (H (G vJ))) (I P5 (I L2 a6)) kB))) (c4 (N (F uO)) (c5 fu wM (b8 (b4 wO (F (G vJ))) (I A3 a6) (E (E r6))) (c4 (N (G xR)) (b8 (b4 wO (E (G vJ))) (I (c8 Ga) (I (c8 Xu) a6)) kC))))))))))))
set_option maxHeartbeats 0 in
lemma tC:a7 gg kt kh fy jj 0x21864863 10 [63,fz,fq] Sq en=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tD:a7 gg kt kh fy jj 0x218e4861 10 [63,4032,fz,fq] Sr ek=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tE:a7 gg kt kh fy kk 0x269a3965861865 10 [63,4032,fz,fq,fr] Ss ds=AC:=by decide +kernel
lemma Gb:U gg ds 10:=i7 (c5 fq qo (m2 [] (b9 (O (H wP)) (d8 (b4 wB (F (F vJ))) (I Fy a6) (H (F r6))))) (c4 rI (c5 63 zT (b8 (b4 wB (E (F vJ))) (I (b9 yL Xp) a6) (F (F r6))) (c4 yM (c5 fz qr (b8 (b4 wB (G (F vJ))) (I Er a6) (E (F r6))) (c4 (N (E uZ)) (c5 4032 (O zS) (b8 (b4 wB (G (G vJ))) (I (b9 (N (H uZ)) Xq) (I (c6 4029 L3) (I (c6 4029 K2) (I (b9 (N (H uZ)) (a4 (O (H uZ)) Y0)) (I (b9 (O (F uZ)) Ft) a6))))) tC) (c4 (O (E uZ)) (c5 fr yA (b8 (b4 wB (H (H vK))) (I (b9 qT Z7) (I (b9 rQ Xs) (I (c6 3999 v4) (I (c6 3999 K8) (I (b9 rQ Y0) a6))))) tD) (c4 (N (F uZ)) (b8 (b4 wB (F (H vK))) (I (c6 4031 Ga) (I Xt (I Ft (I Z7 (I P3 (I X6 (I Z5 (I (c6 4031 Fo) (I (c6 4031 Xg) a6))))))))) tE)))))))))))
lemma Xx:d5 xq 4:=d9 (a4 (N (H wN)) (c8 Fi))
lemma Q7:U jl dt 9:=d8 (O (G zG)) (I Wr (I Wn (I Wp (I (a4 (O (H wN)) (a4 (N (G uZ)) Fg)) a6)))) (G (E r6))
lemma Xv:U gg dt 10:=d8 (b4 wB (E (H vK))) (I Q7 (I (a4 (O (F wN)) Q7) a6)) (H (G r6))
set_option maxHeartbeats 0 in
lemma tF:a7 gg kt kh fy ii 0x924865863 10 [fw,ft,fu,fv] Sw dw=AC:=by decide +kernel
lemma Xw:U gg dw 10:=i7 (c5 ft (O (F vH)) (m2 [] (b9 (N (F wN)) Fx)) (c4 yI (c5 fu qU (m2 [ft] (b9 qc Xn)) (c4 qS (c5 fw (N (G vB)) (m2 [ft,fu] (b9 qT Gb)) (c4 (N (E wN)) (c5 fv (N (G rJ)) (m2 [fw,ft,fu] (b9 (O (E rJ)) Xv)) (c4 (O (E wN)) (b8 (b4 wB (G (H vK))) (I (c6 4063 K8) (I Y0 (I P5 (I (c6 4063 L3) (I (c6 4063 L1) (I (c6 4063 v4) a6)))))) tF)))))))))
lemma Xz:d5 py 7:=d9 (a4 (N (G wN)) (c8 Xy))
lemma Ya:d5 zr 7:=d9 (a4 (O (H xS)) (c8 Xz))
set_option maxHeartbeats 0 in
lemma tG:a7 gg kt kh fy ix 0x8a39659658649248e3 10 [63,4032,fz,fq,fr,fw,ft,fu,fv] Ta a5=AC:=by decide +kernel
lemma Gc:d5 gg 10:=d9 (i7 (c5 fu wM Xm (c4 zY (c5 ft yK (m2 [fu] Fx) (c4 (N (G xS)) (c5 fw wW (m2 [ft,fu] Gb) (c4 (N (E wN)) (c5 fv wV (m2 [fw,ft,fu] Xv) (c4 (O (E wN)) (c5 4032 uU (m2 [fw,ft,fu,fv] (a4 (O (G wN)) Xw)) (c4 (O (G xS)) (c5 fr ql (m2 [4032,fw,ft,fu,fv] Xw) (c4 (N (E xS)) (c5 63 xI (m2 [4032,fr,fw,ft,fu,fv] (d8 (b4 wB (H (F vK))) (I Xp a6) (F (G r6)))) (c4 (O (E xS)) (c5 fq wL (b8 (b4 wB (F (F vK))) (I Fy a6) (E (G r6))) (c4 (N (F xS)) (c5 fz rP (b8 (b4 wB (E (F vK))) (I Xo a6) (G (G r6))) (c4 (O (F xS)) (b8 (b4 wB (G (F vK))) (I (c8 Xi) (I (c8 K8) (I (c8 K2) (I (c8 Fm) (I (c8 v4) (I (c8 L3) (I (c8 Xu) (I (c8 Ga) (I (c8 Xx) (I (c8 Fr) (I (c8 Q4) (I (c8 (d9 (a4 (N (H xS)) (c8 Ya)))) a6)))))))))))) tG))))))))))))))))))))
lemma G6:d5 pk 10:=d9 (a4 (O (H xE)) (c8 Gc))
lemma L4:d5 jq 10:=d9 (a4 (N (H xE)) (c8 G6))
lemma Yb:U iq dt 9:=a4 (O (F xE)) R2
abbrev Oe:=l5 c7 ja Tb dt
abbrev sA:=y3 c7 ja jr fs pd
abbrev tZ:List g6:=[⟨0,CC 0x9259249238e3 (g1 Oe),Oe⟩]
lemma tH:tZ.all (sA 14)=AC:=by decide +kernel
lemma Yc:U yp dv 7:=a4 (O (G xE)) Q2
lemma Ac:U sj dv 7:=a4 (N (G xE)) Yc
lemma Yd:U aa6 dv 7:=a4 (O (H qm)) Ab
lemma Ad:U ut dy 7:=a4 (N (H qm)) A3
lemma Gd:U uk dv 7:=a4 (O (F qm)) Ac
set_option maxHeartbeats 0 in
lemma tI:a7 ps 5133918336 53754334464 gj ii 0x9258e48a1 9 [] Td ef=AC:=by decide +kernel
lemma Gf:U vy dy 9:=a4 (O (E qm)) Q6
set_option maxHeartbeats 0 in
lemma tJ:a7 jq 5138112640 53764295936 fy jp 0x8618639a48e29a6 11 [] Te ef=AC:=by decide +kernel
lemma Ae:U jq ef 11:=d8 (N (H qI)) (I (b9 uX D6) (I (b9 uX D9) (I y4 (I (b9 uS Ac) (I K7 (I (b9 uX Y7) (I (b9 uS Yd) (I (d8 (N (G zG)) (I (b9 uS Ac) (I K7 (I (b9 uX D6) (I (b9 uX Ad) a6)))) (H (H r7))) (I (d8 (O (H qI)) (I (b9 uS Gd) (I K7 (I (b9 uX Y7) (I (b9 uS Wg) (I (a4 (N (F qm)) (d8 (O (F yY)) a6 (H (G q7)))) (I (b9 uS Ey) a6)))))) tI) (I (b9 uX Gf) a6)))))))))) tJ
lemma Ye:U ma fl 11:=a4 (N (E qm)) Ae
lemma Ge:U tr dy 6:=a4 (O (H yN)) (a4 (N (G qm)) aY)
lemma Yf:U ww eb 6:=a4 (N (H yN)) Ge
set_option maxHeartbeats 0 in
lemma tK:a7 og 4299251872 53697187094 gi jc 0x248a59239a3 11 [] Th ee=AC:=by decide +kernel
lemma Q8:U og ee 11:=d8 (N (F qI)) (I G7 (I (b9 zR D9) (I C1 (I (b9 zR Ge) (I (c6 3069 K1) (I (d8 (O (F qI)) (I (b9 zR Ge) a6) (E (H r7))) (I (b9 (O (F yN)) Yf) a6))))))) tK
lemma Yg:U iy ew 11:=a4 (N (F yN)) Q8
lemma Yh:U zy dy 5:=a4 (O (G yN)) K3
set_option maxHeartbeats 0 in
lemma tL:a7 mb zg xb gj jj 0x238e1921 9 [] Tl ej=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tM:a7 ib nf mt gu jp 0x9e79a29e78a19e7 12 [63,4032,fz,fq] Tm ej=AC:=by decide +kernel
lemma Yi:d5 kn 7:=d9 (a4 (O (H qJ)) (c8 B9))
lemma Yj:d5 rc 6:=d9 (a4 (O (F qJ)) (c8 K8))
lemma Gg:d5 mj 5:=d9 (a4 (N (F qJ)) (c8 P8))
lemma Yk:U kg ds 8:=a4 (O (E qJ)) Z9
lemma Yl:d5 aa4 7:=d9 (a4 (O (G qJ)) (c8 B9))
lemma Ym:U wy dy 8:=a4 (N (G qJ)) (d8 (N (E qI)) (I (c6 3967 K8) (I (c6 3967 Yj) (I (c6 3967 Yl) a6))) (G (F r7)))
lemma Yn:U ir dw 10:=d8 (b4 (H q5n) (G (G vK))) (I He a6) (H (E r7))
lemma Gh:U je dv 7:=a4 (N (H xT)) X4
lemma Af:U kg dv 8:=d8 (O (G qI)) (I (c6 4091 G4) (I Z3 (I Gh a6))) (F (E r7))
lemma Yo:U mv dv 8:=a4 (O (F xT)) Af
lemma Gi:U ub dv 7:=a4 (N (E xT)) X4
set_option maxHeartbeats 0 in
lemma tN:a7 jm vj ug pp jt 0x22864 9 [ft,fx,fv] Tu dv=AC:=by decide +kernel
lemma Ag:U jm dv 9:=i7 (c5 fx (N (G rD)) (b8 (b4 (O xU) (H (H vL))) (I Wf a6) (E (E r7))) (c4 (O (H wY)) (c5 fv (N (E rD)) (b8 (b4 (O xU) (F (H vL))) (I (a4 (O (E xT)) El) a6) (G (E r7))) (c4 (N (G xT)) (c5 ft (N (F uY)) (b8 (b4 (O xU) (E (H vL))) (I Ww a6) (H (G r7))) (c4 (O (G xT)) (b8 (b4 (O xU) (G (H vL))) (I (c6 4091 Z6) (I Gi (I Wy a6))) tN)))))))
lemma Yp:U ir dv 10:=d8 (b4 (H q5n) (H (F vL))) (I (c6 4091 K1) (I Wu (I Gd (I Y6 (I (a4 (N (F xT)) Yo) (I Ag a6)))))) (F (G r7))
lemma Yq:U ir ea 10:=a4 (N (H wY)) Yp
lemma Yr:U ni ee 7:=d8 (N (G qI)) a6 (E (G r7))
set_option maxHeartbeats 0 in
lemma tO:a7 ir vi tu fy jj 0x238a4922 10 [63,fz,fq,fr] Tx ee=AC:=by decide +kernel
lemma Ys:U zv dy 8:=a4 (O (E wY)) Xf
set_option maxHeartbeats 0 in
lemma tP:a7 ir vi tu fy jc 0x21865962921 10 [63,4032,fz,fq,fr] Ty dy=AC:=by decide +kernel
abbrev rZ:=l5 ib nf Tz dy
abbrev sB:=y3 ib nf mt gu ix
abbrev Dx:=u8 gu ix 0x8638e28e79279e49e2 12 [63,4032,fz,ga,fq,fr] ib rZ
abbrev P1:=Dx.flatMap (fun s=>p6 ib gu ix 11 (AC,s))
abbrev O7:=J3 ib nf mt gu ix 11
set_option maxHeartbeats 0 in
lemma iU:(P1.take 6).all (O7)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iV:((P1.drop 6).take 11).all (O7)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iW:((P1.drop 17).take 11).all (O7)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iX:(P1.drop 28).all (O7)=AC:=by decide +kernel
lemma kF:P1.all (O7)=AC:=G9 iU (n0 iV (n0 iW iX))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tQ:Dx.all (sB 12)=AC:=M2 ib nf mt gu ix 9 Dx (by decide +kernel) kF
lemma q31:V ib dy 12 [63,fq]:=c5 fz (N (H vV)) (b8 (b4 qe (G (E vK))) (I Ae a6) (H (F r7))) (c4 (N (E uZ)) (c5 4032 (O (G wY)) (b8 (b4 qe (H (G vK))) (I Q8 a6) (F (F r7))) (c4 (O (E uZ)) (c5 ga (N (G vV)) (b8 (b4 qe (F (G vK))) (I (b9 q5h D9) (I (b9 q5h D6) (I (c6 3063 L4) (I (b9 wA Ep) (I (b9 wA (a4 (O (E yN)) Al)) (I (b9 wA (a4 (N (E yN)) E2)) (I (a4 (N (G yN)) (d8 (O (E qI)) (I P2 (I (b9 q5h D6) (I (b9 q5h Ad) (I (c6 3063 Eg) (I (b9 q5h Yh) a6))))) tL)) (I (b9 q5h Yh) (I (b9 q5h Ew) (I (b9 q5h D7) a6)))))))))) tM) (c4 (O (H xV)) (c5 fr (O (E vV)) (b8 (b4 qe (E (G vK))) (I (b9 qx G8) a6) (E (F r7))) (c4 (O (G vV)) (b8 (b4 qe (G (F vL))) (I Gf (I D6 (I Ad (I Ew (I D7 (I (c6 3071 Yi) (I D9 (I (a4 (N (H qJ)) Xj) (I M1 (I (a4 (N (E qJ)) Yk) (I Ym (I (i7 (c5 fr (O (E vV)) (m2 [] (b9 qx Yn)) (c4 (N (E vV)) (c5 63 (O (F vV)) (m2 [fr] (b9 (N (H vA)) (a4 (O (H xT)) Yn))) (c4 (N (F vV)) (c5 fz (N (H vV)) (m2 [63,fr] (b9 uS Yp)) (c4 (O (G wI)) (c5 fq (O (H vV)) (m2 [63,fz,fr] (b9 (O (F wY)) Yq)) (c4 qt (c5 4032 (O (G wY)) (b8 (b4 (H q5n) (F (F vL))) (I (a4 (N (F wY)) Yr) (I (c6 3069 Gg) (I (c6 3069 K1) (I Yr (I (b9 (O (F yN)) Yf) a6))))) tO) (c4 (N (G wY)) (b8 (b4 (H q5n) (E (F vL))) (I Ym (I (c6 3071 Fd) (I (c6 3071 Yi) (I K6 (I Y7 (I Ys (I (a4 (N (E wY)) Ys) a6))))))) tP)))))))))))) a6)))))))))))) tQ))))))))
lemma Yt:U ib dy 12:=i7 (c5 fq (O (H vV)) (b8 (b4 qe (F (E vK))) (I Ye a6) (F (H r7))) (c4 rI (c5 63 (O (F vV)) (b8 (b4 qe (E (E vK))) (I Yg a6) (G (H r7))) (c4 yM q31))))
lemma Yu:U rs eg 11:=a4 (O (G xV)) X5
lemma Gj:U wj du 4:=a4 (O (H xW)) J9
lemma Yv:U xn ei 8:=a4 (N (H xW)) y4
lemma Yw:U kv ei 8:=a4 (O (F xW)) y4
lemma Ah:U sw du 5:=a4 (N (E xW)) D8
set_option maxHeartbeats 0 in
lemma tR:a7 gm lg la gv ix 0x9a38e38e79e79e69a5 12 [] Ua ei=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma tS:a7 gx pm ou lv ii 0x8e28a5965 10 [] Ub eo=AC:=by decide +kernel
lemma Gk:U gx eo 10:=d8 (b4 zX (F (E vL))) (I (b9 yB aM) (I (b9 (O (H xX)) Dz) (I (b9 yB Wz) (I (a4 (O (G xW)) Aq) (I (a4 (N (G xW)) Aq) (I (b9 yB R1) a6)))))) tS
lemma Yx:U ok ep 10:=a4 (N (H xX)) Gk
lemma Yy:U ok et 10:=a4 (O (F xX)) Gk
lemma Gl:U kv du 7:=d8 (H (H o3)) (I D8 (I K3 a6)) (G (H r8))
lemma Yz:U ie du 8:=d8 (b4 qq (E (G vL))) (I (c6 3583 Z4) (I Xc (I Gl a6))) (H (F r8))
lemma Zb:U gn dt 9:=d8 (b4 uN (E (H vM))) (I Ao (I Wh (I B7 (I aZ (I (a4 (O (E xX)) B7) a6))))) (H (E r8))
set_option maxHeartbeats 0 in
lemma tT:a7 it nx uh gb jj 0x22924922 9 [63,4032,fq,fr] Um du=AC:=by decide +kernel
lemma Gm:U it du 9:=i7 (c5 63 qd (b8 (b4 (N xU) (G (G vL))) (I Za a6) (F (F r8))) (c4 yH (c5 fq qa (b8 (b4 (N xU) (H (H vM))) (I Yv a6) (E (F r8))) (c4 (N qy) (c5 4032 q16 (b8 (b4 (N xU) (F (H vM))) (I (a4 (N (F xX)) G7) a6) (G (F r8))) (c4 (O qy) (c5 fr qb (m2 [63,4032,fq] (b9 (O (G xX)) (a4 (N (E xX)) Zb))) (c4 (N (G xX)) (b8 (b4 (N xU) (G (H vM))) (I (c6 3583 Z1) (I Q5 (I E0 (I Fz (I (c6 3583 Od) a6))))) tT)))))))))
lemma Q9:U kq du 7:=a4 (N (E vW)) Gi
set_option maxHeartbeats 0 in
lemma tU:a7 gn js ld gb ii 0x9239218e1 9 [63,ga,fq,fr] Ur du=AC:=by decide +kernel
lemma Zc:U gn du 9:=i7 (c5 fq qa (b8 (b4 uN (H (F vM))) (I Yw a6) (F (E r8))) (c4 rI (c5 ga (N (G vW)) (b8 (b4 uN (F (F vM))) (I (a4 (O (F vW)) y4) a6) (E (E r8))) (c4 (O (H wZ)) (c5 fr qb (b8 (b4 uN (E (F vM))) (I (a4 (N (F vW)) y4) a6) (G (E r8))) (c4 (O (G vW)) (c5 63 qd (b8 (b4 uN (G (F vM))) (I (a4 (O (E vW)) Wt) a6) (H (G r8))) (c4 (N (H yT)) (b8 (b4 uN (H (E vM))) (I Gl (I K3 (I Q9 (I Q5 (I D8 (I Gj a6)))))) tU)))))))))
lemma Zd:U s5 du 4:=a4 (N (H wZ)) D9
lemma Ze:U rd du 7:=a4 (O (F wZ)) Gl
lemma Zf:U mm du 9:=a4 (O (E wZ)) Zc
lemma Zg:U oc du 9:=a4 (N (E wZ)) Gm
lemma Gn:U lm du 8:=d8 (F (H o3)) (I E0 (I Zd (I Ah (I Xc a6)))) (F (G r8))
lemma Zh:U xj du 8:=a4 (O (G wZ)) Gn
set_option maxHeartbeats 0 in
lemma tV:a7 gm lg la gv vq vp 12 [63,4032,ga,fq,fr] Ut du=AC:=by decide +kernel
lemma Zi:U gm du 12:=i7 (c5 fq qa (b8 (b4 uM (H (E vL))) (I Xd (I (b9 uL D8) (I (b9 uL K3) (I (b9 uL Q5) (I (b9 uL Gj) (I (b9 zZ Y1) (I (b9 uL E0) (I Yv (I Yw (I (a4 (N (F xW)) y4) (I (a4 (O (E xW)) y4) (I (b9 uL Ah) a6)))))))))))) tR) (c4 rI (c5 63 qd (b8 (b4 uM (E (E vL))) (I Yx a6) (G (G r7))) (c4 yM (c5 4032 q16 (b8 (b4 uM (G (E vL))) (I Yy a6) (H (H r8))) (c4 (O qy) (c5 ga (N (G vW)) (b8 (b4 uM (H (G vL))) (I Eh a6) (F (H r8))) (c4 (O (F yO)) (c5 fr qb (b8 (b4 uM (F (G vL))) (I Yu a6) (E (H r8))) (c4 (N (H yO)) (b8 (b4 uM (F (E vM))) (I Yz (I Gm (I E0 (I Fz (I Gj (I Q5 (I Zc (I D8 (I Q9 (I K3 (I Zd (I Ah (I Ze (I (a4 (N (F wZ)) Q9) (I Zf (I Zg (I (a4 (N (G wZ)) Zh) (I (a4 (O (H yO)) Gn) (I Gn (I Zh a6)))))))))))))))))))) tV)))))))))))
lemma Zj:d5 s6 5:=d9 (a4 (N (E yO)) (c8 G3))
set_option maxHeartbeats 0 in
lemma tW:a7 ma 843145376 77204758 fy jp 0x8618e49a69669a3 11 [] Uw ef=AC:=by decide +kernel
lemma Go:d5 wi 10:=d9 (a4 (N (F qK)) (c8 Fv))
abbrev Of:=l5 c7 ja Uy dz
abbrev sC:=y3 c7 ja jr fs kk
abbrev uA:List g6:=[⟨0,CC 0x249259e59238e3 (g1 Of),Of⟩]
lemma tX:uA.all (sC 14)=AC:=by decide +kernel
lemma Zk:U jq fe 11:=a4 (N (F zH)) Ae
lemma Zl:U jb ed 9:=a4 (N (E zI)) M1
lemma Zm:U po ed 6:=a4 (O (G zI)) X0
abbrev Og:=l5 c7 ja Uz ed
abbrev sD:=y3 c7 ja jr fs jp
abbrev uB:List g6:=[⟨0,CC 0xa649679278e38e3 (g1 Og),Og⟩]
set_option maxHeartbeats 0 in
lemma tY:uB.all (sD 14)=AC:=by decide +kernel
lemma Zn:U ie ds 8:=a4 (N (H zJ)) P4
lemma Gp:U ie dz 8:=a4 (O (F zJ)) P4
lemma Aj:d5 il 9:=d9 (i7 (c5 fu wM (b8 (b4 vZ (H (G vM))) (I Yz (I Q2 a6)) (F (H q3))) (c4 zY (c5 fw wW (b8 (b4 vZ (F (G vM))) (I (c6 4031 A0) (I P3 (I K0 (I Zn a6)))) (E (H q3))) (c4 (O (H zK)) (c5 fv wV (b8 (b4 vZ (E (G vM))) (I Es (I P4 a6)) (G (H q3))) (c4 (N (G zJ)) (c5 fz rP (b8 (b4 vZ (G (G vM))) (I X4 a6) (H (F q3))) (c4 (O (G zJ)) (c5 fx wU (b8 (b4 vZ (H (H vN))) (I Gp a6) (F (F q3))) (c4 (N (E zJ)) (c5 4032 uU (b8 (b4 vZ (F (H vN))) (I (c6 4093 Z4) (I (c6 4093 G3) (I (c6 4093 G5) (I Xq (I (a4 (N (F zJ)) L2) (I Ai a6)))))) (E (F q3))) (c4 (O (E zJ)) (b8 (b4 vZ (E (H vN))) (I (c8 G3) (I (c8 G5) (I (c8 Fu) (I (c8 Xy) a6)))) (G (F q3))))))))))))))))
lemma Gq:U lj dv 7:=a4 (N (H zK)) Ze
lemma Zo:U ri dv 7:=a4 (O (F zK)) Gq
lemma Zp:U gq dv 10:=d8 (b4 yP (G (H vN))) (I Z3 (I Af (I Gh (I Ef (I X3 (I Gi (I Zo (I Wd (I Yo a6))))))))) (H (E q3))
lemma Zq:U ts ea 10:=d8 (E qz) (I (a4 (O (E zK)) Zf) a6) (F (E q3))
lemma Gr:U rt ds 10:=d8 (O (G qz)) (I R2 a6) (G (E q3))
lemma Zr:U lf dz 6:=a4 (N (H xA)) M0
lemma Dh:d5 wn 6:=d9 (a4 (O (F xA)) (c8 C0))
lemma W7:d5 iw 8:=d9 (i7 (c5 gk (N (G xA)) (b8 (b4 rS (E (G vN))) (I D7 (I Wb a6)) (E (F q4))) (c4 (O (H xB)) (c5 fx wU (b8 (b4 rS (G (G vN))) (I Zr a6) (G (F q4))) (c4 (O (G xA)) (c5 fw wW (b8 (b4 rS (H (H vO))) (I R4 (I Ei (I (c6 4031 G2) a6))) (H (E q4))) (c4 (N (E xA)) (c5 fr ql (b8 (b4 rS (F (H vO))) (I aO a6) (F (E q4))) (c4 (O (E xA)) (c5 ft yK (b8 (b4 rS (E (H vO))) (I (d8 (E (H o3)) (I X0 a6) (E (G r8))) a6) (E (E q4))) (c4 (N (F xA)) (b8 (b4 rS (G (H vO))) (I (c8 G2) (I (c8 Eg) (I (c8 Gg) (I (c8 Eu) a6)))) (G (E q4))))))))))))))
lemma Di:d5 tp 8:=d9 (a4 (N (H xB)) (c8 W7))
lemma Nn:d5 nh 5:=d9 (a4 (O (F xB)) (c8 P8))
lemma Dj:U jz ec 6:=a4 (O (E xB)) o9
lemma J7:d5 jz 5:=d9 (a4 (N (G xB)) (c8 K4))
lemma No:d5 yw 4:=d9 (a4 (O (H wK)) (c8 Fj))
lemma Dk:d5 gn 8:=d9 (i7 (c5 63 xI (b8 (b4 uN (H (F vO))) (I Dj (I (c6 4094 K4) a6)) (H (G q4))) (c4 yH (c5 fq wL (b8 (b4 uN (F (F vO))) (I (c6 4079 C0) (I Dz (I (a4 (N (E xB)) X1) a6))) (F (G q4))) (c4 (N qy) (c5 ga (N (F wK)) (b8 (b4 uN (E (F vO))) (I (a4 (O (G xB)) Fg) a6) (E (G q4))) (c4 (O (E wK)) (c5 fu wM (b8 (b4 uN (G (F vO))) (I Q9 a6) (G (G q4))) (c4 (O (F wK)) (c5 fr ql (b8 (b4 uN (H (E vO))) (I Fh a6) (H (H q5))) (c4 (N (H wK)) (b8 (b4 uN (F (E vO))) (I (c8 C0) (I (c8 K4) (I (c8 J7) (I (c8 No) a6)))) (F (H q5))))))))))))))
lemma Np:d5 it 8:=d9 (a4 (N (E wK)) (c8 Dk))
lemma Dl:U pb ed 8:=a4 (N (G wK)) Z9
lemma Nq:U kg dz 8:=a4 (N (H xY)) Dl
lemma Dm:U ro dt 6:=a4 (O (E xY)) o9
lemma Nr:d5 ro 5:=d9 (a4 (N (E xY)) (c8 G3))
set_option maxHeartbeats 0 in
lemma jO:a7 gq nl mx gi ii 0x8639238e4 9 [63,4032,fz,fw,ft,fx,fv] Ks a5=AC:=by decide +kernel
lemma Ns:d5 gq 9:=d9 (i7 (c5 ft yK (b8 (b4 yP (E (E vO))) (I Dl (I (a4 (O (H xY)) Dl) a6)) (E (H q5))) (c4 yI (c5 fx wU (b8 (b4 yP (G (E vO))) (I Nq (I (a4 (O (F xY)) (a4 (O (G wT)) Z9)) a6)) (G (H q5))) (c4 (N (F zL)) (c5 fw wW (b8 (b4 yP (H (G vO))) (I Yk (I Z9 a6)) (H (F q5))) (c4 (O (F zL)) (c5 63 xI (b8 (b4 yP (F (G vO))) (I Z0 a6) (F (F q5))) (c4 (N (H zL)) (c5 fz rP (b8 (b4 yP (E (G vO))) (I Af a6) (E (F q5))) (c4 (O (H zL)) (c5 4032 uU (b8 (b4 yP (G (G vO))) (I (a4 (N (F xY)) P4) a6) (G (F q5))) (c4 (N (G xY)) (c5 fv wV (b8 (b4 yP (H (H vQ))) (I o9 (I Dm a6)) (H (E q5))) (c4 (O (G xY)) (b8 (b4 yP (F (H vQ))) (I (c8 G5) (I (c8 G4) (I (c8 Nr) (I (c8 Z6) (I (c8 K2) (I (c8 Xz) a6)))))) jO))))))))))))))))
set_option maxHeartbeats 0 in
lemma kE:a7 im js sg gi kk 0x228a28a49238a3 9 [fw,fx,fv] Nl eb=AC:=by decide +kernel
lemma Nt:d5 im 9:=d9 (i7 (c5 4032 uU (c5 fw (O (E yQ)) (b8 (b4 yR (E (H vQ))) (I (b9 (O (F uZ)) Zn) a6) (F (E q5))) (c4 qv (c5 fx (O (F yQ)) (b8 (b4 yR (G (H vQ))) (I (b9 (O (G zL)) Gp) a6) (E (E q5))) (c4 (N (F yQ)) (c5 fv (O (H yQ)) (b8 (b4 yR (H (F vQ))) (I (b9 (N (G zL)) Zb) a6) (G (E q5))) (c4 (N (H yQ)) (b8 (b4 yR (F (F vQ))) (I (c6 4093 J7) (I (c6 4093 Z1) (I (c6 4093 K4) (I (c6 4093 Z4) (I (c6 4093 Xx) (I (c6 4093 (d9 (a4 (N (E zL)) (c8 Q4)))) (I W8 (I Ai (I Nz a6))))))))) kE))))))) (c4 (N zS) (b8 (b4 yR (E (F vQ))) (I (c8 Dk) a6) (H (G q5))))))
abbrev jE:=l5 gp ku Kt a5
abbrev jG:=y3 gp ku kp gl kd
abbrev Dd:=u8 gl kd yx 11 [63,4032,ga,fq,fr,fw,ft,fx,gk,fv] gp jE
abbrev Dc:=Dd.flatMap (fun s=>p6 gp gl kd 10 (AC,s))
abbrev Cx:=J3 gp ku kp gl kd 10
set_option maxHeartbeats 0 in
lemma hV:(Dc.take 19).all (Cx)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hW:(Dc.drop 19).all (Cx)=AC:=by decide +kernel
lemma iZ:Dc.all (Cx)=AC:=G9 hV hW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:Dd.all (jG 11)=AC:=M2 gp ku kp gl kd 8 Dd (by decide +kernel) iZ
lemma Nu:d5 gp 11:=d9 (i7 (c5 fq wL (b8 (b4 xC (H (F vN))) (I (a4 (N (F zK)) Zp) (I Zq a6)) (E (E q3))) (c4 rI (c5 63 xI (b8 (b4 xC (F (F vN))) (I (a4 (N (E zK)) Gr) (I (a4 (O (G zK)) (d8 (N (G qz)) (I Eo a6) (H (G q3)))) a6)) (F (G q3))) (c4 yM (c5 4032 uU (m2 [63,fq] (d8 (b4 xC (E (F vN))) (I Eo (I (a4 (N (G zK)) Gr) a6)) (E (G q3)))) (c4 (O qy) (c5 ga (N (F wK)) (m2 [63,4032,fq] (d8 (b4 xC (G (F vN))) (I Ap (I Ep a6)) (G (G q3)))) (c4 (O (F yO)) (c5 gk (N (G xA)) (b8 (b4 xC (H (E vN))) (I M1 a6) (H (H q4))) (c4 (N (F zM)) (c5 fr ql (b8 (b4 xC (F (E vN))) (I (a4 (O (H xA)) R2) a6) (F (H q4))) (c4 (O (F zM)) (c5 ft yK (b8 (b4 xC (E (E vN))) (I Zl a6) (E (H q4))) (c4 (N (H zM)) (c5 fw wW (b8 (b4 xC (G (E vN))) (I R2 a6) (G (H q4))) (c4 (O (H zM)) (c5 fv wV (b8 (b4 xC (H (G vN))) (I Yb a6) (H (F q4))) (c4 (N (G yQ)) (c5 fx wU (b8 (b4 xC (F (G vN))) (I Hb a6) (F (F q4))) (c4 (O (G yQ)) (b8 (b4 xC (G (F vQ))) (I (c8 Xh) (I (c8 Di) (I (c8 W7) (I (c8 Fr) (I (c8 Eu) (I (c8 Et) (I (c8 P9) (I (c8 P8) (I (c8 Fd) (I (c8 G2) (I (c8 Gg) (I (c8 Nn) (I (c8 (d9 (a4 (N (F xB)) (c8 Dh)))) (I (c8 Dh) (I (c8 (d9 (a4 (O (G wK)) (c8 Np)))) (I (c8 Ya) (I (c8 (d9 (a4 (O (E zL)) (c8 Ns)))) (I (c8 (d9 (a4 (N (E yQ)) (c8 Nt)))) a6)))))))))))))))))) jP))))))))))))))))))))))
lemma Nv:d5 L0 8:=d9 (a4 (O (E zM)) (c8 Fn))
lemma Nw:U je dt 8:=i7 (c5 fz (O (E zN)) (b8 (b4 qf (H (E vQ))) (I (b9 yS o9) (I (b9 yS Dm) a6)) (F (G q5))) (c4 wR (c5 ga (O (F zN)) (b8 (b4 qf (F (E vQ))) (I (a4 (O (G zM)) C1) a6) (E (G q5))) (c4 (N (F zN)) (c5 fr (O (H zN)) (b8 (b4 qf (E (E vQ))) (I (a4 (N (G zM)) C1) a6) (G (G q5))) (c4 (N (H zN)) (b8 (b4 qf (G (E vQ))) (I o9 (I R5 (I Dm a6))) (H (H q6)))))))))
set_option maxHeartbeats 0 in
lemma jQ:a7 jw ux vn gb ii 0x922924922 9 [63,fz,ga,fq] Ld ds=AC:=by decide +kernel
lemma Nx:d5 mm 8:=d9 (a4 (N (N (F rE))) (c8 Dk))
lemma Oc:d5 yr 6:=d9 (a4 (O (N (E rE))) (c8 Dh))
set_option maxHeartbeats 0 in
lemma jR:a7 jg su sn fy kk 0x23865965924861 10 [4032,ga,fq,fr] Li ds=AC:=by decide +kernel
lemma Ny:U jg ds 10:=i7 (c5 fq qo (b8 (b4 (N xF) (N (F qW))) (I X7 a6) (E (F q6))) (c4 rI (c5 ga xZ (b8 (b4 (N xF) (E qW)) (I (a4 (O (N (F rE))) Wj) a6) (G (F q6))) (c4 (O (H wZ)) (c5 4032 (O zS) (b8 (b4 (N xF) (O (G qW))) (I Aq a6) (H (E q6))) (c4 (H (G rE)) (c5 fr yA (b8 (b4 (N xF) (N (G qW))) (I aV a6) (F (E q6))) (c4 (N (N (E rE))) (b8 (b4 (N xF) (H qi)) (I (c6 4031 W7) (I (c6 4031 Nx) (I (c6 4031 Vz) (I (c6 4031 G2) (I Hi (I R4 (I Ej (I (a4 (O (E rE)) Fs) (I (c6 4031 Oc) a6))))))))) jR)))))))))
abbrev Jz:=l5 c7 ja Lm ds
abbrev jH:=y3 c7 ja jr fs ke
abbrev De:List g6:=[⟨0,CC vf (g1 Jz),Jz⟩]
abbrev W3:=De.flatMap (fun s=>p6 c7 fs ke 13 (AC,s))
abbrev W1:=J3 c7 ja jr fs ke 13
set_option maxHeartbeats 0 in
lemma hZ:(W3.take 1).all (W1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iA:((W3.drop 1).take 10).all (W1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iB:(W3.drop 11).all (W1)=AC:=by decide +kernel
lemma jA:W3.all (W1)=AC:=G9 hZ (n0 iA iB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jS:De.all (jH 14)=AC:=M2 c7 ja jr fs ke 11 De (by decide +kernel) jA
abbrev Ka:=l5 c7 ja Lp ea
abbrev jI:=y3 c7 ja jr fs jp
abbrev kG:List g6:=[⟨0,CC 0x8e38e49238e38e4 (g1 Ka),Ka⟩]
lemma jT:kG.all (jI 14)=AC:=by decide +kernel
abbrev Kb:=l5 c7 ja Ls dv
abbrev jJ:=y3 c7 ja jr fs 0x20820820820820820
abbrev kH:List g6:=[⟨0,CC 0x229269a69249a68e3 (g1 Kb),Kb⟩]
set_option maxHeartbeats 0 in
lemma jU:kH.all (jJ 14)=AC:=by decide +kernel
lemma Oa:U 2663040 eb 4:=a4 (N (N (H wC))) Ej
lemma Ob:U xl eb 8:=a4 (N (N (F wC))) (d8 (N (G (G o3))) (I Zr a6) (O (F v3)))
set_option maxHeartbeats 0 in
lemma kD:a7 jk vg uf gf jc 0x218638e5864 10 [fw,ft,fu] Ni eb=AC:=by decide +kernel
abbrev Kc:=l5 c7 ja Lu eb
abbrev jK:=y3 c7 ja jr fs ix
abbrev Df:List g6:=[⟨0,CC 0x9e59e79e39238e3925 (g1 Kc),Kc⟩]
abbrev W4:=Df.flatMap (fun s=>p6 c7 fs ix 13 (AC,s))
abbrev W2:=J3 c7 ja jr fs ix 13
set_option maxHeartbeats 0 in
lemma iC:(W4.take 9).all (W2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iD:((W4.drop 9).take 8).all (W2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iE:(W4.drop 17).all (W2)=AC:=by decide +kernel
lemma jB:W4.all (W2)=AC:=G9 iC (n0 iD iE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jV:Df.all (jK 14)=AC:=M2 c7 ja jr fs ix 11 Df (by decide +kernel) jB
lemma Dn:d5 zn 5:=d9 (a4 (N (N (H wD))) (c8 K1))
lemma jW:a7 ik nz nq fy jt 0x238e3 9 [63,fz,ga,fx,fu,fv] Mb dw=AC:=by decide +kernel
lemma jX:a7 ik nz nq fy ii 0x8e39248e3 9 [63,fz,ga,fr,fx,fu,fv] Mc a5=AC:=by decide +kernel
def Da:List J:=[⟨63,0x1ffc00000000000000000001ff,0x3c03c01f001e001e003c00f001e00f000f0007800f000f001e01e000101002210420448442021f,0x1ffc00000000000000000001e0,0x3c03c01f001e001e003c00f001e00f000f0007800f000f001e01fffc10100221042044844203e0,0x3c03c01f001e001e003c00f001e00f000f0007800f000f001e01e0001010022104204484420200,ti,0,ti,0x1001041041000041040001041040040⟩,⟨4032,0x1ffe000000000000000000001fe00,0x3c03c01e001e001e007c00f001e00f000f0007800f001f001e000003c2020444008408908047c20,0x1ffe0000000000000000000018200,0x3c03c01e001e001e007c00f001e00f000f0007800f001f001e1ffe03c2020444008408908058220,0x3c03c01e001e001e007c00f001e00f000f0007800f001f001e000003c2020444008408908040020,za,0,za,0x1041041041040000041040041040000000001⟩,⟨0x3f000,0xfffffffffffffffffffe0000000000000000003ffffe0000,0x4004000000200020008001000200100000000000000000000000200000000800000001210880040,0xfffffffffffffffffffe0000000000000000002def760000,0x4004000000200020008001000200100fffffffffffffffffffe0200000000800000002def760040,0x4004000000200020008001000200100000000000000000000000200000000800000000000000040,vc,0,vc,0x1001000041041041041041000000041040040⟩,⟨0xfc0000,0x3ffffffffff0000000000000000000000000000000000ffffc000000000,0x38018006001c001c003000000000000007000380030006000e000c00c00041000273870021008080,0x3ffffffffff00000000000000000000000000000000008c78c000000000,0x38018006001c001c003003ffffffffff07000380030006000e000c00c0004100028c78c021008080,0x38018006001c001c003000000000000007000380030006000e000c00c00041000200000021008080,tk,0,tk,0x1041041001040041041001041040041001⟩,⟨0x3f000000,0x3ffffffffffffffc000000000000000000000000000000000000000fffff00000000000000,0xc0020000000000000000006000c0020018000c000400180010003003000086198c00080040100000,0x3ffffffffffffffc0000000000000000000000000000000000000009e67300000000000000,0xc002003ffffffffffffffc6000c0020018000c000400180010003003000089e67300080040100000,0xc0020000000000000000006000c0020018000c000400180010003003000080000000080040100000,ve,0,ve,0x1040041041041041040000041041041041000⟩,⟨0xfc0000000,0xffffffc000000000000000000000000000000000000000000000000003fff0000000000000000000,0x3800e001e001c003800f001c00e000f0007800e000e001c01c03cf08201080102002210100,0xffffffc00000000000000000000000000000000000000000000000000030f0000000000000000000,0xfffffff800e001e001c003800f001c00e000f0007800e000e001c01c0030f8201080102002210100,0x3800e001e001c003800f001c00e000f0007800e000e001c01c000008201080102002210100,vl,0,vl,0x1041001040040001041041041041001001041⟩,⟨0x41041041,0x1fff0000000000000000fffe00000000000000001fc0003e0000,0x4046044821202220224044a111422000281114088c1128110000502504410208840018c000360401,0x1fff0000000000000000fffe0000000000000000070000080000,0x4046044821202220224044a111423fff281114088c112811fffe5025044102088400070000080401,0x4046044821202220224044a111422000281114088c11281100005025044102088400000000000401,vx,0,vx,0x1041041000041041040040001041040041000⟩,⟨0x82082082,0x1fffc0000000000000000000000ffff0001ffe0000000001f00000003c1fe00,0x8088092024404440400010022004401410220811102000022020008408200001310810003418202,0x1fffc0000000000000000000000ffff0001ffe0000000000c00000000807c00,0x80880920244044405fffd0022004401410220811102ffff2203ffe8408200000c10810000807c02,0x8088092024404440400010022004401410220811102000022020008408200000010810000000002,zq,0,zq,0x1041041041041040001041041040001040001⟩,⟨0x104104104,0x3ffc0000000000000000000000000000000007fff000000000000000ff000000000007c000000,0x909000044408480848108842408482121224091200001222142424428800f411082102006c000804,0x3ffc0000000000000000000000000000000007fff000000000000000f00000000000010000000,0x9093ffc4440848084810884240848212122409127fff122214242442880f04110821020010000804,0x90900004440848084810884240848212122409120000122214242442880004110821020000000804,tm,0,tm,0x41041041001041041041041041041001000⟩,⟨0x208208208,0xfffc0000000001fffe0000000fffe0000000ffff800000000000000003f00001e003e00380000000,0x900880090000001100480000024004800000024004400480080103000006000600180001008,0xfffc0000000001fffe0000000fffe0000000ffff800000000000000003c000018003800200000000,0xfffc0900880091fffe0110048fffe0240048ffff802400440048008013c000018003800200001008,0x900880090000001100480000024004800000024004400480080100000000000000000001008,vm,0,vm,0x1041040001040041041001041000040000041⟩,⟨0x410410410,0xfffe00000003fff0000000ffff000000000000000000000000003e00fc003c00000000,0x120122110000080908220000409084800004024204840884090811021040026008c002c00002010,0xfffe00000003fff0000000ffff00000000000000000000000000180070001000000000,0x120122110fffe80908223fff4090848ffff40242048408840908110210400180070001000002010,0x1201221100000809082200004090848000040242048408840908110210400000000000000002010,tj,0,tj,0x1040001001001001000041000001041⟩,⟨ii,0x3fff000000000000000000000000000000000000000000001ffc000fc000000000000001ff,0x2601600000930113012c021808301180848082404280850089010a00020809c000420412108841e0,0x3fff000000000000000000000000000000000000000000001ffc000600000000000000001f,0x2601603fff930113012c021808301180848082404280850089010a1ffe080600004204121088401f,0x2601600000930113012c021808301180848082404280850089010a00020800000042041210884000,vd,0,vd,0x1001001041041041041041040001041040040⟩]
set_option maxHeartbeats 0 in
lemma iS:Da=l5 c7 ja Md (B 4095):=by decide +kernel
abbrev jL:=y3 c7 ja jr fs gy
abbrev Dg:List g6:=[⟨0,CC th (g1 Da),Da⟩]
abbrev m4:=Dg.flatMap (fun s=>p6 c7 fs gy 13 (AC,s))
abbrev n4:=J3 c7 ja jr fs gy 13
abbrev J0:=J3 c7 ja jr fs gy 12
set_option maxHeartbeats 0 in
lemma iF:(m4.take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iG:((m4.drop 1).take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iH:((m4.drop 2).take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iI:((m4.drop 3).take 2).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iJ:((m4.drop 5).take 3).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iK:((m4.drop 8).take 1).all (n4)=AC:=by decide +kernel
abbrev Ce:=((m4.drop 9).take 1).flatMap (p6 c7 fs gy 12)
set_option maxHeartbeats 0 in
lemma fF:(Ce.take 14).all (J0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fG:(Ce.drop 14).all (J0)=AC:=by decide +kernel
lemma fQ:Ce.all (J0)=AC:=G9 fF fG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:((m4.drop 9).take 1).all (n4)=AC:=Ay c7 ja jr fs gy 10 ((m4.drop 9).take 1) (by decide +kernel) fQ
set_option maxHeartbeats 0 in
lemma iM:((m4.drop 10).take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iN:((m4.drop 11).take 2).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iO:((m4.drop 13).take 4).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:((m4.drop 17).take 3).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gT:((m4.drop 20).take 5).all (n4)=AC:=by decide +kernel
abbrev Cb:=((m4.drop 25).take 1).flatMap (p6 c7 fs gy 12)
set_option maxHeartbeats 0 in
lemma eX:(Cb.take 17).all (J0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eY:(Cb.drop 17).all (J0)=AC:=by decide +kernel
lemma fE:Cb.all (J0)=AC:=G9 eX eY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:((m4.drop 25).take 1).all (n4)=AC:=Ay c7 ja jr fs gy 10 ((m4.drop 25).take 1) (by decide +kernel) fE
set_option maxHeartbeats 0 in
lemma gV:((m4.drop 26).take 2).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gW:((m4.drop 28).take 5).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gX:((m4.drop 33).take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gY:((m4.drop 34).take 1).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gZ:((m4.drop 35).take 2).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hD:((m4.drop 37).take 4).all (n4)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hE:(m4.drop 41).all (n4)=AC:=by decide +kernel
lemma jC:m4.all (n4)=AC:=G9 iF (n0 iG (n0 iH (n0 iI (n0 iJ (n0 iK (n0 iL (n0 iM (n0 iN (n0 iO (n0 gS (n0 gT (n0 gU (n0 gV (n0 gW (n0 gX (n0 gY (n0 gZ (n0 hD hE))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jY:Dg.all (jL 14)=AC:=M2 c7 ja jr fs gy 11 Dg (by decide +kernel) jC
abbrev gJ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:e5 c7 h5 jr fs 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:(u8 fs 0 0 14 [] c7 (l5 c7 h5 [] a5)).all (fun s=>gJ.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:d5 c7 14:=fD gN h9 fB (I (i0 h9 i1 (O (H xD)) (b9 (N (H xD)) G8)) (I (i0 h9 i1 (O (E wG)) (a4 (N (F wG)) Ed)) (I (i0 h9 i1 (O (G wH)) (b9 (N (G wH)) Y3)) (I (i0 h9 i1 (N (F vA)) (d8 (b4 uK (F (G vE))) (I Wm (I (b9 yS Wq) (I (b9 yS Q0) (I (b9 yS o9) a6)))) (N (N (E v5))))) (I (i0 h9 i1 (N (E vA)) (a4 (O (E vA)) X9)) (I (i0 h9 i1 (N (G vA)) (b9 (O (H xO)) Q1)) (I (C3 (b4 zO (H (E vK))) (I (c6 2047 Z8) (I (c6 2047 L4) (I (c6 2047 G6) (I Yb (I Q7 (I Q0 (I Ao (I (a4 (N (F xE)) Wq) a6)))))))) tH) (I (i0 h9 i1 (O (E xE)) (b9 qx G8)) (I (i0 h9 i1 (O (G qm)) Ye) (I (i0 h9 i1 (N (H xV)) (b9 q5h Yt)) (I (i0 h9 i1 (O (F xV)) Ae) (I (i0 h9 i1 (N (F xV)) Q8) (I (i0 h9 i1 (O (E xV)) Yg) (I (i0 h9 i1 (N (E xV)) Yt) (I (i0 h9 i1 (N (G xV)) Yu) (I (i0 h9 i1 (N (F yO)) (b9 uL Zi)) (I (i0 h9 i1 (O (E yO)) Eh) (I (i0 h9 i1 (O (H zP)) (d8 (F qz) (I (a4 (N (G yO)) (d8 (H qz) (I (b9 uS Yd) (I (b9 uX K6) (I (b9 uX D9) (I (c6 3067 Zj) (I (b9 uS (a4 (O (G yO)) E1)) (I (b9 uS Ey) (I (b9 uS Y6) (I (b9 uS Wc) (I (d8 (G (H o3)) (I (b9 uX Ad) (I (b9 uS Y6) (I (b9 uX K6) (I (c6 3067 Zj) a6)))) (G (G r8))) (I (b9 uX Gf) a6)))))))))) tW)) a6) (H (H q3)))) (I (i0 h9 i1 (N (H zP)) Yy) (I (i0 h9 i1 (O (F zP)) Yx) (I (i0 h9 i1 (N (F zP)) Zi) (I (i0 h9 i1 (O (E zP)) (b9 zV G8)) (I (i0 h9 i1 (N (E zP)) Gk) (I (i0 h9 i1 (O (G zP)) X9) (I (i0 h9 i1 (N (G zP)) X5) (I (i0 h9 i1 (N (H qK)) (a4 (O (H qK)) Q8)) (I (i0 h9 i1 (O (F qK)) (b9 yC Q1)) (I (C3 (b4 zO (E (E vM))) (I (c6 3839 Z8) (I (c6 3839 Go) (I (c6 3839 (d9 (a4 (O (E qK)) (c8 G6)))) (I (a4 (N (E qK)) Q7) (I aQ (I (a4 (O (G qK)) L9) (I Hb (I (a4 (N (G qK)) M1) (I (a4 (O (H zH)) En) a6))))))))) tX) (I (i0 h9 i1 (N (H zH)) (b9 (O (F zH)) G8)) (I (i0 h9 i1 (N (E zH)) (a4 (O (E zH)) Zk)) (I (i0 h9 i1 (O (G zH)) (b9 (N (G zH)) Y3)) (I (i0 h9 i1 (O (H zI)) Zk) (I (i0 h9 i1 (O (F zI)) (a4 (N (H zI)) Ed)) (I (i0 h9 i1 (N (F zI)) (b9 (O (E zI)) Q1)) (I (C3 (b4 zO (G (E vM))) (I (c6 3967 Fv) (I Fx (I (c6 3967 G6) (I (c6 3967 L4) (I (a4 (O (F wJ)) X0) (I Zl (I Zm (I aP (I (a4 (N (G zI)) Q7) (I Xe a6)))))))))) tY) (I (i0 h9 i1 (N (H zQ)) (a4 (O (H zQ)) X9)) (I (i0 h9 i1 (O (F zQ)) Em) (I (i0 h9 i1 (N (F zQ)) (b9 (N yX) Y3)) (I (i0 h9 i1 (N (E zQ)) (a4 (O (E zQ)) X5)) (I (i0 h9 i1 (N (G zQ)) (a4 (O (G zQ)) Q8)) (I (i0 h9 i1 (O (H zJ)) (b9 yL Q1)) (I (C3 (b4 zO (O (F qi))) (I (c6 4031 Aj) (I (c6 4031 Nu) (I Gr (I (c6 4031 Nv) (I (c6 4031 Ff) (I Wk (I Gb (I (a4 (N (E zM)) Gp) (I Fs (I (a4 (O (G zN)) (d8 (b4 vX (H (G vQ))) (I (a4 (N (E zN)) Nw) a6) (F (H q6)))) (I (i7 (c5 fq qo (b8 (b4 (O xF) (F (G vQ))) (I El a6) (E (H q6))) (c4 rI (c5 63 zT (b8 (b4 (O xF) (E (G vQ))) (I (c6 4030 K9) (I (b9 (O qg) L9) (I (c6 4030 K5) (I (b9 yL (a4 (N (G zN)) Gw)) a6)))) (G (H q6))) (c4 yM (c5 ga xZ (b8 (b4 (O xF) (G (G vQ))) (I Hf a6) (H (F q6))) (c4 (O (E wK)) (c5 fz qr (b8 (b4 (O xF) (H qW)) (I (b9 (O (N qg)) Y9) (I (b9 (N (N qg)) Y2) (I (b9 (N (N qg)) P6) (I (b9 (O (N qg)) Y8) a6)))) (F (F q6))) (c4 (O (F rE)) (b8 (b4 (O xF) (O (F qW))) (I Y2 (I P3 (I P6 (I E1 (I L9 (I X6 a6)))))) jQ)))))))))) (I (a4 (F (G rE)) Ny) (I Ny (I (a4 (O (H wE)) Ee) (I (c6 4031 K9) (I (c6 4031 A0) (I (c6 4031 B8) (I Ei (I (c6 4031 K2) (I (c6 4031 J7) (I P6 (I (c6 4031 K5) a6)))))))))))))))))))))) jS) (I (i0 h9 i1 (O (N (H wE))) G8) (I (C3 (b4 zO (N (F qi))) (I Fl (I (c6 4079 Z8) (I Zq (I (c6 4079 L4) (I (c6 4079 G6) (I (a4 (N (N (H wE))) Fl) (I Fy (I Yq (I (a4 (F (F wE)) (d8 (O (G (E o3))) (I (a4 (H (F wE)) Zg) a6) (F (G q6)))) (I (a4 (E (F wE)) (d8 (N (G (E o3))) (I Gm a6) (E (G q6)))) a6)))))))))) jT) (I (i0 h9 i1 (G (F wE)) Y3) (I (C3 (b4 zO (E qi)) (I (a4 (E (G rE)) (d8 (H (E o3)) (I Q6 a6) (E (E q6)))) (I Zp (I Ab (I Ac (I (a4 (O (E wE)) Ag) (I Ag (I Gh (I Gq (I (a4 (O (N (E wE))) Ab) (I (a4 (N (N (E wE))) Ag) (I (d8 (O (G (G o3))) (I (i7 (c5 gk (G (G wE)) (b8 (F (G o3)) (I y4 a6) (O (H v3))) (c4 (O (H xB)) (b8 (E (G o3)) (I Gd (I X3 (I Gq (I Zo (I Yc (I (c6 4091 (d9 (a4 (F (G wE)) (c8 (d9 (a4 (H (G wE)) (c8 Q3))))))) (I (a4 (E (G wE)) (d8 (H (G o3)) (I Ah (I A3 (I D8 a6))) (G (G q6)))) a6))))))) (O (N (H v3))))))) a6) (N (N (H v3)))) a6))))))))))) jU) (I (C3 (b4 zO (N (F qj))) (I (a4 (O (H wC)) Nw) (I (c6 4093 Nt) (I (c6 4093 L4) (I (c6 4093 Gc) (I (c6 4093 G6) (I (a4 (O (N (H wC))) Wi) (I (i7 (c5 fw (O (E yQ)) (b8 (b4 qh (O (G qi))) (I (a4 (G (G rE)) (d8 (E (E o3)) (I (b9 yL Dj) (I (b9 (O qg) Z5) (I (b9 (O qg) L9) (I (b9 yL Fp) a6)))) (H (G q6)))) a6) (O (N (F v3)))) (c4 qv (c5 fu (F (G wC)) (b8 (b4 qh (N (G qi))) (I (b9 qw Q6) a6) (N (N (F v3)))) (c4 (E (G wC)) (c5 ft (N (N (E wC))) (b8 (b4 qh (H qj)) (I (c6 3965 L3) (I (b9 (O (E wC)) Oa) (I (b9 (O (E wC)) Ob) (I (b9 (O (N (E wC))) Zm) a6)))) (O (E v3))) (c4 (H (G wC)) (b8 (b4 qh (O (F qj))) (I (c6 4093 Nn) (I (c6 4093 L3) (I Oa (I (a4 (O (F wC)) o9) (I W8 (I (a4 (O (N (F wC))) (d8 (F (E o3)) (I Es (I (c6 2047 P8) a6)) (G (E q6)))) (I Ob a6))))))) kD)))))))) (I (c6 4093 (d9 (a4 (G (G wC)) (c8 Fe)))) (I (c6 4093 Od) (I Ai (I (c6 4093 Di) (I (c6 4093 Z1) a6)))))))))))) jV) (I (i0 h9 i1 (O (H wD)) Q1) (I (bP iS (b4 zO (N (G qk))) (I (c6 4095 Wa) (I (c6 4095 (d9 (a4 (O (N (H wD))) (c8 v4)))) (I (c6 4095 G2) (I (c6 4095 Yl) (I (c6 4095 B9) (I (c6 4095 Nv) (I (c6 4095 Di) (I (c6 4095 W7) (I (c6 4095 Nx) (I (c6 4095 Np) (I (c6 4095 (d9 (a4 (N (N (E wD))) (c8 (d9 (i7 (c5 fz rP (b8 (b4 vR (E qj)) (I (c6 4091 v4) (I (c6 4091 Dn) (I Af (I Z3 a6)))) (O (N (E v3)))) (c4 wR (c5 63 xI (b8 (b4 vR (O (G qj))) (I Dj (I Z0 a6)) (N (N (E v3)))) (c4 (O (F wT)) (c5 ga (N (F wK)) (b8 (b4 vR (N (G qj))) (I (c6 4087 J7) (I (c6 4087 K4) (I (c6 4087 Dn) (I X2 (I (a4 (H (F wD)) aW) (I (c6 4087 Nr) a6)))))) (H (G v3))) (c4 (O (N (E wD))) (c5 fv wV (b8 (b4 vR (H qk)) (I o9 a6) (F (G v3))) (c4 (O (E wD)) (c5 fu wM (b8 (b4 vR (O (F qk))) (I Q9 a6) (E (G v3))) (c4 (G (F wD)) (c5 fx wU (b8 (b4 vR (N (F qk))) (I Nq a6) (G (G v3))) (c4 (E (F wD)) (c5 fr ql (b8 (b4 vR (E qk)) (I (c6 4063 J7) (I (c6 4063 L1) (I (c6 4063 B8) a6))) jW) (c4 (F (F wD)) (b8 (b4 vR (O (G qk))) (I (c8 L1) (I (c8 Dn) (I (c8 G5) (I (c8 No) (I (c8 B8) (I (c8 J7) a6)))))) jX))))))))))))))))))))) (I (c6 4095 Ns) (I (c6 4095 (d9 (a4 (H (G wD)) (c8 Aj)))) (I (c6 4095 Aj) (I (c6 4095 Z8) (I (c6 4095 Go) (I (c6 4095 (d9 (a4 (F (G wD)) (c8 Go)))) (I (c6 4095 Gc) (I (c6 4095 G6) (I (c6 4095 L4) (I (c6 4095 Nu) (I (c6 4095 (d9 (a4 (E (G wD)) (c8 Yj)))) (I (c6 4095 (d9 (a4 (G (G wD)) (c8 Aj)))) (I (c6 4095 Oc) (I (c6 4095 L3) a6))))))))))))))))))))))))) jY) a6)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ct g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(13864661152:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j1 c7 (Gs c7) (h6 B6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp gP i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h6 B6 i=0
      . exact Or.inl hx0
      . by_cases hx1:h6 B6 i=c7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (fM Jv (Nat.le_of_not_lt h))
 have hfin:h6 (O4 C.gates B6) C.output=h5:=by
  rw [← gO,h6,fU,List.map_map]
  congr 1;unfold B6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=U5 (nu2:=1) (fV C.gates hF M5.1 M5.2.1 12 B6 (Gs c7) Jv iT hinv C.output hfin) hs (by rw [bO];exact hN)
 rw [← M5.2.2] at hb
 exact fI hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem jM (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (13864661152:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125037__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cw:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,6]⟩,⟨.or,[1,11]⟩,⟨.or,[4,7]⟩,⟨.or,[5,8]⟩,⟨.and,[12,14]⟩,⟨.or,[12,14]⟩,⟨.or,[13,16]⟩,⟨.or,[0,14]⟩,⟨.or,[10,17]⟩,⟨.and,[13,19]⟩,⟨.and,[15,20]⟩,⟨.or,[18,22]⟩,⟨.or,[0,23]⟩,⟨.not,[24]⟩,⟨.or,[21,25]⟩],26⟩
theorem jF:PEqualNP.MetaComplexity.FanInTwo Cw:=by
 intro g hg
 simp only [Cw,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125037__k15_aux
open PEqualNP.Outside.V_meta_125037__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125037__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13864661152 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13864661152 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cw, jF, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => jM C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
