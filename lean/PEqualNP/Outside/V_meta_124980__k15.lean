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
PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0, and PEqualNP/Outside/V_meta_125037__k15.lean (PR #172495,Odinfree),Apache-2.0, extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.V_meta_124980__k15_aux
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
def h5:ℕ:=9580529057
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
lemma gO:y5 (Js.map (fun p=>(9580529057:ℕ).testBit (6*p.1.val+p.2.val)))=h5:=by decide +kernel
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
lemma h9:a5.all (fun x=>(Nat.land x c7==x)&&(x != 0)&&(x != c7))=AC:=by decide +kernel
lemma i1:a5.Nodup:=by decide +kernel
lemma m2w {M K K':ℕ} {A:W ℕ} (d:W ℕ) (hle:K≤K') (h:U M A K'):V M A K d:=fun zs S hl hS hd e=>m2 d h zs S (Nat.le_trans hl hle) hS hd e
abbrev aA (a b:W ℕ):Bool:=a.all (fun x=>b.contains x)
abbrev aB (a:W ℕ) (w:ℕ) (b:W ℕ):Bool:=a.all (fun x=>x==w||b.contains x)
lemma aC {α:Type} {P:α->Prop} {a b c d:α} {l:W α} (ha:P a) (hb:P b) (hc:P c) (hd:P d) (hl:∀ x ∈ l,P x):∀ x ∈ a::b::c::d::l,P x:=I ha (I hb (I hc (I hd hl)))
lemma aD {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (hj:k8 M c f i=AC) (ha:a9 M e g K d=AC) (hl:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:a7 M c f i e g K [] d A=AC):U M A K:=d8 (b4 hj ha) hl h
abbrev aE:=63
abbrev aG:=4032
abbrev aH:=0x3f000
abbrev aI:=0xfc0000
abbrev aJ:=0x3f000000
abbrev aK:=0xfc0000000
abbrev aL:=0x41041041
abbrev aM:=0x82082082
abbrev aO:=0x104104104
abbrev aP:=0x208208208
abbrev aQ:=0x410410410
abbrev aR:=0x820820820
abbrev aS:List (ℕ×ℕ):=[]
abbrev uI:=29127
abbrev uJ:=B 4094
abbrev uK:=0xfffff
abbrev uL:=0x1c01c7
abbrev uM:=0x1c71c7
abbrev uN:=B 3966
abbrev uO:=0x84181
abbrev uQ:=0x143046
abbrev uR:=0x7ffffffff
abbrev uS:=[(uI,7),(uL,7)]
abbrev uT:=0xb0002cb2c
abbrev uU:=B 2015
abbrev uV:=0x8e18e08d485381244d3cc34b3093882c72464c54835021410c0
abbrev uW:=0x1c7007
abbrev uX:=0x84001
abbrev uY:=0x143006
abbrev uZ:=0x3ffff
abbrev va:=0x5d7017
abbrev vb:=0x94001
abbrev vc:=0x543016
abbrev vd:=0xffffffff
abbrev ve:=0xb80000bae
abbrev vf:=B 4091
abbrev vg:=B 4027
abbrev vh:=0xa8002aaaa
abbrev vi:=0x8e18d68547d34d24d14d04cf58e58d50c34b5094c73851c41431425010c0
abbrev vj:=B 4031
abbrev vk:=[(uI,7),(uL,7),(uW,6)]
abbrev vl:=0x20820
abbrev vm:=0x22861
abbrev vn:=0xb8002eb80
abbrev vo:=B 4063
abbrev vp:=0x8e186081f8d48538124d14ce50d7cc34b2c94c84c74463c22c1240
abbrev vq:=0xb8002ebae
abbrev vr:=0x2000241a0
abbrev vs:=0x98000aa0e
abbrev vt:=0xfffffffffffffff
abbrev vu:=[(uT,9),(ve,9),(vh,9),(vn,9)]
abbrev vv:=0x820820
abbrev vw:=0x861861
abbrev vx:=0xe8003aeba
abbrev vy:=0x8a040e288102
abbrev vz:=0xeba03aeba
abbrev vA:=0x23a0304a0
abbrev vB:=0xc8000aa1a
abbrev vC:=0xfffffffffffffffffffffffff
abbrev vD:=0x25965
abbrev vE:=0x24121
abbrev vF:=0x269a6
abbrev vG:=B 2047
abbrev vH:=0x260269a6
abbrev vI:=B 2043
abbrev vJ:=0x220241a0
abbrev vK:=0x4002806
abbrev vL:=0x2e02eb80
abbrev vM:=B 2031
abbrev vN:=0x75965164e68d34b6486476c53c2241
abbrev vO:=B 3839
abbrev vQ:=0x279e7
abbrev vR:=B 3835
abbrev vS:=0x241a1
abbrev vT:=0xfffffffff
abbrev vU:=0xb2c02cb00
abbrev vV:=0x86075b84f6ce8cd84c30b7492488077466c56823c1240
abbrev vW:=0x71c01c0
abbrev vX:=B 4093
abbrev vY:=0x3080180
abbrev vZ:=0x4140040
abbrev v3:=0x13013013
abbrev v4:=0x134d3013
abbrev v5:=B 4015
abbrev wc:=0x13090001
abbrev wd:=0x443012
abbrev we:=0xaaa02aa80
abbrev wf:=0x2cb2c
abbrev wg:=0x24120
abbrev wh:=0x980026980
abbrev wi:=0x9a6026980
abbrev wj:=B 3965
abbrev wk:=0x22024180
abbrev wl:=0x984002800
abbrev wm:=0xbae02eb80
abbrev wn:=0x22a024180
abbrev wo:=0x98400aa00
abbrev wp:=0xffffffffffffffff
abbrev wq:=[(vL,9),(vU,9),(we,9),(wi,9)]
abbrev wr:=0x3cf00f
abbrev wt:=0x34b00e
abbrev wu:=0x7ffffff
abbrev wv:=0xac0aeb000
abbrev ww:=0xb80b8002e
abbrev wx:=0xb4002d02d
abbrev wy:=0x8e081e8d485381278f78d50c4483c71c61c53420c14c0
abbrev wz:=0xbc0bef02f
abbrev wA:=0x2000a4021
abbrev wB:=0x9c0b4b00e
abbrev wC:=0xfffffffffffffffffffff
abbrev wD:=[(wv,9),(ww,9),(wx,9)]
abbrev wE:=0x228a2
abbrev wF:=0xec0efb03b
abbrev wG:=B 2039
abbrev wH:=0x44e34c2052c21811c0
abbrev wI:=0x130134d3
abbrev wJ:=0x13010481
abbrev wK:=0x27027027
abbrev wL:=0x75c69961169064d64c44a3876466453443423411c0
abbrev wM:=0x26026026
abbrev wN:=0x270279c0
abbrev wO:=0x75965164e68d34b648647605302181
abbrev wP:=0x270279e7
abbrev wQ:=0x230241a1
abbrev wR:=0x4003846
abbrev wS:=0x7fffffffffffffff
abbrev wT:=[(vQ,9),(vH,9),(wK,9),(wN,9),(wM,6)]
abbrev wU:=0x20820820
abbrev wV:=0x24861861
abbrev wW:=0x2db6d
abbrev wX:=B 3838
abbrev wY:=0x2ebae
abbrev wZ:=B 2045
abbrev xA:=0x9800269a6
abbrev xB:=B 3967
abbrev xC:=B 3963
abbrev xD:=[(wY,9),(xA,9),(uT,9),(vh,9)]
abbrev xE:=79059
abbrev xF:=0x40e288102
abbrev xG:=B 4030
abbrev xH:=0x32c80cb2
abbrev xI:=B 2046
abbrev xJ:=0x7197585d35d058d4cc2872c6101140
abbrev xK:=0x70001c7
abbrev xL:=0x71c01c7
abbrev xM:=0x3080181
abbrev xN:=0x4140046
abbrev xO:=[(uL,7),(xK,7)]
abbrev xP:=0x269809a6
abbrev xQ:=0x7585d22c6140
abbrev xR:=0x5c05d7
abbrev xS:=0x80581
abbrev xT:=0x540056
abbrev xU:=0xd80db6
abbrev xV:=0x34d00d34
abbrev xW:=0x75c71a69771659475170f68e5cc50b38a589506305304283182100
abbrev xX:=0xe380380
abbrev xY:=0xe38038e
abbrev xZ:=B 3837
abbrev ym:=0xa080180
abbrev yn:=0x430020e
abbrev yo:=0x36d80036
abbrev yp:=0x36d80db6
abbrev yq:=0x320805a0
abbrev yr:=0x4d00816
abbrev yu:=[(xH,9),(xP,9),(xU,9),(xV,8),(yo,8)]
abbrev yv:=0x228a1861
abbrev yw:=0x5d75d7
abbrev yx:=0x94581
abbrev yy:=0x543056
abbrev yz:=0x36db6
abbrev yA:=0x345a0
abbrev yB:=0x170005d7
abbrev yC:=0x134c04d3
abbrev yD:=0x15540555
abbrev yE:=0x69659459271168f60e58c50b38a489285304103182
abbrev yF:=0x175c05d7
abbrev yG:=0x13080581
abbrev yH:=0x4540056
abbrev yI:=[(xR,8),(xL,8),(yB,8),(yC,8),(yD,8)]
abbrev yJ:=0x21861861
abbrev yK:=B 3903
abbrev yL:=B 3775
abbrev yM:=B 3007
abbrev yN:=0x59440e102
abbrev yO:=0x69965869164e60c2c72c51822c1200
abbrev yP:=[(xK,7),(vW,6)]
abbrev yQ:=0x17017017
abbrev yR:=0x71a69969871461361048e48d68c348307686684501200
abbrev yS:=0x15555015
abbrev yT:=0x69869659471151068f50e48c60b589508486405304103182
abbrev yU:=0x4d3013
abbrev yV:=0x71c0007
abbrev yW:=0x7007007
abbrev yX:=0x698688647606302341380
abbrev yY:=0x71c7000
abbrev yZ:=0x69965851351248e50d4cc6886476065024c1480
abbrev y4:=0x175d7017
abbrev zA:=0x13094001
abbrev zB:=0x4543016
abbrev zC:=[(yQ,8),(yS,8),(uW,6),(yU,6),(v3,6),(yV,6),(yW,6),(yY,6)]
abbrev zD:=0x820820820820
abbrev zE:=0x8e38e38e3861
abbrev zF:=0x70071c7
abbrev zG:=0x69969164b387605182301
abbrev zH:=0x4d34d3
abbrev zI:=0x59440e288102
abbrev zJ:=0x134d34d3
abbrev zK:=0x13090481
abbrev zL:=0x443052
abbrev zM:=0xffffffffffffff
abbrev zN:=[(zH,9),(wI,8),(yC,8),(v3,6)]
abbrev zO:=0x8e1860
abbrev zP:=B 4029
abbrev zQ:=0x71c71c0
abbrev zR:=0x51238c608647686382341300
abbrev zS:=B 4079
abbrev zT:=[(xK,7),(vW,6),(yV,6)]
abbrev zU:=0x228a1
abbrev zV:=95703
abbrev zW:=0x35d75
abbrev zX:=0x34521
abbrev zY:=0x15015555
abbrev zZ:=0x71168b38a605304182
abbrev Aa:=0x44e34c1c62052c2181040
abbrev Ab:=0x238e3
abbrev Ac:=0x44e34c2c82051421811c0
abbrev Ad:=[(vD,6),(vF,6),(uI,6),(Ab,6)]
abbrev Af:=0x69969144e64d64c64b6084472c66053423411c0
abbrev Ag:=0x170175d7
abbrev Ah:=0x13014581
abbrev Ai:=0x4003056
abbrev Aj:=[(zV,8),(yB,8),(yQ,8),(wI,8),(zY,8),(zF,8)]
abbrev Al:=0x820820820
abbrev Am:=0x861861861
abbrev An:=0x175d75d7
abbrev Ao:=0x13094581
abbrev Ap:=0x4543056
abbrev Aq:=[(yw,10),(yF,10),(y4,10),(wI,9),(zF,9)]
abbrev Ar:=[(zJ,10),(yS,9),(yQ,9),(uM,9)]
abbrev A0:=0x8a28a1
abbrev A3:=[(zQ,9),(v4,9),(xL,9),(wI,9)]
abbrev B7:=0x8a28a2
abbrev B8:=[(Ag,10),(yF,10),(y4,10),(uM,9),(zH,9),(zY,8),(yD,8),(yS,8),(xE,7),(xK,7)]
abbrev B9:=0x820820820820820
abbrev Cb:=0x9248e38e28a1861
abbrev Ce:=0x965965
abbrev Cw:=0x8e38e3
abbrev Cx:=0xa00a1
abbrev CE:=0x843842
abbrev CF:=0x9c09e7
abbrev CG:=0x9e79e7
abbrev CH:=0xa41a1
abbrev CI:=0x943846
abbrev CJ:=[(uM,9),(Ce,8),(CF,8),(vQ,8)]
abbrev CK:=0x861860
abbrev CL:=0x50c4485c61c53424c0
abbrev CM:=0xdf7df7
abbrev CN:=0xb45a1
abbrev CO:=0xd43856
abbrev CP:=0x7ffffffffffffffffffffffff
abbrev CQ:=B 4092
abbrev CR:=B 4090
abbrev CS:=B 4089
abbrev CT:=B 4085
abbrev CU:=[(uM,8),(Ab,7),(vF,7),(uI,6),(vD,6)]
abbrev CV:=0x238e28a1
abbrev CW:=0xcf3cf3
abbrev CX:=0x59440e50c44a2885c61c53441024c0
abbrev CY:=0x33cf3
abbrev CZ:=0x230238e3
abbrev C0:=0x16596000
abbrev C1:=0x16596580
abbrev Da:=0x12094580
abbrev Dc:=0x4502000
abbrev Dd:=0x31031c71
abbrev De:=0x33033cf3
abbrev Df:=0x330304a1
abbrev Dg:=[(CY,8),(wI,7),(CZ,7),(Dd,7)]
abbrev Dh:=0xcf3033
abbrev Di:=0x5d65d459058e50c4484071c61c53441024c0
abbrev Dj:=0x33cf3033
abbrev Dk:=0x330b0021
abbrev Dl:=0xc43012
abbrev Dm:=0x238e3000
abbrev Dn:=0x33cf3cf3
abbrev Dx:=0x330b04a1
abbrev Dz:=0xc43852
abbrev DA:=[(CW,10),(De,9),(Dj,9),(xH,8),(Dd,7),(Dm,6)]
abbrev DB:=0x9238a1860
abbrev DC:=B 1791
abbrev DD:=B 4075
abbrev DE:=0x35035035
abbrev DF:=0x75a7596586165134d16504ce50d34c68a508387205684502380
abbrev DG:=0x15015015
abbrev DH:=0x71169060e40c68b6084062c52c4182200
abbrev DI:=0x34034d34
abbrev DJ:=0x35035d40
abbrev DK:=0x31c71
abbrev DL:=0x25025940
abbrev DM:=0x35035d75
abbrev DN:=0x31034521
abbrev DO:=0x4001854
abbrev DP:=[(DG,7),(zW,7),(DI,7),(DJ,7),(vD,6),(DK,6),(DL,6)]
abbrev DQ:=0x20820820820
abbrev DR:=0x238e38a28a2
abbrev DS:=B 3071
abbrev DT:=0xc71c71
abbrev DU:=0x5905cf58e30b40a489408385283102200
abbrev DV:=0x35d75d75
abbrev DW:=0x4d41854
abbrev DX:=[(DM,10),(DT,8),(yD,7),(yS,7),(xV,7)]
abbrev DY:=0x238e38a0
abbrev DZ:=0x9e7027
abbrev D6:=B 1983
abbrev D7:=0x36db6036
abbrev D8:=0x7597585d245040e44a4083873464c5584502481140
abbrev D9:=B 4087
abbrev Ea:=0x5d150c5c84471c61c53424c0
abbrev Eb:=0x279e7027
abbrev Ec:=0x230a4021
abbrev Ed:=0x4943006
abbrev Ee:=B 1023
abbrev Ef:=0x71a65861451369261050d68c608487606184481600
abbrev Eg:=0x71c7007
abbrev Eh:=0x6996584ce48d50c6886476064825014c0
abbrev Ei:=0x279e7000
abbrev Ej:=0x75a69975869775351261148e44d48c7485c7446382341300
abbrev Ek:=[(Eg,9),(wK,8),(Ei,8),(wM,6)]
abbrev Em:=0x134d3000
abbrev En:=0x134d34c0
abbrev Eo:=0x13090480
abbrev Ep:=0x443040
abbrev Er:=0x175c05c0
abbrev Es:=0x32c80032
abbrev Et:=0x37df7037
abbrev Eu:=0x330b4021
abbrev Ev:=0x4d43016
abbrev Ew:=B 1919
abbrev Ey:=[(Dh,8),(wK,8),(yo,8),(DE,7)]
abbrev Ez:=0x8e28a2
abbrev EA:=[(D7,9),(Dj,9),(DZ,8),(wK,8),(DE,7),(Dm,6),(Es,6)]
abbrev EB:=0x249238a2861
abbrev EC:=B 4078
abbrev ED:=0x35000d75
abbrev EE:=0x15000555
abbrev EF:=0x34000d34
abbrev EG:=[(zW,8),(zY,8),(vD,7),(DK,7),(ED,7),(DE,7),(EE,6),(DG,6),(EF,6)]
abbrev EH:=0x20820820820820
abbrev EI:=0x238e38a28a2861
abbrev EJ:=[(zW,8),(vD,7),(DK,7),(ED,7),(DE,7),(EE,6),(DG,6),(EF,6)]
abbrev EK:=0x8e38e28a28a1
abbrev EL:=0x260009a6
abbrev EM:=[(vF,7),(EL,7)]
abbrev EN:=[(vH,9),(Ab,7),(xK,7),(vD,6)]
abbrev EO:=0x8e28a0
abbrev EP:=0x26026980
abbrev EQ:=0x4002800
abbrev ER:=[(vF,7),(EL,7),(EP,6)]
abbrev ES:=0x269a6980
abbrev ET:=0x5d45d365174e68d68b6487475c55024c1
abbrev EU:=0x9e79c0
abbrev EV:=0x279e79c0
abbrev EW:=0x230a4180
abbrev EX:=0x4943840
abbrev EY:=[(ES,9),(EU,8),(Ei,8),(yY,6)]
abbrev EZ:=0x70071c0
abbrev E0:=0x69969869164d64b3884473066053421c0
abbrev E1:=[(vQ,8),(wK,8),(yW,7),(uI,6),(Ab,6),(EZ,6),(DL,6),(wM,6),(EP,6)]
abbrev E2:=0x238e38e38e2861
abbrev Fa:=0x65168b387605182301
abbrev Fb:=0x269a6026
abbrev Fc:=0x7597585d244e4483873464c5502481140
abbrev Fd:=0x9a69a6
abbrev Fe:=0x9a6980
abbrev Ff:=0x965025
abbrev Fg:=[(vQ,8),(EU,8),(Fe,7),(Ab,6),(vF,6),(uW,6),(Ff,6)]
abbrev Fh:=0x238e38e2861
abbrev Fi:=0x269a6000
abbrev Fj:=0x279e79e7
abbrev Fk:=0x230a41a1
abbrev Fl:=0x4943846
abbrev Fm:=B 4083
abbrev Fn:=[(EV,10),(wP,10),(Fb,9),(uM,9)]
abbrev Fo:=0x8a2861
abbrev Fp:=[(zF,9),(Ei,9),(Fd,9),(vH,9)]
abbrev Fq:=[(CG,10),(wP,10),(Eb,10),(EV,10),(Eg,9),(ES,9),(yY,7),(Fi,7),(Ab,6),(uW,6)]
abbrev Fr:=0x9659248a2861861
abbrev Fs:=0x32032cb2
abbrev Ft:=0x36036db6
abbrev Fu:=0x320345a0
abbrev Fv:=0x4002816
abbrev Fw:=[(Fs,7),(DI,7),(vF,6),(EF,6),(EP,6)]
abbrev Fx:=0x228a2861
abbrev Fy:=0x36db6d80
abbrev Fz:=0x5d45d365171074e68d68b70a6487475c55845024c1
abbrev FA:=0x37df7df7
abbrev FB:=0x330b45a1
abbrev FC:=0x4d43856
abbrev FD:=0xfffffffffffffffffffffffffffffffffffffff
abbrev FE:=[(yp,11),(CM,11),(Dn,11),(DV,11),(Et,11),(CG,10),(CW,10),(DM,10),(xU,9),(vH,9)]
abbrev FG:=0x8e38a28a1861861
abbrev FH:=[(Dn,11),(DV,11),(Et,11),(CG,10),(yp,10),(vH,9),(De,9),(D7,9),(Fy,9),(xH,8)]
abbrev FI:=0x9238e38e28a1861
abbrev FJ:=0xe40039e79
abbrev FK:=B 3039
abbrev FL:=0x8e28a07de45040e34c2881c62052c42431021c11c0
abbrev FM:=B 3055
abbrev FN:=0x7196584d048d58c4845814c0
abbrev FO:=0x659019019
abbrev FP:=0x69a69a000
abbrev FQ:=0x6db6db01b
abbrev FR:=0x21b090001
abbrev FT:=0x4c064b01a
abbrev FU:=0xffffffffffffffffffffffff
abbrev FV:=[(v4,9),(FO,9),(FP,9)]
abbrev FW:=[(uI,7),(Ab,6),(vD,6)]
abbrev FX:=0xcb2cb2
abbrev FY:=B 3063
abbrev FZ:=B 3582
abbrev F2:=0xb04a1
abbrev Ga:=[(FX,9),(zH,9),(Dh,9),(DT,8)]
abbrev Gb:=0x8a1861
abbrev Gc:=B 3067
abbrev Gd:=0x16016580
abbrev Gf:=0x12014580
abbrev Gg:=0x4002000
abbrev Gh:=16383
abbrev Gi:=0x32032c80
abbrev Gj:=0x36036d80
abbrev Gk:=B 3069
abbrev Gl:=0x32034580
abbrev Gm:=0x37037df7
abbrev Gn:=0x330345a1
abbrev Go:=0x4003856
abbrev Gp:=[(DM,10),(CY,9),(yQ,9),(Gj,8),(Fs,7),(DI,7),(DJ,7),(xE,6),(Gd,6)]
abbrev Gq:=0x259649248e28a1
abbrev Gr:=0x32cb2
abbrev Gv:=[(vH,9),(Gr,7),(EL,7),(Gi,6),(EF,6)]
abbrev Gw:=0x238e28a0
abbrev Gx:=0x175d7000
abbrev Gy:=[(Eg,9),(Gx,8),(DG,7),(uW,6),(C0,6)]
abbrev Gz:=0x238e2860
abbrev GA:=0x75d00075d
abbrev GB:=0x8a189e89b8998568147936d238d40a3493883060c1
abbrev GE:=[(yW,7),(DG,7),(Gd,6),(EZ,6),(uI,6),(xE,6)]
abbrev GF:=0x8e38e38a2
abbrev GG:=0xf3c03cf00
abbrev GH:=0x8e28a18a08dd89b8d98987516cf84d80c34b40a3093887476c64443c22c1240
abbrev GI:=[(zF,8),(yQ,7),(wI,7),(zY,7)]
abbrev GJ:=0xd00d34d
abbrev GK:=0x6d86d769361249148f4ce38d5cc2c92072c6305303342081440
abbrev GM:=0xe00e38e
abbrev GN:=0x6996d168f3ce68d68c64b2c94484473461c52430c23c1040
abbrev GO:=0xf00f3cf
abbrev GP:=0xb004181
abbrev GQ:=0x400b24e
abbrev GR:=[(zF,8),(GJ,7),(GM,7)]
abbrev GS:=0x21860
abbrev GT:=0x1f01f7df
abbrev GU:=0x1b014581
abbrev GV:=0x400b25e
abbrev GW:=[(Ag,9),(GO,9)]
abbrev GX:=0xcf3cc0
abbrev GY:=0x33cf3cc0
abbrev GZ:=0x330b0480
abbrev G2:=0xc43840
abbrev G3:=0x37df7dc0
abbrev G4:=0x330b4580
abbrev G5:=0x4d43840
abbrev G6:=[(Fy,9),(GY,8),(GX,7),(EZ,6),(yY,6),(DL,6)]
abbrev G7:=0x8e38e2860
abbrev G8:=0xb6db6d
abbrev Ha:=0xb49a4c
abbrev Hb:=0x7fffffffffffff
abbrev Hc:=0xe79e79
abbrev Hd:=62415
abbrev He:=0xd34034d
abbrev Hf:=0x1d74075d
abbrev Hg:=0x19000501
abbrev Hh:=0x474025c
abbrev Hi:=B 3070
abbrev HA:=[(uI,7),(xE,7)]
abbrev HB:=0xf0003cf
abbrev HC:=0x6d4513512489607503681200
abbrev HD:=B 3519
abbrev HE:=0xd00034d
abbrev HF:=0xd00d00d
abbrev HG:=0x6da6986cf6cd6886073c63433020c1380
abbrev HH:=[(uI,7),(xK,7),(GJ,7),(EZ,6),(yW,6),(HE,6),(HF,6)]
abbrev HI:=0x238e38e28a2
abbrev HJ:=B 4071
abbrev HK:=0x15555000
abbrev HL:=0x16016016
abbrev HM:=[(v4,8),(Eg,8),(HK,6),(HL,6),(v3,6),(Em,6),(DG,6),(C0,6)]
abbrev HN:=0x75d01d01d
abbrev HO:=0x8a189e89b8998568147936d23cd0c1
abbrev HP:=0x5d70005d7
abbrev HQ:=0x13000581
abbrev HR:=0x5c4000056
abbrev HS:=0x5d7017017
abbrev HT:=0x3df7d
abbrev HU:=[(wW,8),(zW,8),(vD,7),(DK,7)]
abbrev HV:=0x861820
abbrev HW:=0x555015555
abbrev HX:=0x5d70175d7
abbrev HY:=0x5c4003056
abbrev HZ:=[(Ag,10),(HP,9),(HS,9),(HW,9),(uI,7),(xE,7)]
abbrev IA:=0x8e3861860
abbrev IB:=0x1c00071c7
abbrev IC:=B 4062
abbrev ID:=0x2c00002cb
abbrev IE:=0x34000d00d
abbrev IF:=0x3c000f3cf
abbrev IG:=0x200004181
abbrev IH:=0x1c000b24e
abbrev II:=[(uI,7),(ID,6),(IE,6)]
abbrev IJ:=0x238e2
abbrev IK:=0x6c001b6db
abbrev IL:=0x3cf00f3c0
abbrev IM:=0x7df01f7df
abbrev IN:=0x21b014581
abbrev IP:=0x5c400b25e
abbrev IQ:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev IS:=[(GA,10),(wI,9),(zV,9),(HB,9),(yQ,9)]
abbrev IT:=0x238e38e2
abbrev IU:=[(GA,10),(GO,10),(HN,10),(wI,9)]
abbrev IV:=[(HX,11),(GO,10),(IF,10),(IK,10),(GA,10),(HN,10),(IL,9),(zY,8),(yQ,8),(xE,7)]
abbrev IW:=0x9649238a28a28a1
abbrev IX:=0x3cf00f3cf
abbrev IY:=0x20b004181
abbrev IZ:=0x1c400b24e
abbrev Jz:=0x3cf0003cf
abbrev JA:=0x81f85e85c71b7198167d47936d240d349388407306103101
abbrev JB:=[(Jz,10),(GO,10)]
abbrev JC:=0xe38e00e
abbrev JD:=0xf3cf00f
abbrev JE:=0xb084001
abbrev JF:=0x434b00e
abbrev JG:=[(Eg,9),(JC,8),(yY,7),(HF,7)]
abbrev JH:=0x8a2860
abbrev JI:=0x3cf00f00f
abbrev JJ:=0x85f6d98558147d37923cd0c1
abbrev JK:=0x86085f81e85c71b7196588167d47936d240d34c3093884073464844835025814c0
abbrev JL:=B 3583
abbrev JM:=0x16596016
abbrev JN:=[(yS,7),(JM,7),(yW,6),(yY,6),(DG,6),(C0,6)]
abbrev JO:=0x8a28a2861
abbrev JP:=0x2fbef
abbrev JQ:=0x3fffffffffffff
abbrev JR:=0x1c70071c7
abbrev JS:=0x38e00e380
abbrev JT:=0x81f7db7da85985180c7cb6493876c66856423c1240
abbrev JU:=0x2c000b2cb
abbrev JV:=0x3c000f3c0
abbrev JW:=B 3711
abbrev JX:=B 3455
abbrev JY:=[(Jz,9),(JR,9),(zF,8),(JS,8),(JI,8),(JU,7),(JV,7),(yW,6)]
abbrev JZ:=0x9238e28a2861
abbrev J0:=[(Jz,10),(JI,10)]
abbrev J7:=0x6d83cc2467838027c1840
abbrev J9:=0xe00e380
abbrev Ka:=0x38e000380
abbrev Kb:=0x81f81b7da85985180e7cc6cb6486476866452421c0
abbrev Kc:=[(GO,9),(IL,9),(Jz,9),(zF,8),(JS,8),(xK,6),(J9,6),(Ka,6),(uI,6)]
abbrev Kd:=0x249249228a1861
abbrev Ke:=[(zF,8),(GJ,8),(GM,8),(HB,8),(EZ,7),(uI,6),(HF,6)]
abbrev Kf:=0x238e2861861
abbrev Kg:=0x7df0007df
abbrev Kh:=0x21b000581
abbrev Ki:=0x5c400025e
abbrev Kj:=[(GT,11),(Kg,11)]
abbrev Kk:=0x6db01b6db
abbrev Kl:=0x21b010481
abbrev Km:=0x4c000b25a
abbrev Kn:=[(Kk,11),(IX,11)]
abbrev Ko:=[(Jz,10),(GA,10)]
abbrev Kp:=0x79e01e79e
abbrev Kq:=[(HX,11),(Kp,11)]
abbrev Kr:=0x79e01e780
abbrev Ks:=0x8a18a085f89b89884f84c8098067c46c23c1240
abbrev Kt:=[(IX,11),(Ag,9),(Kr,9),(GA,9),(HN,9),(IK,8),(wI,7)]
abbrev Ku:=0x248e28a28a0
abbrev Kv:=0x5d65914505ce38d58c38b38a4c8207406305304282181100
abbrev Kw:=0x32cb2032
abbrev Kx:=0x32cb2cb2
abbrev Ky:=0x320b04a0
abbrev Kz:=0xc02812
abbrev KA:=[(FX,8),(Kw,7),(Fs,7)]
abbrev KB:=[(CW,10),(De,9),(Kx,9),(Dd,7),(v3,6),(Em,6)]
abbrev KC:=0x9248e1860
abbrev KD:=0x16016596
abbrev KE:=B 2943
abbrev KF:=0x4002016
abbrev KG:=B 2815
abbrev KH:=[(yD,7),(EE,6)]
abbrev KI:=0x36db6db6
abbrev KJ:=0x320b45a0
abbrev KK:=0x4d02816
abbrev KL:=[(Ft,9),(yp,9),(D7,9),(Fy,9),(Kx,9),(FX,8),(C1,7),(DI,7),(xV,7)]
abbrev KM:=0x238e38a1861861
abbrev KN:=0x3cf3cf
abbrev KO:=0x34b24e
abbrev KP:=0x3c03cf3c0
abbrev KQ:=0x3c03cf00f
abbrev KR:=0x200084001
abbrev KS:=0x1c034b00e
abbrev KT:=0xffffffffffff
abbrev KU:=[(wr,7),(uW,6),(IE,6)]
abbrev KV:=0x3c03cf
abbrev KW:=0x1c01c01c7
abbrev KX:=0x38038038e
abbrev KY:=0x3c03c03c0
abbrev KZ:=0x1c71c0
abbrev K0:=0x38e380
abbrev K1:=0x3c03cf3cf
abbrev K2:=0x200084181
abbrev K3:=0x1c034b24e
abbrev K4:=B 3935
abbrev K5:=[(KQ,9),(KV,7),(KW,7),(KX,7),(KY,7),(uI,6),(uW,6),(KZ,6),(K0,6),(ID,6)]
abbrev K6:=0x9249249238e38e1
abbrev K7:=0x6c06db6db
abbrev K8:=0xb80bae02e
abbrev K9:=0xb4002db6d
abbrev La:=0x200024121
abbrev Lb:=0x940009a4c
abbrev Lc:=0xb80b80bae
abbrev Ld:=0x5d44d144e5cd5cc30b3882075064c53021814c0
abbrev Lf:=0x8e18e08d48538124d148f50e44d3cc50b4894c82c72463853033421410c0
abbrev Lg:=[(uT,7),(wx,7),(wW,7),(vD,6)]
abbrev Lh:=0x8e07de44e34c1c62052432c2181040
abbrev Li:=0xb80baeb80
abbrev Lj:=0x8e081f7de5d55d45135114cf50e5cc30b3c94483875465054c33421c0
abbrev Lk:=0x38038e00e
abbrev Ll:=0x38038e380
abbrev Lm:=0x86081f85585280f80c7c97c65423c1240
abbrev Ln:=0xb00b00b2c
abbrev Lo:=0xb80baebae
abbrev Lp:=0x2000a41a0
abbrev Lq:=0x980b0aa0e
abbrev Lr:=0x7ffffffffffffffffffffff
abbrev Ls:=B 3327
abbrev Lu:=[(vq,9),(Li,9),(Fd,8),(Lk,7),(Ll,7),(Ln,7),(wf,6)]
abbrev Lv:=0x248e38e2861
abbrev Lw:=0xe80ebaeba
abbrev Lx:=0x8a059440e288102
abbrev Ly:=[(D7,9),(y4,9),(Kw,7),(DE,7),(yS,7),(yU,6),(v3,6),(Em,6)]
abbrev Lz:=0x9249238e3861
abbrev LA:=0xf7d03d03d
abbrev LB:=0x8e28e18de8db8d98978568147936d23cd0c1
abbrev LC:=0xb2c000b00
abbrev LD:=0xa8002aa80
abbrev LE:=0x2c02cb00
abbrev LF:=[(Ka,7),(LC,7),(LD,6),(wh,6),(J9,6),(LE,6),(EP,6)]
abbrev LG:=0x238e38e38a2
abbrev LH:=[(JS,8),(wi,7),(J9,6),(Ka,6),(EP,6)]
abbrev LI:=0x238e38a1
abbrev LJ:=0x8df75934b3c9388447
abbrev LK:=[(vL,9),(JS,8),(wi,7),(Ka,6)]
abbrev LL:=0x8e2860
abbrev LM:=0xbae000b80
abbrev LN:=[(vn,9),(JS,8),(LM,8),(LE,6)]
abbrev LO:=0x38000e380
abbrev LP:=0x86085f84f84c8098067c23c1240
abbrev LQ:=0x38e00e000
abbrev LR:=[(JS,8),(vU,8),(wi,7),(J9,6),(LE,6),(Ka,6),(EP,6),(LO,6),(LQ,6)]
abbrev LS:=0xfbe03ef80
abbrev LT:=0x23a034580
abbrev LU:=0xd8400aa00
abbrev LV:=[(yW,7),(EZ,7),(zY,7),(uI,6),(xK,6),(EE,6),(DG,6)]
abbrev LW:=[(vF,7),(Gr,7)]
abbrev LX:=0x79e000780
abbrev LY:=B 3581
abbrev LZ:=0xe8003ae80
abbrev L0:=0x37037dc0
abbrev L1:=0x33034580
abbrev L2:=0x4003840
abbrev L3:=0x3ffffffffffff
abbrev L4:=0x3e03ef80
abbrev L9:=0xf3c03c000
abbrev Ma:=B 3579
abbrev Mb:=0x238e3023
abbrev Mc:=0x75c6585d35d25d15d034c4ca4874462851441811c0
abbrev Md:=[(Dh,9),(Mb,8),(Kw,7)]
abbrev Me:=0x22860
abbrev Mf:=0xeba03ae80
abbrev Mg:=0x8e18df75c8db8d98d88978567d36d24503cd3cc2ca2c52842411c0
abbrev Mh:=0x79e01e000
abbrev Mi:=0x8a18a085f81c7da8198988548137d261040f48e48d7086c74063c2381340
abbrev Mj:=0xf3c000f00
abbrev Mk:=B 2559
abbrev Ml:=B 1535
abbrev Mm:=[(GG,10),(wm,10),(LX,9),(LZ,9),(L4,9)]
abbrev Mn:=[(Kr,10),(wm,10),(L9,9),(LZ,9),(L4,9)]
abbrev Mo:=[(Kr,10),(wm,10),(Mf,10),(GG,10),(vn,9),(L4,9),(Mh,8),(Mj,8),(LO,6)]
abbrev Mp:=0x258e38a2861861
abbrev Mq:=0x8df75934b40a3c9388447
abbrev Mr:=[(GG,10),(wm,10)]
abbrev Ms:=B 4077
abbrev Mt:=0x170175c0
abbrev Mu:=[(wI,8),(Mt,8),(EZ,7),(xK,6),(yW,6),(v3,6),(EE,6),(DG,6),(HL,6)]
abbrev Mv:=[(Kr,10),(GG,10)]
abbrev Mw:=[(Mf,10),(wm,10)]
abbrev Mx:=0x69a01a680
abbrev My:=0x85f89b89884f84c7c97c66c43c1240
abbrev Mz:=[(wm,10),(Kr,9),(GG,9),(Mx,7)]
abbrev MA:=0xe80ebae80
abbrev MB:=B 3551
abbrev MC:=0x78001e780
abbrev MD:=0x21a014580
abbrev ME:=0x58400a200
abbrev MF:=[(JS,9),(Mx,9),(MC,9),(Mh,9),(Ka,6)]
abbrev MG:=B 3567
abbrev MH:=0xb2c02c000
abbrev MI:=[(vL,9),(we,9),(Ka,7),(MH,7),(LQ,6)]
abbrev MJ:=0x248e3861
abbrev MK:=0xf00000f3c
abbrev ML:=0xe38000e38
abbrev MM:=0xb2c000b2c
abbrev MN:=0x85d8db81a8d485381274e6cd68c4cb4895082c72464c55034821410c0
abbrev MO:=0xd34000d34
abbrev MP:=0x8e08dc8d188f80e74c68b38a709686305304283182100
abbrev MQ:=0xf3c000f3c
abbrev MR:=0x238000520
abbrev MS:=0xd04000a1c
abbrev MT:=[(MK,9),(ML,9),(MM,9),(MO,8)]
abbrev MU:=0xbae000bae
abbrev MV:=0x89f719287101
abbrev MW:=0xfbe000fbe
abbrev MX:=0x23a0005a0
abbrev MY:=0xd84000a1e
abbrev MZ:=0xfbefbe000
abbrev M0:=B 3575
abbrev M1:=0x8e28a189f75c75b6d98977d68d58148535914d05cf50e54d5cb58a5495084c74454043c3382341
abbrev Na:=0x3c000f3c
abbrev Nb:=[(MM,9),(MO,9),(Na,9),(ML,9),(MK,9)]
abbrev Nc:=0xbef02f
abbrev Nd:=0xa4021
abbrev Nf:=0xb4b00e
abbrev Ng:=0x38038e38e
abbrev Nh:=0xa80aaaa80
abbrev Ni:=0x8df8d78d68558545d37d24d15d050f54e44c50b2c93873c42c22411c0
abbrev Nj:=0xb0002cb00
abbrev Nk:=B 4061
abbrev Nl:=B 4059
abbrev Nn:=B 4055
abbrev No:=[(vq,10),(Lc,10),(K8,10),(Ng,10),(Nh,9)]
abbrev Np:=0x22861861
abbrev Nq:=[(Li,10),(K8,10),(uT,9),(ve,9),(vh,9)]
abbrev Nr:=[(Lc,10),(K8,10),(Ll,9),(uT,9),(LO,7),(Nj,7),(Lk,7),(vh,7),(Nh,7)]
abbrev Ns:=0x249249248a2861
abbrev Nt:=0xec003befb
abbrev Nu:=B 3807
abbrev Nv:=0x2c02cb2c
abbrev Nw:=0x75b6da7596d865469361265168f60e4cb4895082c72464c55034821410c0
abbrev Nx:=0x2d000b6d
abbrev Ny:=0x2d02d02d
abbrev Nz:=0x75c6da6d965861169064f44d64c3ca3876466453443430811c0
abbrev NA:=0xf00f3c0
abbrev NB:=0xb004180
abbrev NC:=0x400b240
abbrev ND:=0x2d02db40
abbrev NE:=0x25025965
abbrev NF:=0x69875030b68a385604200
abbrev NH:=0x2d02db6d
abbrev NI:=0x29024121
abbrev NJ:=0x4009a4c
abbrev NK:=[(wW,8),(Nv,8),(Nx,8),(Ny,8),(ND,8),(NE,8)]
abbrev NL:=0x2e02ebae
abbrev NM:=0x7596d86137515cf44e68d68b509388207605483302181
abbrev NN:=0x2f02fbef
abbrev NO:=0x2b0241a1
abbrev NP:=0x400ba4e
abbrev NQ:=[(GO,10),(wP,10),(NH,10),(NL,10),(wN,9),(HB,8),(Ny,8),(ND,8),(vD,7),(DL,6)]
abbrev NR:=0x9648e38e2861861
abbrev NS:=B 3831
abbrev NT:=B 3951
abbrev NU:=0xdb6d80db6
abbrev NV:=0xd84d00816
abbrev NW:=0xdb6db6036
abbrev NX:=B 3959
abbrev NY:=0xebaebae80
abbrev NZ:=[(wK,9),(zF,9),(vQ,9),(vH,9),(wN,9)]
abbrev Oa:=0xc80cb2
abbrev Ob:=[(zH,9),(Dh,9),(Ab,7),(Oa,7)]
abbrev Oc:=0x8e3861
abbrev Od:=0xdf7037
abbrev Oe:=0xb4021
abbrev Of:=0xd43016
abbrev Og:=0x15540540
abbrev Oh:=0x175d75c0
abbrev Oi:=0x13094580
abbrev Oj:=0x4543040
abbrev Ok:=[(En,8),(Mt,8),(EZ,7),(vW,6),(yY,6),(Em,6),(Og,6),(HK,6),(C0,6)]
abbrev Ol:=[(CG,11),(CW,11),(wP,10),(Dj,10),(D7,10),(Od,10),(zJ,10),(uM,9),(zH,9),(va,9)]
abbrev Om:=0x8e38e28a28a2861
abbrev On:=[(CG,10),(CW,10),(Oh,10),(wP,10),(Dj,10),(DZ,9),(ES,9),(yp,9),(Fd,8),(Er,8)]
abbrev Oo:=0x9248e38e28a28a2
abbrev Op:=B 3999
abbrev Oq:=0x8de7582c6140
abbrev Os:=B 4023
abbrev Ot:=0x8a185d8db6d97588968148538d240e40c40b38a3493081430c1140
abbrev Ou:=0x58400a21e
abbrev Ov:=0x1f7df7df
abbrev Ow:=0x1b094581
abbrev Ox:=0x474b25e
abbrev Oy:=0x1b01b6db
abbrev Oz:=0x1b010481
abbrev OA:=[(wI,8),(v3,6)]
abbrev OB:=0x6db01b6c0
abbrev OC:=0x2cb0002cb
abbrev OD:=0x8a189e89b8998567936d23cd0c1
abbrev OE:=[(Oy,9),(OB,9),(wI,8),(OC,8),(FO,8),(Mx,7),(v3,6)]
abbrev OF:=0x248e28a2861
abbrev OG:=0xaebaeb02b
abbrev OH:=0x8e27de75c6585d55d35d25d15d034c54a4c94874462851442431811c0
abbrev OI:=0x9809a6
abbrev OJ:=[(Ft,9),(vH,8),(OI,7),(Oa,7),(JM,7),(Fb,7),(Kw,7),(EF,6)]
abbrev OK:=0x9238e38e38a1
abbrev OL:=0x6db01b
abbrev OM:=B 4086
abbrev ON:=0xb0002cb
abbrev OO:=0xb00b2cb
abbrev OP:=0xb000081
abbrev OQ:=0xb2cb00b
abbrev OR:=0x2c02cb00b
abbrev OT:=0x85f8558547d379254f7ce3cd48c483782301
abbrev OU:=0x2cb2c000b
abbrev OV:=0x6c06db01b
abbrev OW:=0x85f7de85c71b7d65957906cd54c103
abbrev OX:=[(OV,9),(OU,7),(FO,7),(yU,6)]
abbrev OY:=0x9238e1
abbrev OZ:=0x7596d85cf50c34b3093884475c64c54835025c1
abbrev O7:=0xbae02ebae
abbrev Pa:=0x22a0241a0
abbrev Pb:=0x98400aa0e
abbrev Pc:=0x81f85d8dc71b7198588167d47536d238d40c30b3493884071441031010c0
abbrev Pd:=0x38e00e38e
abbrev Pe:=0x2a000aaa
abbrev Pf:=[(wm,10),(vq,9),(MU,9),(Pd,9),(GM,7),(vF,6),(Pe,6)]
abbrev Pg:=0x24923861860
abbrev Ph:=[(MU,10),(NL,10)]
abbrev Pi:=[(vq,10),(MU,10)]
abbrev Pj:=[(NL,10),(MU,10)]
abbrev Pk:=[(wm,10),(vq,9),(MU,9),(GM,7),(vF,6)]
abbrev Pl:=0x248e1860
abbrev Pm:=0xbaebaeb80
abbrev Pn:=0xe80eba03a
abbrev Po:=[(y4,9),(Dh,7),(Fb,7),(Kw,7),(DE,7)]
abbrev Pp:=0x228a28a0
abbrev Pq:=[(wW,7),(GJ,7),(NE,7),(Nv,7),(Ny,7),(HE,6),(HF,6),(DL,6),(LE,6)]
abbrev Pr:=0x228a28a1861861
abbrev Ps:=[(zW,7),(zY,7),(NE,7),(ED,7),(Dd,7),(DI,7),(DE,7),(DJ,7)]
abbrev Pt:=0x861861861861
abbrev Pu:=0xb6d02db40
abbrev Pv:=0xf7d03df7d
abbrev Pw:=0x239034521
abbrev Px:=0xd44009a5c
abbrev Py:=[(LA,10),(NH,9),(DM,9),(GA,9),(HN,9),(K9,9),(Pu,9),(FJ,9),(MQ,9),(GG,9)]
abbrev Pz:=0x8a28a28a28a28a1
abbrev PA:=0xe00038e
abbrev PB:=0xf3c000f
abbrev PC:=0x3cf3c000f
abbrev PD:=0x20b080001
abbrev PE:=0x1c434000e
abbrev PF:=0x3cf3c03cf
abbrev PG:=0x20b080181
abbrev PH:=0x1c434024e
abbrev PI:=[(Jz,9),(PC,8),(xL,7)]
abbrev PJ:=0x9e79e79e7
abbrev PK:=0x9c4943846
abbrev PL:=0xfffffffffffffffffffffffffffffffffff
abbrev PM:=0xac002baeb
abbrev PN:=0x34d00034d
abbrev PO:=0xbef02fbef
abbrev PP:=0x22b0241a1
abbrev PQ:=0x9c400ba4e
abbrev PS:=[(wP,10),(NL,10),(Jz,10),(PM,10),(wm,10),(PN,9),(MM,9),(IL,9),(K9,9),(vF,7)]
abbrev PT:=0x9638e38e28a28a2
abbrev PU:=0x6c06c06db
abbrev PV:=0x7df7c07df
abbrev PW:=0x21b080581
abbrev PX:=0x5c474025e
abbrev PY:=0x3fffffffffffffffffffffffffffffffffffff
abbrev PZ:=[(PF,10),(GA,9),(yF,8),(PU,8)]
abbrev P1:=0xbefbef02f
abbrev P2:=0x22b0a4021
abbrev P3:=0x9c4b4b00e
abbrev P4:=[(wr,7),(Eg,7)]
abbrev P5:=0x8157cf4ce783482301
abbrev P6:=[(OU,7),(yV,6)]
abbrev P7:=0x3cf3cf000
abbrev P8:=0x34d00d00d
abbrev P9:=0x3cf3cf00f
abbrev Qa:=0x20b084001
abbrev Qb:=0x1c434b00e
abbrev Qc:=[(JD,9),(KQ,9),(JI,9),(PC,9),(P7,8),(OR,7),(P8,7),(yV,6),(HF,6)]
abbrev Qd:=0x249238e2861861
abbrev Qe:=0x2fbef02f
abbrev Qf:=0x2b0a4021
abbrev Qg:=0x4b4b00e
abbrev Qh:=[(Eb,10),(JD,10)]
abbrev Qi:=0x9e79e7027
abbrev Qj:=0x9c4943006
abbrev Qk:=0xac0aeb02b
abbrev Ql:=0xbaebae000
abbrev Qm:=0x8e08dd8dc85b8598588167555546d37d27517506cf6cd6cc5c45424413c0
abbrev Qn:=0x38e38e00e
abbrev Qo:=0xb6d02d000
abbrev Qp:=0xb6d02d02d
abbrev Qq:=0xb6db6d000
abbrev Qr:=0xf3c03cf
abbrev Qs:=0xb080181
abbrev Qt:=0x434024e
abbrev Qu:=[(xL,8),(He,8)]
abbrev Qv:=0xbae02e02e
abbrev Qw:=[(JI,10),(Qk,10),(Ql,10),(Fb,9),(KQ,9)]
abbrev Qx:=0x238e28a2
abbrev Qy:=[(wz,11),(Qn,10),(wK,9),(Ei,9),(Qo,9)]
abbrev Qz:=[(wz,11),(JD,10),(Eb,10),(P7,10),(Qp,10),(Ql,10),(KQ,9),(Qq,9),(Qv,9),(JC,8)]
abbrev QA:=0x9238e38a28a28a1
abbrev QB:=0x3c03c03cf
abbrev QC:=[(Jz,10),(QB,10)]
abbrev QD:=0xbaebae02e
abbrev QE:=0x8df8de7597585d244f3ce4493c83873464c5543502481140
abbrev QF:=[(Qi,11),(OG,11)]
abbrev QG:=[(JD,10),(JI,10)]
abbrev QH:=[(QD,11),(OG,11)]
abbrev QI:=0x6d98d77d58148537923cd0c1
abbrev QJ:=[(vW,6),(ON,6),(HE,6),(PB,6)]
abbrev QK:=0x2ebae02e
abbrev QL:=0x2aa8002a
abbrev QM:=[(QK,9),(DZ,8),(wK,8),(Ny,8),(Mb,7),(Dm,6),(QL,6)]
abbrev QN:=0x249238a28a1
abbrev QO:=0xbef02f02f
abbrev QP:=[(Qe,11),(QO,11)]
abbrev QQ:=0x1c01c7007
abbrev QR:=0x2c02c000b
abbrev QS:=[(KQ,9),(PC,9),(wr,7),(yW,6),(HF,6),(QR,6),(IE,6)]
abbrev QT:=0x24924923861
abbrev QU:=0x38e38e000
abbrev QV:=[(JD,8),(PC,8),(P8,7),(QU,7),(yY,6),(LQ,6)]
abbrev QW:=0x8e38a2861
abbrev QX:=0x2db6d02d
abbrev QY:=0x29024021
abbrev QZ:=0x4b4900c
abbrev Q0:=0x9e7027027
abbrev Q1:=0xbaeb8002e
abbrev Q2:=0xa69029029
abbrev Q3:=[(P9,10),(Ql,9),(QX,8),(Q0,8),(Qk,8),(Q1,8),(DZ,7),(Mb,7),(Fb,7),(Q2,7)]
abbrev Q4:=0x9249248e38e38a1
abbrev Q5:=[(vH,8),(uI,7),(vD,7),(wK,7),(Ab,6),(xK,6)]
abbrev Q6:=0x8e38a28a1
abbrev Q7:=[(wP,10),(DM,10)]
abbrev Q8:=[(wP,10),(Ft,10)]
abbrev Q9:=[(wP,10),(Ag,10)]
abbrev Ra:=0x270009e7
abbrev Rb:=[(DM,9),(Ft,9),(vQ,8),(CY,8),(zF,8),(Ra,7),(DJ,7),(vF,6),(DK,6),(yW,6)]
abbrev Rc:=0x9249238e28a2861
abbrev Rd:=0x79e79e000
abbrev Re:=0xdc4f4ba5e
abbrev Rf:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Rg:=[(Ft,10),(CW,10),(GA,10),(GG,10),(GT,10),(G3,10),(Hc,9),(Hf,9)]
abbrev Rh:=0x965924924924
abbrev Ri:=[(IM,12),(Dn,11),(KI,11),(K7,11),(Lw,11),(LA,11),(LS,11),(CW,10),(DM,10),(Ag,9),(yF,9),(Fy,9),(GA,9),(vx,9),(MA,9),(GG,9),(CY,8),(DT,8)]
abbrev Rj:=0x820820820820820820820820820
abbrev Rk:=0x9a69659659659649238e38e38e2
abbrev Rl:=B 3823
abbrev Rm:=[(Kk,11),(OG,11),(Kr,10),(Jz,10),(HN,10),(wN,9),(Oy,9),(OB,9)]
abbrev Rn:=0x9659649248e3
abbrev Ro:=[(KI,11),(FQ,11),(Pm,11),(Pn,10),(DZ,9),(Dh,9),(Pv,12),(PF,10),(y4,9),(MA,9)]
abbrev Rp:=0x9659229659238e3
abbrev Rq:=[(wz,11),(DM,10),(IF,10),(IK,10),(Lc,10),(uM,9),(zH,9),(PV,11),(Et,10)]
abbrev Rr:=0x248e5964924923
abbrev Rs:=[(P1,12),(Pv,12),(Gm,11),(IX,11),(O7,11),(wm,10),(y4,9),(NH,9),(De,9),(Fy,9),(Jz,9),(HN,9),(Rd,9),(Pu,9),(FJ,9),(MA,9),(MQ,9),(Fd,8),(FX,8)]
abbrev Rt:=0x20820820820820820820820820820
abbrev Ru:=0x269a59659659659659659238e38a2
lemma Rv:((((((((k8 uI 16769 12358 uK)&&(k8 uM uO uQ uR))&&((k8 uW uX uY uZ)&&(k8 va vb vc vd)))&&((k8 vq vr vs vt)&&(k8 vz vA vB vC)))&&((k8 vD vE 6212 uK)&&(k8 vH vJ vK uR)))&&(((((k8 vQ vS 14406 vT)&&(k8 vW vY vZ uK))&&((k8 v4 wc wd vT)&&(k8 wf wg 35340 uK)))&&((k8 wi wk wl vT)&&(k8 wm wn wo wp)))&&((k8 wr uX wt wu)&&(k8 wz wA wB wC))))&&(((((k8 wI wJ 12370 uR)&&(k8 wP wQ wR wS))&&((k8 wW vE 39500 uR)&&(k8 xL xM xN vT)))&&((k8 xR xS xT uR)&&(k8 xY ym yn uR)))&&((k8 yp yq yr wp)&&(k8 yw yx yy wS))))&&(((((k8 yz yA 10262 uR)&&(k8 yF yG yH wp))&&((k8 y4 zA zB wS)&&(k8 zJ zK zL zM)))&&((k8 zV 83329 12374 vT)&&(k8 zW zX 6228 uR)))&&((k8 Ag Ah Ai wS)&&(k8 An Ao Ap vC))))=AC:=by decide +kernel
lemma Rw:((((((((k8 Cw Cx CE uR)&&(k8 CG CH CI wS))&&((k8 CM CN CO CP)&&(k8 C1 Da Dc vd)))&&((k8 De Df 14418 vt)&&(k8 Dj Dk Dl wS)))&&((k8 Dn Dx Dz CP)&&(k8 DM DN DO vt)))&&(((((k8 DV DN DW vC)&&(k8 Eb Ec Ed wp))&&((k8 En Eo Ep uR)&&(k8 Et Eu Ev vC)))&&((k8 EP wk EQ uZ)&&(k8 EV EW EX wp)))&&((k8 Fj Fk Fl vC)&&(k8 Ft Fu Fv vt))))&&(((((k8 FA FB FC FD)&&(k8 FQ FR FT FU))&&((k8 CW F2 Dz wS)&&(k8 Gd Gf Gg Gh)))&&((k8 Gj Gl EQ wu)&&(k8 Gm Gn Go FU)))&&((k8 GO GP GQ wS)&&(k8 GT GU GV vC))))&&(((((k8 GY GZ G2 wS)&&(k8 G3 G4 G5 CP))&&((k8 G8 vE Ha Hb)&&(k8 Hd 16769 45646 vd)))&&((k8 Hf Hg Hh vt)&&(k8 HP HQ HR wS)))&&((k8 HT zX 39516 zM)&&(k8 HX Ah HY CP))))=AC:=by decide +kernel
lemma Rx:((((((((k8 IF IG IH Hb)&&(k8 IM IN IP IQ))&&((k8 IX IY IZ FU)&&(k8 JD JE JF vt)))&&((k8 JP vS 47694 JQ)&&(k8 Kg Kh Ki CP)))&&((k8 Kk Kl Km CP)&&(k8 Kx Ky Kz JQ)))&&(((((k8 KD Gf KF uR)&&(k8 KI KJ KK CP))&&((k8 KN uO KO Hb)&&(k8 KQ KR KS KT)))&&((k8 K1 K2 K3 wC)&&(k8 K9 La Lb vt)))&&((k8 Lo Lp Lq Lr)&&(k8 LS LT LU CP))))&&(((((k8 L0 L1 L2 L3)&&(k8 Kr MD ME wS))&&((k8 MQ MR MS wS)&&(k8 MW MX MY CP)))&&((k8 Nc Nd Nf L3)&&(k8 NA NB NC vT)))&&((k8 NH NI NJ wp)&&(k8 NN NO NP vC))))&&(((((k8 NU yq NV FU)&&(k8 Od Oe Of JQ))&&((k8 Oh Oi Oj wS)&&(k8 Kp MD Ou CP)))&&((k8 Ov Ow Ox IQ)&&(k8 Oy Oz 45658 wp)))&&((k8 OO OP 45642 uR)&&(k8 O7 Pa Pb CP))))=AC:=by decide +kernel
lemma Ry:((((((k8 Pv Pw Px FD)&&(k8 PC PD PE vt))&&(k8 PF PG PH FU))&&(((k8 PJ Fk PK PL)&&(k8 PO PP PQ IQ))&&(k8 PV PW PX PY)))&&(((k8 P1 P2 P3 PY)&&(k8 P9 Qa Qb Lr))&&(k8 Qe Qf Qg CP)))&&((((k8 Qi Ec Qj FU)&&(k8 Qr Qs Qt wS))&&(k8 QX QY QZ wS))&&(k8 c7 h5 Re Rf)))=AC:=by decide +kernel
lemma Rz:((((((((a9 uI 0 0 6 aS)&&(a9 uM 2080 2145 8 uS))&&((a9 uW 0 0 5 aS)&&(a9 va 32 34 8 [(uW,6)])))&&((a9 uM vl vm 8 vk)&&(a9 vq vv vw 10 vu)))&&((a9 vz 32 32 11 [(vx,11)])&&(a9 vD 0 0 6 aS)))&&(((((a9 vH 32 33 8 [(vF,7)])&&(a9 vQ 32 33 8 [(vD,7)]))&&((a9 vW 0 0 5 aS)&&(a9 v4 32 34 8 [(v3,6)])))&&((a9 wf 0 0 5 aS)&&(a9 wi 32 34 8 [(wh,6)])))&&((a9 wm vv vw 10 wq)&&(a9 wr 32 34 8 [(uW,6)]))))&&(((((a9 wz vl wE 11 wD)&&(a9 wI 32 34 8 [(v3,6)]))&&((a9 vH 32 34 8 [(wM,6)])&&(a9 wP wU wV 10 wT)))&&((a9 wW 32 33 8 [(vD,7)])&&(a9 uM 32 34 8 [(uW,6)])))&&((a9 vq vv vw 10 xD)&&(a9 wI 32 33 8 [(xE,7)]))))&&(((((a9 xL 2080 2145 8 xO)&&(a9 xR 32 33 8 [(uL,7)]))&&((a9 wW 32 32 7 [(vD,7)])&&(a9 xY 32 33 7 [(xX,6)])))&&((a9 yp wU yv 10 yu)&&(a9 yw 32 32 9 [(uM,9)])))&&((a9 xR 32 32 7 [(uL,7)])&&(a9 xL 32 32 7 [(uL,7)]))))=AC:=by decide +kernel
lemma RA:((((((((a9 yz 32 32 7 [(vF,7)])&&(a9 wI 32 32 7 [(xE,7)]))&&((a9 yF wU yJ 9 yI)&&(a9 xL 2080 2209 8 yP)))&&((a9 xL 32 32 7 [(xK,7)])&&(a9 uI 0 0 5 aS)))&&((a9 y4 32 32 9 [(va,9)])&&(a9 y4 32 32 9 [(yQ,9)])))&&(((((a9 y4 zD zE 9 zC)&&(a9 vQ 32 33 8 [(uI,7)]))&&((a9 zJ vv zO 9 zN)&&(a9 uM 32 33 8 [(uI,7)])))&&((a9 xL vl zU 8 zT)&&(a9 zV 32 32 7 [(uI,7)])))&&((a9 zW 32 32 7 [(vD,7)])&&(a9 vD 0 0 5 aS))))&&(((((a9 vQ vv vw 7 Ad)&&(a9 Ag Al Am 9 Aj))&&((a9 An 32 33 11 [(yw,10)])&&(a9 An wU yv 11 Aq)))&&((a9 An vv A0 11 Ar)&&(a9 An vv B7 11 A3)))&&((a9 An B9 Cb 11 B8)&&(a9 Cw 32 32 7 [(Ab,7)]))))&&(((((a9 CG vv CK 9 CJ)&&(a9 CM 32 32 10 [(CG,10)]))&&((a9 uM 32 34 8 [(uI,6)])&&(a9 uM 32 33 7 [(uI,6)])))&&((a9 CG 32 32 9 [(vQ,9)])&&(a9 CG 32 32 9 [(uM,9)])))&&((a9 CG wU CV 9 CU)&&(a9 wI 32 32 6 [(xE,6)]))))=AC:=by decide +kernel
lemma RB:((((((((a9 C1 32 32 6 [(C0,6)])&&(a9 De vv CK 8 Dg))&&((a9 Dj 32 32 8 [(Dh,8)])&&(a9 Dn Al DB 10 DA)))&&((a9 zW 32 33 8 [(vD,7)])&&(a9 zW 32 34 8 [(vD,6)])))&&((a9 C1 32 33 8 [(C0,7)])&&(a9 zW 32 32 6 [(vD,6)])))&&(((((a9 DM 32 32 9 [(zW,9)])&&(a9 DM 32 32 9 [(zY,9)]))&&((a9 DM 32 32 9 [(DE,9)])&&(a9 DM DQ DR 9 DP)))&&((a9 wW 32 32 6 [(vD,6)])&&(a9 DV wU DY 10 DX)))&&((a9 Eb 32 32 9 [(DZ,9)])&&(a9 wI 32 33 7 [(v3,6)]))))&&(((((a9 Eb vv zO 9 Ek)&&(a9 En 32 33 7 [(Em,6)]))&&((a9 yF 32 32 8 [(Er,8)])&&(a9 Et 32 33 10 [(DZ,9)])))&&((a9 Et 32 32 10 [(D7,10)])&&(a9 Et 32 32 10 [(Eb,10)])))&&((a9 Et 32 33 10 [(Dh,9)])&&(a9 Et vv Ez 10 Ey))))&&(((((a9 Et DQ EB 10 EA)&&(a9 DM EH EI 9 EG))&&((a9 DM zD EK 9 EJ)&&(a9 vH 2080 2145 8 EM)))&&((a9 wP vv EO 9 EN)&&(a9 EP 0 0 5 aS)))&&((a9 vH vl vm 8 ER)&&(a9 wP 32 32 9 [(wN,9)]))))=AC:=by decide +kernel
lemma RC:((((((((a9 EV vv zO 9 EY)&&(a9 wP EH E2 9 E1))&&((a9 CG DQ Fh 9 Fg)&&(a9 Fj 32 33 11 [(Eb,10)])))&&((a9 Fj 32 33 11 [(wP,10)])&&(a9 Fj vv Fo 11 Fn)))&&((a9 Fj vv B7 11 Fp)&&(a9 Fj B9 Fr 11 Fq)))&&(((((a9 Ft wU Fx 8 Fw)&&(a9 FA 32 32 12 [(An,12)]))&&((a9 FA 32 33 12 [(CM,11)])&&(a9 FA B9 FG 12 FE)))&&((a9 FA 32 32 12 [(Fj,12)])&&(a9 FA B9 FI 12 FH)))&&((a9 FQ vl wE 11 FV)&&(a9 vQ vl zU 8 FW))))&&(((((a9 CW vv Gb 10 Ga)&&(a9 Gd 0 0 5 aS))&&((a9 Gj 32 33 7 [(Gi,6)])&&(a9 Gm EH Gq 11 Gp)))&&((a9 Ft wU Gw 9 Gv)&&(a9 y4 wU Gz 9 Gy)))&&((a9 zV 32 33 8 [(uI,7)])&&(a9 zV 32 34 8 [(uI,6)]))))&&(((((a9 Ag 32 32 9 [(zV,9)])&&(a9 Ag 32 32 9 [(zF,9)]))&&((a9 Ag 32 32 9 [(yQ,9)])&&(a9 Ag Al GF 9 GE)))&&((a9 xL 32 32 6 [(xK,6)])&&(a9 Ag vv CK 8 GI)))&&((a9 Cw 32 32 6 [(Ab,6)])&&(a9 GO vl GS 8 GR))))=AC:=by decide +kernel
lemma RD:((((((((a9 GT 2080 2080 9 GW)&&(a9 GY 32 32 7 [(GX,7)]))&&((a9 G3 Al G7 9 G6)&&(a9 G8 32 32 8 [(wW,8)])))&&((a9 Hd 32 32 7 [(uI,7)])&&(a9 Hf 32 32 8 [(He,8)])))&&((a9 GT 32 32 10 [(Ag,10)])&&(a9 zV 2080 2145 8 HA)))&&(((((a9 Hd 32 33 8 [(uI,7)])&&(a9 GO 32 32 9 [(Hd,9)]))&&((a9 GO 32 32 9 [(zF,9)])&&(a9 GO DQ HI 9 HH)))&&((a9 v4 32 33 7 [(v3,6)])&&(a9 y4 32 32 9 [(Eg,9)])))&&((a9 y4 32 32 9 [(v4,9)])&&(a9 y4 zD zE 9 HM))))&&(((((a9 HP 32 32 8 [(yB,8)])&&(a9 Hf 32 32 8 [(yD,8)]))&&((a9 HT vv HV 8 HU)&&(a9 HX Al IA 10 HZ)))&&((a9 IF 32 32 9 [(Hd,9)])&&(a9 IF 32 32 9 [(IB,9)])))&&((a9 IF vl IJ 9 II)&&(a9 IM 32 33 12 [(GT,11)]))))&&(((((a9 IM wU IT 12 IS)&&(a9 IM vv Ez 12 IU))&&((a9 IM B9 IW 12 IV)&&(a9 IX 32 32 10 [(IF,10)])))&&((a9 IX 32 32 10 [(Jz,10)])&&(a9 IX 2080 2080 10 JB)))&&((a9 JD vv JH 9 JG)&&(a9 IX 32 32 10 [(JI,10)]))))=AC:=by decide +kernel
lemma RE:((((((((a9 y4 Al JO 8 JN)&&(a9 JP 32 32 8 [(vQ,8)]))&&((a9 uM 32 32 6 [(uI,6)])&&(a9 JD 32 32 7 [(Eg,7)])))&&((a9 wr 32 32 6 [(uW,6)])&&(a9 Hd 32 32 6 [(uI,6)])))&&((a9 IX zD JZ 10 JY)&&(a9 JD 32 32 9 [(Eg,9)])))&&(((((a9 IX 2080 2080 10 J0)&&(a9 IX EH Kd 10 Kc))&&((a9 IM 32 32 11 [(IX,11)])&&(a9 GO DQ Kf 9 Ke)))&&((a9 GT 32 32 10 [(GO,10)])&&(a9 Kg 32 32 10 [(Jz,10)])))&&((a9 IM 2080 2080 11 Kj)&&(a9 Kk 32 32 10 [(IK,10)]))))&&(((((a9 IM 2080 2080 11 Kn)&&(a9 IM 2080 2145 11 Ko))&&((a9 HX 32 32 10 [(Ag,10)])&&(a9 IM 2080 2080 11 Kq)))&&((a9 IF 32 33 7 [(uI,6)])&&(a9 IM DQ Ku 11 Kt)))&&((a9 Kx vl GS 8 KA)&&(a9 Dn Al KC 10 KB))))&&(((((a9 Ft 32 32 9 [(vH,9)])&&(a9 KD 32 34 8 [(Gd,6)]))&&((a9 yF 2080 2209 8 KH)&&(a9 KI 32 32 10 [(Fy,10)])))&&((a9 KI 32 33 10 [(KD,9)])&&(a9 KI 32 32 10 [(Ft,10)])))&&((a9 KI 32 33 10 [(FX,9)])&&(a9 KI EH KM 10 KL))))=AC:=by decide +kernel
lemma RF:((((((((a9 KN 32 32 9 [(uM,9)])&&(a9 Hd 32 34 8 [(uI,6)]))&&((a9 KQ vl zU 8 KU)&&(a9 K1 32 32 10 [(KN,10)])))&&((a9 K1 32 33 10 [(Hd,9)])&&(a9 K1 32 32 10 [(KP,10)])))&&((a9 K1 32 32 10 [(IF,10)])&&(a9 K1 32 33 10 [(uM,9)])))&&(((((a9 K1 B9 K6 10 K5)&&(a9 K9 32 32 9 [(wx,9)]))&&((a9 K9 vv Gb 8 Lg)&&(a9 Lo 32 32 10 [(K8,10)])))&&((a9 Lo 32 32 10 [(vq,10)])&&(a9 Lo 32 32 10 [(Lc,10)])))&&((a9 Lo 32 33 10 [(Fd,9)])&&(a9 Lo DQ Lv 10 Lu))))&&(((((a9 v4 32 34 8 [(yU,6)])&&(a9 Et 32 32 10 [(y4,10)]))&&((a9 Et 32 33 10 [(v4,9)])&&(a9 Et zD Lz 10 Ly)))&&((a9 wm DQ LG 9 LF)&&(a9 wi 32 32 6 [(EP,6)])))&&((a9 wm 32 32 9 [(JS,9)])&&(a9 wm 32 32 9 [(vL,9)]))))&&(((((a9 wm wU LI 9 LH)&&(a9 wm vv LL 9 LK))&&((a9 wm vv zO 9 LN)&&(a9 wm 32 32 9 [(vn,9)])))&&((a9 wm EH E2 9 LR)&&(a9 LS 32 32 10 [(wm,10)])))&&((a9 Ag 32 32 9 [(zY,9)])&&(a9 Ag DQ HI 9 LV))))=AC:=by decide +kernel
lemma RG:((((((((a9 LS 32 32 10 [(Kr,10)])&&(a9 yz 2080 2145 8 LW))&&((a9 vH 32 33 7 [(vF,6)])&&(a9 L0 32 32 8 [(wN,8)])))&&((a9 Dj vl Me 9 Md)&&(a9 LS 32 33 11 [(Kr,10)])))&&((a9 LS 32 33 11 [(GG,10)])&&(a9 LS wU Fx 11 Mm)))&&(((((a9 LS wU Fx 11 Mn)&&(a9 LS EH Mp 11 Mo))&&((a9 LS 2080 2080 10 Mr)&&(a9 C1 32 32 7 [(C0,7)])))&&((a9 Ag 32 32 9 [(wI,9)])&&(a9 Ag EH E2 9 Mu)))&&((a9 LS 2080 2080 10 Mv)&&(a9 Dj 32 32 9 [(Dh,9)]))))&&(((((a9 LS 2080 2080 10 Mw)&&(a9 LS vv zO 10 Mz))&&((a9 Kr wU wV 10 MF)&&(a9 wm wU MJ 10 MI)))&&((a9 MQ vv Gb 10 MT)&&(a9 MW 32 32 11 [(MU,11)])))&&((a9 MQ wU yJ 10 Nb)&&(a9 Nc 32 32 9 [(DZ,9)]))))&&(((((a9 va 32 32 6 [(uW,6)])&&(a9 Lo 32 33 11 [(vq,10)]))&&((a9 Lo 32 33 11 [(Li,10)])&&(a9 Lo wU Np 11 No)))&&((a9 Lo wU Fx 11 Nq)&&(a9 Lo EH Ns 11 Nr)))&&((a9 NA 32 32 7 [(EZ,7)])&&(a9 NH Al Am 9 NK))))=AC:=by decide +kernel
lemma RH:((((((((a9 NN B9 NR 11 NQ)&&(a9 Fj 32 32 11 [(CG,11)]))&&((a9 NU 32 32 11 [(yp,11)])&&(a9 wP wU yJ 10 NZ)))&&((a9 CW vv Oc 10 Ob)&&(a9 Od 32 32 9 [(DZ,9)])))&&((a9 zJ 32 32 9 [(zH,9)])&&(a9 xL 32 33 8 [(xK,7)])))&&(((((a9 xL 32 33 8 [(uL,7)])&&(a9 Oh 32 32 9 [(zQ,9)]))&&((a9 Oh EH E2 9 Ok)&&(a9 FA B9 Om 12 Ol)))&&((a9 FA B9 Oo 12 On)&&(a9 Kp 32 32 11 [(Kr,11)])))&&((a9 Ov 32 32 12 [(An,12)])&&(a9 Oy 2080 2208 8 OA))))&&(((((a9 Kk DQ OF 10 OE)&&(a9 KI zD OK 10 OJ))&&((a9 OO 32 34 8 [(ON,6)])&&(a9 v4 32 32 6 [(yU,6)])))&&((a9 FQ 32 33 10 [(OL,9)])&&(a9 FQ 32 33 10 [(OQ,9)])))&&((a9 FQ 32 33 10 [(OR,9)])&&(a9 FQ 32 33 10 [(v4,9)]))))&&(((((a9 FQ 32 33 10 [(OU,9)])&&(a9 FQ vv OY 10 OX))&&((a9 O7 32 32 10 [(NL,10)])&&(a9 O7 32 32 10 [(wm,10)])))&&((a9 EV 32 32 9 [(wN,9)])&&(a9 O7 32 32 10 [(vq,10)])))&&((a9 O7 DQ Pg 10 Pf)&&(a9 O7 2080 2080 10 Ph))))=AC:=by decide +kernel
lemma RI:((((((((a9 O7 2080 2080 10 Pi)&&(a9 O7 2080 2080 10 Pj))&&((a9 O7 wU Pl 10 Pk)&&(a9 Et wU Pp 9 Po)))&&((a9 NH EH Pr 8 Pq)&&(a9 DM zD Pt 8 Ps)))&&((a9 Pv B9 Pz 11 Py)&&(a9 wf 0 0 4 aS)))&&(((((a9 xY 32 32 5 [(PA,5)])&&(a9 PC 32 33 7 [(PB,6)]))&&((a9 PF vl Me 9 PI)&&(a9 PJ 32 32 12 [(Fj,12)])))&&((a9 PO B9 PT 12 PS)&&(a9 yF 32 32 7 [(xL,7)])))&&((a9 PV vv JH 10 PZ)&&(a9 P1 32 32 11 [(wz,11)]))))&&(((((a9 JD 2080 2145 8 P4)&&(a9 PC 2080 2209 8 P6))&&((a9 P9 32 33 10 [(wr,9)])&&(a9 P9 32 32 10 [(JD,10)])))&&((a9 P9 32 33 10 [(OU,9)])&&(a9 P9 EH Qd 10 Qc)))&&((a9 P1 32 32 11 [(P9,11)])&&(a9 Qe 2080 2080 10 Qh))))&&(((((a9 Qi 32 32 10 [(Eb,10)])&&(a9 Qr 2080 2080 8 Qu))&&((a9 P1 32 33 12 [(Qe,11)])&&(a9 P1 32 33 12 [(Qi,11)])))&&((a9 P1 wU Qx 12 Qw)&&(a9 P1 wU LI 12 Qy)))&&((a9 P1 B9 QA 12 Qz)&&(a9 PF 2080 2080 10 QC))))=AC:=by decide +kernel
lemma RJ:(((((((a9 P1 32 32 11 [(QD,11)])&&((a9 P1 2080 2080 11 QF)&&(a9 P9 2080 2080 10 QG)))&&((a9 PF 32 32 10 [(Jz,10)])&&(a9 P1 2080 2080 11 QH)))&&((a9 Qr vv B7 8 QJ)&&(a9 Qe DQ QN 10 QM)))&&(((((a9 P1 2080 2080 11 QP)&&(a9 PC 32 33 8 [(OU,7)]))&&((a9 P9 32 33 10 [(Eg,9)])&&(a9 P9 32 33 10 [(QQ,9)])))&&((a9 P9 DQ QT 10 QS)&&(a9 P9 Al QW 9 QV)))&&((a9 QX 32 32 7 [(Ny,7)])&&(a9 P1 B9 Q4 11 Q3))))&&(((((a9 Gm 32 32 10 [(Ag,10)])&&(a9 wP 32 32 9 [(vQ,9)]))&&((a9 wP 32 32 9 [(zF,9)])&&(a9 wP Al Q6 9 Q5)))&&((a9 Gm 2080 2080 10 Q7)&&(a9 Gm 32 32 10 [(wP,10)])))&&((a9 Gm 2080 2080 10 Q8)&&(a9 Gm 2080 2080 10 Q9))))&&(((((a9 Gm 32 32 10 [(DM,10)])&&(a9 Gm B9 Rc 10 Rb))&&((a9 c7 zD Rh 14 Rg)&&(a9 c7 Rj Rk 14 Ri)))&&((a9 c7 zD Rn 14 Rm)&&(a9 c7 B9 Rp 14 Ro)))&&((a9 c7 EH Rr 14 Rq)&&(a9 c7 Rt Ru 14 Rs))))=AC:=by decide +kernel
lemma RK:((((((((Z (a3 0x51350e4cd48c207081) uL uI uJ uJ)&&(aA uN uJ))&&((Z (a3 uV) uT uM uU uN)&&(Z (a3 0x8e18df8d68548137d240d38c34b3094083874c51444835825010c0) ve va uU uN)))&&((Z (a3 0x512302341380) uW uW vf uJ)&&(aA vg vf)))&&((Z (a3 vi) vh va uU vg)&&(Z (a3 0x387182301) uI uI vj uJ)))&&(((((Z (a3 0x51350e4cd48c388207306302181) uL uI vj uJ)&&(Z (a3 0x4ce482301) uW uW vj uJ))&&((Z (a3 vp) vn uM vo vj)&&(aA uU vo)))&&((Z (a3 vy) vx vq uU uU)&&(Z (a3 0x44e34c30b3882071c6185302181040) vF vD vG uJ)))&&((aA vI vG)&&(Z (a3 vN) vL vH vM vI))))&&(((((Z (a3 0x30b385200) vD vD vO uJ)&&(aA vR vO))&&((Z (a3 vV) vU vQ vM vR)&&(Z (a3 0x71a69961469369261048d68c688507206684501200) v3 vW vj vX)))&&((aA v5 vj)&&(Z (a3 0x85d8dc71b8587d67536d24d145048f58d3cc48b5894c72c42411c0) we v4 vM v5)))&&((Z (a3 0x8e081f7d18cf44e38d38b8093882077c53431c2) wh wf vX vO)&&(aA wj vX))))&&(((((Z (a3 0x8e081f65174e68d34b448387) wi wi vM wj)&&(Z (a3 0x7de8d78d48534d148f84e50d54c7c37825c1440) wv wr uU uN))&&((Z (a3 0x8e18e07d75d58548138d284f80e7cd5cc4c5483542501140) ww wr uU uN)&&(Z (a3 wy) wx uM vo vj)))&&((Z (a3 0x8a08d78167d559485379240e3cd1020c1) wF wz wG uU)&&(Z (a3 wH) vQ vQ vI vR)))&&((Z (a3 wL) wK wI vI v5)&&(Z (a3 0x7597585114ce48d4c85074864c5502481) wM vW vf vX))))=AC:=by decide +kernel
lemma RL:((((((((aA vR vf)&&(Z (a3 wO) wN vH vI vR))&&((aA vI vf)&&(aA wX vO)))&&((Z (a3 0x44e34c1c62052432c2181040) wY wW wZ wX)&&(Z (a3 0x8e08118cf44e80d80c30b7c93882073461851c3302181040) xA wW wZ wX)))&&((Z (a3 0x5124ce50d34c502081380) uW uW xB uJ)&&(aA xC xB)))&&(((((Z (a3 uV) uT uM wZ xC)&&(Z (a3 0x8e18df8d68547d359259159058f48e50d48c30b4895073851c45031420810c0) vh va wZ vg))&&((Z (a3 xF) xE uI uJ uJ)&&(aA xG uJ)))&&((Z (a3 xJ) xH wI xI xG)&&(Z (a3 0x69969164e60c38b387305182301) xK vD vj uJ)))&&((aA xG vj)&&(Z (a3 xQ) xP xL xI xG))))&&(((((Z (a3 0x5d22c6140) xU xR xI xG)&&(Z (a3 xW) xV wW xI xG))&&((Z (a3 0x6d8552246) xX vW vX vX)&&(aA xZ vX)))&&((Z (a3 0x75c75b7167156d35c9588207205504103681) yo xY xI xZ)&&(Z (a3 0x71a71871169064e60d2072c6081140) yB yz vj vG)))&&((Z (a3 0x40e288387184102301) xE uI vj uJ)&&(Z (a3 0x7195935904cd48c287101) yC wI vj vj))))&&(((((Z (a3 yE) yD wW vj uJ)&&(aA yK xB))&&((Z (a3 0x48d501380) uW uW vO uJ)&&(aA yL vO)))&&((Z (a3 yN) va va yM yL)&&(Z (a3 yO) xK vD vX uJ)))&&((Z (a3 yR) yQ xL xG xZ)&&(Z (a3 yR) yQ xL vj vX))))=AC:=by decide +kernel
lemma RM:((((((((Z (a3 yT) yS wW vj uJ)&&(Z (a3 0x5944d040e484102301) yU uW vj uJ))&&((Z (a3 0x6995134d269164f60e50b4c94882c52032422c1200) yV wf vj vO)&&(Z (a3 yX) yW uI a5 a5)))&&((Z (a3 yZ) yY uI a5 a5)&&(aB vj aM yK)))&&((aB vj aO yL)&&(aB vj aQ yM)))&&(((((aB vj aE xG)&&(Z (a3 zG) zF vQ xG xG))&&((Z (a3 zI) zH uM vj vj)&&(Z (a3 yT) yS wW vg wX)))&&((aA zP vj)&&(Z (a3 yR) yQ xL vg zP)))&&((aA vg vj)&&(Z (a3 zR) zQ xL v5 xZ))))&&(((((Z (a3 0x512608647686) vW vW zS vX)&&(aA v5 zS))&&((Z (a3 zZ) zY zW vj uJ)&&(Z (a3 Aa) vF vD a5 a5)))&&((Z (a3 Ac) Ab uI a5 a5)&&(Z (a3 Af) zF vQ a5 a5)))&&((aA yK vj)&&(aA yL vj))))&&(((((aA yM vj)&&(aB vj aH vg))&&((aB vj aJ v5)&&(Z (a3 0x5125cf30b509385483200) Ce wW uJ vO)))&&((Z (a3 0x44e34c30b2c8387306205142081380) Ab uI xB uJ)&&(Z (a3 0x5d251144d34c5cb4484c72c64c53421c0) CF Cw uJ xB)))&&((Z (a3 CL) CG CG xB uJ)&&(aA CQ uJ))))=AC:=by decide +kernel
lemma RN:((((((((aA CR uJ)&&(Z (a3 wH) vQ vQ CS CR))&&((Z (a3 0x4ce50d48c207081) uM uM CT CS)&&(Z (a3 Ac) Ab uI vX uJ)))&&((Z (a3 Aa) vF vD vX uJ)&&(aB vX aE CQ)))&&((aB vX aH CS)&&(aB vX aI CT)))&&(((((aB vX aL zP)&&(Z (a3 CL) CG CG vG vX))&&((Z (a3 CX) CW CG vG vX)&&(Z (a3 xF) CY vQ a5 a5)))&&((Z (a3 xF) xE uI a5 a5)&&(Z (a3 0x75c65845034c2ca2851441811c0) CZ wI a5 a5)))&&((Z (a3 0x6565937114d040e40d68c64b5885064c5402340) C0 vD a5 a5)&&(Z (a3 0x75c75a65871669459371165050e40d68c58b4ca348387506405344380) Dd C1 a5 a5))))&&(((((Z (a3 Di) Dh uM vG vX)&&(Z (a3 xJ) xH wI vG vj))&&((Z (a3 0x75a5d461368d50c448347306) Dm vW vG vX)&&(aA DC vO)))&&((Z (a3 0x71140e68b40a288306605304182) zY zW DD DC)&&(Z (a3 0x69969659371159058e40d68c64b5885064c5402340) C0 vD xB uJ)))&&((Z (a3 DF) DE C1 vg xC)&&(Z (a3 DH) DG vD vf uJ))))&&(((((Z (a3 0x75959451158d34b40a3885074c5584502) DI C1 a5 a5)&&(Z (a3 0x75961671459371140e68d58c68b38a388507506) DJ C1 a5 a5))&&((Z (a3 xF) DK vD a5 a5)&&(Z (a3 0x745682600) DL vD a5 a5)))&&((aB vf aE CR)&&(aB vf aG CS)))&&((aB vf aJ DD)&&(aB vf aL vg))))=AC:=by decide +kernel
lemma RO:((((((((Z (a3 zZ) DM DM DS vf)&&(Z (a3 DU) DT wW DS uJ))&&((Z (a3 yE) yD wW a5 a5)&&(Z (a3 yT) yS wW a5 a5)))&&((Z (a3 xW) xV wW a5 a5)&&(Z (a3 0x5d651271175060e68c2852c4182200) DV DV vG DS)))&&((Z (a3 0x5124ce50d34c5c8447206205502081380) DZ uM D6 CS)&&(Z (a3 D8) D7 yF xB vj)))&&(((((Z (a3 Ea) DZ uM D9 vj)&&(Z (a3 0x6976514ce605482301) Eb Eb vO D9))&&((Z (a3 Di) Dh uM Ee CS)&&(Z (a3 Ef) v3 vW zS xB)))&&((Z (a3 wL) wK wI vG zS)&&(Z (a3 DF) DE C1 a5 a5)))&&((Z (a3 Eh) Eg uM vf uJ)&&(Z (a3 wL) wK wI vf vj))))&&(((((Z (a3 Ej) Ei xL vf vj)&&(Z (a3 0x71a69969659461351261048d48c408347306) Em vW zS xB))&&((Z (a3 0x7196986166146134d269050d4cc64a4c8647346) Er En xB zS)&&(Z (a3 D8) D7 yF vG xB)))&&((Z (a3 Ea) DZ uM vG vX)&&(Z (a3 0x75a7186975d4613592507686205504681) Es vW vG vX)))&&((aB vG aL D6)&&(aB vG aM Ew))))&&(((((aA Ew xB)&&(aB vG aO DC))&&((aB vG aQ Ee)&&(aB vG aE xI)))&&((aA xI vG)&&(aB vG aH vI)))&&((Z (a3 zZ) zY zW EC D6)&&(Z (a3 xF) DK vD uJ uJ))))=AC:=by decide +kernel
lemma RP:((((((((Z (a3 0x75c69875171068e60c2852c4182200) ED zW a5 a5)&&(Z (a3 0x69871168e60c2ca2c52c4182200) EE vD a5 a5))&&((Z (a3 DH) DG vD a5 a5)&&(Z (a3 0x75c75170e68c2ca2c82862052c4182100) EF vD a5 a5)))&&((aB uJ aG CQ)&&(aB uJ aH CR)))&&((aB uJ aJ EC)&&(aB uJ aL xG)))&&(((((Z (a3 0x75975168e64c38b3871c6305182301040) EL vD vG uJ)&&(Z (a3 0x75a75975168e64c2c82071c62051822c1040) EL vD vX uJ))&&((Z (a3 wO) wN vH zS vG)&&(Z (a3 ET) ES vH vf vX)))&&((Z (a3 0x5124d15cf4ce48c30b5094483873c64c54833421c0) EU wW vf uJ)&&(Z (a3 yX) yW uI vf uJ)))&&((Z (a3 E0) EZ vD a5 a5)&&(Z (a3 Fa) wP wP xB vf))))&&(((((Z (a3 Fc) Fb xL xC zP)&&(Z (a3 Af) zF vQ vR xG))&&((Z (a3 Ej) Ei xL vR xG)&&(Z (a3 0x5d45cc4485061c53424c0) Fd vQ vR vR)))&&((Z (a3 0x5d44d14ce5cc30b4483875064c53421c0) Fe vD vf uJ)&&(Z (a3 0x5125115cf50e50c50b4893084451432c2140) Ff wf vf vO)))&&((Z (a3 yZ) yY uI vf uJ)&&(Z (a3 0x75a6975d46535114ce4cd74c68b6485c65054c2340) Fi vD vf uJ))))&&(((((aA CR vf)&&(aA CS vX))&&((aB vf aI Fm)&&(aA Fm D9)))&&((aA DD zS)&&(aB vf aM xC)))&&((aA xC vf)&&(aB vf aO vR))))=AC:=by decide +kernel
lemma RQ:((((((((Z (a3 xQ) yp yF vG vj)&&(Z (a3 0x75a69965669465171058e68d34b40a5083874c5584501) Fs C1 a5 a5))&&((Z (a3 Fz) Fy Ft a5 a5)&&(aA D6 vj)))&&((aA DC vG)&&(aA Ee vG)))&&((aA xI uJ)&&(Z (a3 FL) FJ vq FK uU)))&&(((((Z (a3 FN) v4 v4 FM v5)&&(Z (a3 0x8a189e89c71b8996588567936d24d048f3cd58c4845830c14c0) FO v4 FM v5))&&((Z (a3 0x8a185f89c71b8988565958526d06cf54d7cc6c45413c0) FP v4 FM v5)&&(Z (a3 0x4d15d05ce44d58c44a4c84061c5344282100) FX vQ FY vg)))&&((Z (a3 0x5944d040e50d48c288207102081) zH uM FY xC)&&(Z (a3 Di) Dh uM D9 vj)))&&((aA FZ uJ)&&(Z (a3 DU) DT wW FY FZ))))&&(((((aA FY D9)&&(Z (a3 xF) CY vQ Gc vR))&&((Z (a3 yR) yQ xL Gc v5)&&(Z (a3 0x75a69965171044e68d34b40a2c8387) Gi Gd vX vf)))&&((aA Gk vX)&&(Z (a3 0x75934b40a388447) Gj Gj Gc Gk)))&&((aA Gc vf)&&(Z (a3 0x45040e34c2881c62052c4102181040) Gr vD vX uJ))))&&(((((Z (a3 CX) CW CG DS vf)&&(Z (a3 0x71a69971869671351261048e40d48c708587406382341300) Gx xL vf vj))&&((Z (a3 GB) GA y4 vX vf)&&(Z (a3 Af) zF vQ DD yL)))&&((Z (a3 GH) GG Ag vX vf)&&(Z (a3 yO) xK vD a5 a5)))&&((Z (a3 yR) yQ xL a5 a5)&&(Z (a3 zZ) zY zW a5 a5))))=AC:=by decide +kernel
lemma RR:((((((((Z (a3 GK) GJ Cw a5 a5)&&(Z (a3 GN) GM wW a5 a5))&&((Z (a3 0x4d25915cf58e44d34c30b44a4c94883873c64053432821c0) GX wW a5 a5)&&(Z (a3 0x5945cf40e30b489288385503102200) Hc G8 DS uJ)))&&((Z (a3 0x6da6d56145526cf68e60d54c3095085073434824811c0) He Hd vX vj)&&(Z (a3 FL) FJ vq Hi wZ)))&&((Z (a3 GB) GA y4 vj vj)&&(Z (a3 HC) HB xL xG xZ)))&&(((((aA HD vj)&&(Z (a3 0x6da6d86ce68d60c3493882473063433020c1380) HE uI a5 a5))&&((Z (a3 HG) HF uI a5 a5)&&(aB vj aP HD)))&&((Z (a3 0x698512688647606302341380) Eg uM EC CS)&&(aA EC zS)))&&((Z (a3 FN) v4 v4 DD EC)&&(Z (a3 Eh) Eg uM HJ CS))))&&(((((Z (a3 Eh) Eg uM zS vX)&&(Z (a3 0x71a71869671459271145068f48e60c60b589508485403302) HK wf zS vO))&&((Z (a3 0x71a71145068f3ce64d64b4093483c53c42430c2241) HL wf zS vO)&&(aB zS aE EC)))&&((aB zS aH DD)&&(aB zS aI HJ)))&&((aB zS aL v5)&&(Z (a3 HO) HN y4 zS zS))))&&(((((Z (a3 0x8a089e89b6d98167d579465238d40a3893483060c1) HS Hf vj vj)&&(Z (a3 0x8a089c79a69889180f78b38a709685304603182) HW HT vj uJ))&&((Z (a3 0x81f80f7c9387783182301) IB Hd IC HD)&&(Z (a3 0x85f8547d379238d3493873060c2081) ID uW uJ uJ)))&&((Z (a3 0x8608548137923cd0c1) IE uW uJ uJ)&&(aB uJ aK IC)))&&((Z (a3 0x7cf809387783182301) IF IF vj uJ)&&(Z (a3 0x8a07cf40e809288387184783102301) IK IF vj uJ))))=AC:=by decide +kernel
lemma RS:((((((((Z (a3 HO) HN y4 vj vj)&&(Z (a3 0x85e6d83cc2468438027c1780) IL GO a5 a5))&&((Z (a3 JA) Jz y4 vX vf)&&(Z (a3 JA) Jz y4 vj vj)))&&((Z (a3 0x6da6956945536cf4ce50d6cc6896485475063c30c22414c0) JC Hd vf vj)&&(Z (a3 HG) HF uI vf uJ)))&&((Z (a3 JJ) JI JD vf vf)&&(Z (a3 Eh) Eg uM vO vj)))&&(((((Z (a3 JK) Jz y4 vO vO)&&(Z (a3 JK) Jz y4 JL vj))&&((Z (a3 0x6996566946937114d068f4ce50d64c58b5094c84063453c41032420c1040) JM wW a5 a5)&&(Z (a3 JK) Jz y4 a5 a5)))&&((Z (a3 0x81e79a8196588117cf78b689387645603182301) JR JP xB vf)&&(Z (a3 JT) JS vQ a5 a5)))&&((Z (a3 Eh) Eg uM a5 a5)&&(Z (a3 0x85f85e6d96588558147d37923cd34c4835025414c0) JI JD a5 a5))))&&(((((Z (a3 0x85f7de8557d479354f50d3cc489387306503182081380) JU wr xB uJ)&&(Z (a3 0x85e3cc2468438027c1780) JV Hd xB xB))&&((aB xB aL yK)&&(aB xB aO JW)))&&((aA JW vO)&&(aB xB aP JX)))&&((aA JX JL)&&(aB xB aE uN))))&&(((((aB xB aG wj)&&(aB xB aH xC))&&((Z (a3 JA) Jz y4 zS zS)&&(Z (a3 JJ) JI JD vO vO)))&&((Z (a3 J7) IX IX vo uJ)&&(Z (a3 J7) IX IX JL vj)))&&((Z (a3 0x6d164d68c64b3093884473c63452421c0) J9 vD a5 a5)&&(Z (a3 Kb) Ka vD a5 a5))))=AC:=by decide +kernel
lemma RT:((((((((aB a5 aE uJ)&&(aB a5 aG vX))&&((aB a5 aL vj)&&(aB a5 aH vf)))&&((aB a5 aM xB)&&(aB a5 aJ zS)))&&((aB a5 aO vO)&&(aB a5 aK vo)))&&(((((aB a5 aP JL)&&(Z (a3 GK) GJ Cw vO xB))&&((Z (a3 GN) GM wW vO uJ)&&(Z (a3 HC) HB xL vO uJ)))&&((Z (a3 0x69969144e64d64c64b6084472c66053421c0) EZ vD vO uJ)&&(Z (a3 0x6d83cc2468847838027c1840) IM IM JL vj)))&&((Z (a3 vy) IK IF uJ uJ)&&(Z (a3 0x85e6d83cc2468847838027c10c0) Kp HX vf vf))))&&(((((Z (a3 Ks) Kr Ag a5 a5)&&(Z (a3 GB) GA y4 a5 a5))&&((Z (a3 HO) HN y4 a5 a5)&&(Z (a3 vy) IK IF a5 a5)))&&((Z (a3 Kv) FX vQ a5 a5)&&(Z (a3 0x75c7597585d65914d044d5cc58a4c7446405344301140) Kw wI a5 a5)))&&((Z (a3 Ef) v3 vW DS vX)&&(Z (a3 0x71a59461368d50c408347306) Em vW DS vX))))&&(((((Z (a3 Fz) Fy Ft xB vG)&&(Z (a3 0x64e708407) Gd Gd xB vf))&&((aA KE xB)&&(Z (a3 0x71064e68d207081) KD KD KG KE)))&&((Z (a3 Kv) FX vQ Hi vg)&&(Z (a3 xQ) yp yF DS DS)))&&((Z (a3 D8) D7 yF DS DS)&&(aB DS aM KE))))=AC:=by decide +kernel
lemma RU:((((((((aB DS aO KG)&&(aB DS aR Ee))&&((aB DS aE Hi)&&(Z (a3 0x85e5523cc2468438027c1780) KP KN JL vj)))&&((Z (a3 0x3cc2467838027c1840) IF IF vo uJ)&&(Z (a3 0x81f7de7955127cf4ce50d34c803502081380) KQ KQ xB uJ)))&&((Z (a3 0x51354f50e4cd48c207081) KV Hd xB vO)&&(Z (a3 0x7947d351280f7ce78d50c4c9388207306483302181) KW Hd xB vX)))&&(((((Z (a3 0x8608557d481384f80e7cd54c3c93882075063c22414c0) KX Hd xB vX)&&(Z (a3 0x7957d481385284f80e7cd78c2072465435024c1480) KY Hd xB vO))&&((Z (a3 0x5134d25114cf3cd38c48b3494483873c63051c3182) KZ wf xB vO)&&(Z (a3 0x5535514cf4ce38d50b3c94483874c53431c2) K0 wf xB vO)))&&((Z (a3 0x85f8547d379248e38d4893873065030c2081380) ID uW xB uJ)&&(aB xB aK K4)))&&((aA K4 vo)&&(Z (a3 0x8a081f5944d054f40e50d48c288207102081) K7 K1 DS xB))))&&(((((Z (a3 0x8de7955d451180f5cc5495084c74461c57c3342140) K8 IF xB uJ)&&(Z (a3 0x8e081f7de8cf44e34c30b8093882071c6185783302181040) vq K9 JL vo))&&((Z (a3 0x81f8de7d77d55535cf54e50d4cc30b8093882072c6783302181140) Lc IF vG uJ)&&(Z (a3 0x81f8de5d55535cf54e50d4cc2072c6081140) Lc IF uJ uJ)))&&((Z (a3 Ld) Fd vQ xZ vR)&&(Z (a3 Lf) uT uM a5 a5)))&&((Z (a3 wy) wx uM a5 a5)&&(Z (a3 Lh) vq K9 a5 a5))))&&(((((Z (a3 Lj) Li K9 a5 a5)&&(Z (a3 Ld) Fd vQ a5 a5))&&((Z (a3 0x86081f5547d385248f7ce80d80c5430c23c17c0) Lk wr vO uJ)&&(Z (a3 Lm) Ll uM a5 a5)))&&((Z (a3 0x8e18e08178158548d385280f5ce48d48b3094c84c5343202201140) Ln wr vO uJ)&&(aB vO aM JW)))&&((aA JW xB)&&(aB vO aP Ls))))=AC:=by decide +kernel
lemma RV:((((((((aA Ls JL)&&(aB vO aR DC))&&((aB vO aE wX)&&(aA wX uJ)))&&((aB vO aG xZ)&&(aB vO aH vR)))&&((Z (a3 Lx) Lw Lo DS vO)&&(Z (a3 0x5945124d040e50d34c504102081380) yU uW xB uJ)))&&(((((aA uN xB)&&(Z (a3 0x7194d058d48c101) v4 v4 Hi uN))&&((Z (a3 0x59440e48d102501380) yU uW DS uJ)&&(aB DS aL yM)))&&((aA KG vO)&&(aB DS aH Gc)))&&((Z (a3 LB) LA Et DS DS)&&(Z (a3 Kb) Ka vD vX uJ))))&&(((((Z (a3 0x8e16da8ce84d80c6892487476c66822c1240) LC uI vX uJ)&&(Z (a3 0x8d48537d244e3cd3cc2c22411c0) LD uW vX uJ))&&((Z (a3 0x75a74f74c6c96c66853c2240) LE vD a5 a5)&&(Z (a3 0x81f7db7da7d98516cf7ce80d80c7cb2c96884476c66856423c1240) JS vQ JW CR)))&&((Z (a3 0x65168b3c93876c53c2241) vL vH JX CR)&&(aA DD vf)))&&((Z (a3 vN) vL vH Ew DD)&&(Z (a3 JT) JS vQ wj vR))))&&(((((aB xB aR Ew)&&(Z (a3 LJ) wm wm vf vX))&&((Z (a3 vN) vL vH vO vX)&&(Z (a3 vN) vL vH zS vG)))&&((Z (a3 vp) vn uM JL uJ)&&(Z (a3 0x8e18e081d8db7da8d88548137d248b7492486077466c22c1240) LM xL JL vX)))&&((Z (a3 LJ) wm wm vG xB)&&(Z (a3 vV) vU vQ a5 a5))))=AC:=by decide +kernel
lemma RW:((((((((Z (a3 LP) LO uI a5 a5)&&(Z (a3 0x86081b6da7d968f3ce64d84c8087c76c66826413c0) LQ uI a5 a5))&&((aB a5 aR vG)&&(Z (a3 zZ) zY zW KG CS)))&&((Z (a3 0x69864e60d60c6886476063423411c0) yW uI vO uJ)&&(aB vO aL yL)))&&((aB vO aQ KG)&&(Z (a3 Ks) Kr Ag vO vO)))&&(((((Z (a3 Ks) Kr Ag JL vj)&&(Z (a3 GH) GG Ag JL vj))&&((aA wZ vG)&&(aA wZ vX)))&&((Z (a3 0x8a186081f85c89b7da81989185080e7cd70b2c92076c5684642241) LX yz LY wZ)&&(Z (a3 0x8e28a185f8d48938527d150f7ce50d44c34b4ca2894084c73c62c2281240) LZ uM JL uJ)))&&((Z (a3 wO) wN vH vj uJ)&&(Z (a3 0x6d83cc246) L4 L0 JL vj))))&&(((((Z (a3 0x8e28a18a081d75c85b8da85181088f74e8cd88b84a8087477056c46823c1) L9 yz Ma wZ)&&(Z (a3 Di) Dh uM xB uJ))&&((Z (a3 Mc) Mb wI xB vj)&&(Z (a3 Mg) Mf Dj JL xB)))&&((Z (a3 Mi) Mh xL JL vX)&&(Z (a3 0x8e181d8dc71b89a8d989885481375248b60a6c92487076c62c2281240) Mj xL JL vX)))&&((aB JL aM JX)&&(aB JL aO Ls))))&&(((((aB JL aQ Mk)&&(aA Mk JL))&&((aB JL aR Ml)&&(aA Ml JL)))&&((aB JL aG LY)&&(aA LY JL)))&&((aB JL aH Ma)&&(aA Ma JL))))=AC:=by decide +kernel
lemma RX:((((((((Z (a3 Mq) LS LS vG xB)&&(Z (a3 Mq) LS LS vf vX))&&((Z (a3 zG) zF vQ EC D6)&&(Z (a3 zG) zF vQ Ms DC)))&&((Z (a3 0x61659368d50c408707586) Mt C1 zS xB)&&(Z (a3 E0) EZ vD zS uJ)))&&((aB zS aG Ms)&&(Z (a3 Ks) Kr Ag zS zS)))&&(((((Z (a3 GH) GG Ag zS zS)&&(Z (a3 Mg) Mf Dj vo D9))&&((Z (a3 GH) GG Ag a5 a5)&&(Z (a3 My) Mx wI a5 a5)))&&((Z (a3 0x8e28a07de45040e34c2881c62052c4243102181040) vx K9 a5 a5)&&(Z (a3 0x8e28a081f7de5d55535d144f5ce44d58c30b44a3c95483874c64053432821c0) MA K9 a5 a5)))&&((Z (a3 JT) JS vQ MB xG)&&(Z (a3 My) Mx wI MB xG))))&&(((((Z (a3 0x8a089f88f88c8498468047c23c1240) MC zV MB xG)&&(Z (a3 Mi) Mh xL MB xZ))&&((Z (a3 0x8e185f8dd8dc85b8587d67536d24503cc58b4894c72c42411c0) we v4 MG v5)&&(Z (a3 0x86085b6da85985180e7cc6cb3876866452421c0) Ka vD JL uJ)))&&((Z (a3 0x81d85a81168f80e8cc84b8087466c56823c0) MH vD JL uJ)&&(aA MG zS)))&&((aA MG JL)&&(Z (a3 0x8e28a18a08d689485381240e38d38c34b40a3093884c55844835021410c0) MK va uU uN))))&&(((((Z (a3 0x8a18dd89b8d98988567536d240d34b40a3094c55844831410c0) ML v4 uU uN)&&(Z (a3 MN) MM uM uU xC))&&((Z (a3 MP) MO wW uU FZ)&&(Z (a3 MV) MU MQ uU uU)))&&((Z (a3 M1) MZ MW M0 uU)&&(Z (a3 MN) MM uM wZ uN)))&&((Z (a3 MP) MO wW wZ wX)&&(Z (a3 0x75c7597186d451361250b60a4895082472062056845031010c0) Na xL wZ zP))))=AC:=by decide +kernel
lemma RY:((((((((Z (a3 0x8e18dd89c71b8d98988567536d24d058d48c4cb58a4894c54845831410c0) ML v4 wZ uN)&&(Z (a3 0x8e28a08d689485381240e38c30b40a3493881431410c0) MK va wZ vg))&&((Z (a3 MV) MU MQ wZ wZ)&&(Z (a3 M1) MZ MW Ma wZ)))&&((Z (a3 0x89f75b7192c92878458848c3802881) MU MQ LY wZ)&&(Z (a3 0x8e08df8de80f44e34c34b7c94484474464458c32c2141140) K9 vq FZ uU)))&&((Z (a3 Lh) vq K9 vo vo)&&(Z (a3 Lj) Li K9 vo vo)))&&(((((Z (a3 0x8de5535cf54e50d4cc2c92072c68457837c2801140) Lc IF vo uJ)&&(Z (a3 Ea) DZ uM xB uJ))&&((Z (a3 0x86081f8578155d47d38127d150f3cd5cc5c94482072055433c20c11c0) Ng Nc vo xB)&&(Z (a3 Ni) Nh va K4 vg)))&&((Z (a3 0x81f8de8177957d485351144f4ce54d5cc5495084c74463853033423c1140) K8 IF vo uJ)&&(Z (a3 Lm) Ll uM vo uJ)))&&((Z (a3 Lf) uT uM vo uJ)&&(Z (a3 LP) LO uI vo uJ))))&&(((((Z (a3 0x81144f8cd84c34b3093888074463c22c1240) Nj uI vo uJ)&&(Z (a3 0x86081f8524ce80c5423c17c0) Lk wr vo vj))&&((Z (a3 vi) vh va vo vj)&&(Z (a3 Ni) Nh va vo vj)))&&((aB vo aE IC)&&(aA IC vo)))&&((aB vo aG Nk)&&(aA Nk vo))))&&(((((aB vo aH Nl)&&(aA Nl vo))&&((aB vo aI Nn)&&(aA Nn vo)))&&((aB vo aM K4)&&(aA K4 xB)))&&((aB vo aR uU)&&(Z (a3 0x8e28a08df8de7975d55d45d151080f5ce50d44c34b4ca7c92c84c75c64452c48c31425c1140) Nt Lo JL vo))))=AC:=by decide +kernel
lemma RZ:((((((((Z (a3 0x8e07de44e34c1c62052432c21c11c0) K9 vq Nu uU)&&(Z (a3 Fa) wP wP vO vX))&&((Z (a3 Nw) Nv xL vO vj)&&(Z (a3 0x6da6d87506ce68d60c40b2ca3493882473064051443433020c1380) Nx zV vO vj)))&&((Z (a3 Nz) Ny wI vO uJ)&&(Z (a3 0x75944d34b3c93882c7306) ND NA vO vO)))&&((Z (a3 NF) NE zW vO uJ)&&(Z (a3 NM) NL EV vO vf)))&&(((((Z (a3 wO) wN vH vO vX)&&(Z (a3 zI) CG CW NS FY))&&((Z (a3 0x8a08df5535905ce34b38a3c95884475454c3402281) MA vq K4 uU)&&(Z (a3 0x71b7197d68958537928507cf88d78c103101) FQ FQ NT FM)))&&((Z (a3 0x8df75944d44b40a3883474c55845025c1) NW NU NX xI)&&(Z (a3 vy) vx vq wZ wZ)))&&((Z (a3 0x8df7595d334b40a3c94475c55845434c1) NY vz xC wZ)&&(Z (a3 wL) wK wI vR xG))))&&(((((Z (a3 Fa) wP wP wj vR)&&(Z (a3 zI) zH uM uJ uJ))&&((Z (a3 0x5d35ce58d4cc2ca2c8207286144142081100) Oa uI uJ uJ)&&(Z (a3 zI) CG CW uN uN)))&&((Z (a3 CX) CW CG xB uJ)&&(aA Ms vX)))&&((Z (a3 zR) zQ xL Ms Ms)&&(Z (a3 zR) zQ xL DD CQ))))&&(((((aA CT vX)&&(Z (a3 zR) zQ xL HJ CT))&&((Z (a3 0x71869671451271168f60e58b44a5094882c6485283182) Og wf zS vO)&&(Z (a3 0x61368d50c408707586) Oh Oh xB zS)))&&((Z (a3 ET) ES vH xB vG)&&(Z (a3 xQ) yp yF xB xB)))&&((aB xB aQ KE)&&(Z (a3 Oq) Kg MW Op uU))))=AC:=by decide +kernel
lemma R1:((((((((Z (a3 0x71b7197187968958537d28507cf78d88c3c4343301400) FQ FQ v5 FM)&&(Z (a3 Ot) y4 MQ Os uU))&&((Z (a3 Ot) y4 MQ vg wZ)&&(Z (a3 Oq) Kg MW zP wZ)))&&((Z (a3 0x85e6d83cc2468848438027c1840) HX Kp xG MB)&&(Z (a3 Lx) Lw Lo vo vo)))&&((Z (a3 0x85e6d83cc2468848437c1780) OB Oy zS zS)&&(Z (a3 0x85f85e85c71b7d67936d25904cd48c5894c7486103) OC v4 zS zS)))&&(((((Z (a3 OD) FO v4 zS zS)&&(Z (a3 OH) OG Kk zS zS))&&((Z (a3 0x5d35ce50d4cc2072c6081140) OI uI uJ uJ)&&(Z (a3 Fc) Fb xL a5 a5)))&&((Z (a3 0x75934b40a3884474c55845025c1) KI KI D9 uJ)&&(Z (a3 yN) OL wr CR CR)))&&((Z (a3 0x5944d054f40e50d48c102081) OL wr OM CR)&&(Z (a3 0x6da658693692509608207686483181600) ON vW zS xB))))&&(((((Z (a3 0x5494c7486) OQ OO EC EC)&&(Z (a3 OT) OR wr IC yK))&&((Z (a3 0x85e85c71b7197d66d57935527906cd54c103101) OU v4 FZ uN)&&(Z (a3 0x8a059440e102) OV KQ uJ uJ)))&&((Z (a3 yN) yU uW uJ uJ)&&(Z (a3 OW) OU v4 uJ uJ)))&&((Z (a3 OD) FO v4 uJ uJ)&&(aB uJ aI OM))))&&(((((aB uJ aM uN)&&(aB uJ aP FZ))&&((Z (a3 0x7de65834c5845434814c0) FQ FQ D9 uJ)&&(Z (a3 OZ) NL EV vX vf)))&&((Z (a3 OZ) NL EV zS zS)&&(Z (a3 Pc) MU y4 a5 a5)))&&((Z (a3 0x81f7db7da8516cf64e80d80c7cb2c96884476c66852430c23c1640) Pd JP xB vf)&&(Z (a3 0x75b75a6d96d869451361268b509488207605483181) Pe vW xB vX))))=AC:=by decide +kernel
lemma R2:((((((((Z (a3 Pc) MU y4 vO vO)&&(Z (a3 0x8e08df8dd8dc85b7198588167d47536d240e38d40c34b3093884074c51444835025810c0) MU y4 JL vj))&&((Z (a3 NM) NL EV vG zS)&&(Z (a3 Pc) MU y4 vG vj)))&&((Z (a3 0x8df7595d334b3c93884475c55435024c1) Pm O7 a5 a5)&&(Z (a3 0x8e089f89e4d145054f5ce40d58c5494c84474063853443c3142301100) Pn IF D9 uJ)))&&((Z (a3 Di) Dh uM a5 a5)&&(Z (a3 LB) LA Et a5 a5)))&&(((((Z (a3 NF) NE zW a5 a5)&&(Z (a3 Nw) Nv xL a5 a5))&&((Z (a3 Nz) Ny wI a5 a5)&&(Z (a3 0x8e08dd8d96d881184d34b3093888073c67837424412c0) Pu GO a5 a5)))&&((Z (a3 vy) FJ K9 a5 a5)&&(Z (a3 0x8a189d8db8d98988568147536d240e38c30b40a3493881431410c0) MQ y4 a5 a5)))&&((Z (a3 0x6da6d168f64e44b2c93c84473c52430c23c1) PA wf a5 a5)&&(Z (a3 0x6d3612609488207503681200) PB xY a5 a5))))&&(((((Z (a3 0x8e07de44e34c2c82052431421811c0) PM IF vX uJ)&&(Z (a3 0x86085e81b85a7988548137926ce68d60c4894c82475065034820c14c0) PN uM vX uJ))&&((Z (a3 0x75b75a8d485381274e6cd68c30b3893482c72463853433021410c0) MM uM vX uJ)&&(Z (a3 0x7955d180f50c8c95c84471c61c57c33424c0) wz K1 uJ xB)))&&((Z (a3 0x8a081f59555358f54e4cd48c288207102081) PU IF a5 a5)&&(Z (a3 0x85e85c71b6587d65957906cd54c5845834814c0) OU v4 Os uN)))&&((Z (a3 OW) OU v4 v5 v5)&&(Z (a3 P5) KQ KQ vj uJ))))&&(((((Z (a3 JJ) JI JD vj vj)&&(Z (a3 OW) OU v4 vj vj))&&((Z (a3 0x85e6d85523cc8438027c1780) P7 JD a5 a5)&&(Z (a3 OT) OR wr vj uJ)))&&((Z (a3 0x86079b79a85481379248f4ce6cd50c6886073c65034820c14c0) P8 uM a5 a5)&&(aB vj aI Os)))&&((Z (a3 0x8e081f7de7955d34d24917cf5ce4cd34c5494c8487446205803142081380) Qk IF xB uJ)&&(Z (a3 Qm) Ql y4 vf vf))))=AC:=by decide +kernel
lemma R4:((((((((Z (a3 0x81f7de7955127cf4ce50d34c8c95c8447206205803502081380) wz K1 vf xB)&&(Z (a3 0x7db85a6998576d58146538127d14ce3cd6cc6853c35420c1640) Qn Nc vf xB))&&((Z (a3 0x8e185e8dd79a8d981885481379261144f48e48c7486c74463c2381300) Qo xL vR xG)&&(Z (a3 0x85f7de6d96d87d58147938523cd3cc8438027c1780) P7 JD vf vf)))&&((Z (a3 0x8e18de8db8d98578147936d23cd0c1) Qp Eb vf vf)&&(Z (a3 0x81e5123c3302341380) KQ KQ vf uJ)))&&((Z (a3 0x8e085e8dd8dc6d88578565528115cf74e78c80a7897485c64443c3382300) Qq Hf vf vX)&&(Z (a3 0x8e18df8dd8db6d98d88558147d375244f3ce44d4493c83873464c5483502541140) Qv Qr vf vX)))&&(((((aA Fm vf)&&(aB vf aK Nl))&&((aA Nl vf)&&(Z (a3 0x81f7d551354f50e4cd48c809388207306783302181) QB IF vj uJ)))&&((Z (a3 QE) QD PF xB vj)&&(Z (a3 OH) OG Kk D9 uJ)))&&((Z (a3 QE) QD PF zS zS)&&(Z (a3 QI) P1 P1 JL xB))))&&(((((Z (a3 QI) P1 P1 vo D9)&&(Z (a3 0x75b75a6d97586975545d35d261148f6ce4493c83873466c55430c2241140) QK Qr vG zS))&&((Z (a3 Nz) Ny wI vG zS)&&(Z (a3 Mc) Mb wI a5 a5)))&&((Z (a3 0x75a6d86975d4613552507686205503681) QL vW vG vX)&&(Z (a3 0x85f6d98d78558147d37923cd0c1) QO Qe vG vG)))&&((Z (a3 0x54f4ce50d48c081) wr wr OM CR)&&(Z (a3 P5) QQ wr IC HD))))&&(((((Z (a3 OW) OU v4 uN uN)&&(Z (a3 0x85f7958547d35527ce78d54c0c2081) QR uW uJ uJ))&&((aB uJ aO wX)&&(Z (a3 0x85f7db6d985585485264f3ce54d80c7c86c76866425413c0) QU uM a5 a5)))&&((Z (a3 Qm) Ql y4 a5 a5)&&(Z (a3 0x8e08de8db6d98177d57946523cd0c1) Q0 QX a5 a5)))&&((Z (a3 0x8e07de5d35d25d15ce34c5494c84874462052431421811c0) Qk IF a5 a5)&&(Z (a3 0x8de75b7597587d77958148535d28457c3802781140) Q1 PC a5 a5))))=AC:=by decide +kernel
lemma R5:((((((((Z (a3 Ea) DZ uM a5 a5)&&(Z (a3 0x8e18de8dd8dc85b85965879179074f74d34c6ca4473c62851441830c11c0) Q2 wI a5 a5))&&((aB a5 aI D9)&&(Z (a3 wL) wK wI a5 a5)))&&((Z (a3 0x75a75965875169064e60c2872852c41822c1200) Ra zW a5 a5)&&(aB a5 aQ DS)))&&((Z (a3 0x8a18a085f89b8998987d66d481385280f80d80c7c46c25413c0) Rd y4 a5 a5)&&(h8 vz 11 14 uU)))&&(((((h8 wm 10 14 vM)&&(h8 wF 11 14 wG))&&((h8 wP 10 14 vI)&&(h8 vq 10 14 wZ)))&&((h8 yp 10 14 xI)&&(h8 FA 12 14 vG)))&&((h8 FJ 10 14 FK)&&(h8 FQ 11 14 FM))))&&(((((h8 CW 10 14 FY)&&(h8 Gm 11 14 Gc))&&((aA Gk DS)&&(h8 FJ 10 14 Hi)))&&((h8 Kr 10 14 MB)&&(h8 wm 10 14 MG)))&&((h8 MZ 11 14 M0)&&(h8 MZ 11 14 Ma))))&&(((((h8 MU 10 14 LY)&&(h8 K9 10 14 FZ))&&((h8 Nt 11 14 JL)&&(h8 K9 10 14 Nu)))&&((h8 NN 11 14 Rl)&&(aA Rl vO)))&&((h8 Fj 11 14 NS)&&(h8 NN 11 14 vR))))=AC:=by decide +kernel
lemma Sa:(((((((h8 NN 11 14 xZ)&&(aA xZ vO))&&(h8 NN 11 14 wX))&&((h8 NN 11 14 vO)&&(h8 MA 10 14 K4)))&&((((h8 FQ 11 14 NT)&&(h8 NW 11 14 NX))&&(h8 NY 11 14 xC))&&((h8 wP 10 14 wj)&&(h8 CG 10 14 uN))))&&((((h8 FA 12 14 xB)&&(h8 Kg 11 14 Op))&&(h8 FQ 11 14 v5))&&((h8 y4 10 14 Os)&&(h8 y4 10 14 vg))))&&((((h8 Kg 11 14 zP)&&((h8 HX 11 14 xG)&&(h8 Ov 12 14 vj)))&&(h8 Lw 11 14 vo))&&((h8 PJ 12 14 vf)&&(h8 PO 12 14 vX))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sb:(a7 uM uO uQ uR vl vm 8 [] vk vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sc:(a7 wm wn wo wp vv vw 10 [] wq vM)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sd:(a7 wI wJ 12370 uR 32 34 8 [] [(v3,6)] v5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Se:(a7 yp yq yr wp wU yv 10 [] yu xI)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sf:(a7 y4 zA zB wS zD zE 9 [aE,aQ,aO,aM] zC vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sg:(a7 An Ao Ap vC B9 Cb 11 [aJ,aH,aE,aQ,aO,aM] B8 vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sh:(a7 CG CH CI wS wU CV 9 [aL,aI,aH,aE] CU vX)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Si:(a7 DM DN DO vt DQ DR 9 [aL,aJ,aG,aE] DP vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sj:(a7 DV DN DW vC wU DY 10 [] DX DS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sk:(a7 Et Eu Ev vC DQ EB 10 [aH,aE,aQ,aO,aM,aL] EA vG)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sl:(a7 DM DN DO vt zD EK 9 [aL,aJ,aH,aG] EJ uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sm:(a7 vH vJ vK uR vl vm 8 [] ER vG)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sn:(a7 wP wQ wR wS EH E2 9 [] E1 vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma So:(a7 CG CH CI wS DQ Fh 9 [] Fg vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sq:(a7 Fj Fk Fl vC B9 Fr 11 [aO,aM,aJ,aI,aG,aE] Fq vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sr:(a7 Ft Fu Fv vt wU Fx 8 [] Fw a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ss:(a7 FA FB FC FD B9 FI 12 [aH,aE,aQ,aO,aM,aL] FH vG)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma St:(a7 CW F2 Dz wS vv Gb 10 [] Ga FY)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Su:(a7 Gm Gn Go FU EH Gq 11 [] Gp Gc)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sv:(a7 Ft Fu Fv vt wU Gw 9 [] Gv vX)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sw:(a7 y4 zA zB wS wU Gz 9 [] Gy vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sx:(a7 Ag Ah Ai wS Al GF 9 [aL,aJ,aG,aE] GE vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sy:(a7 GO GP GQ wS DQ HI 9 [aE,aP,aO,aM] HH vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sz:(a7 y4 zA zB wS zD zE 9 [aL,aI,aH,aE] HM zS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SA:(a7 IF IG IH Hb vl IJ 9 [aL,aK,aH,aG] II uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SB:(a7 IM IN IP IQ B9 IW 12 [aJ,aE,aQ,aP,aO,aM] IV vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SC:(a7 JD JE JF vt vv JH 9 [] JG vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SD:(a7 y4 zA zB wS Al JO 8 [] JN a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SE:(a7 IX IY IZ FU zD JZ 10 [aH,aG,aE,aP,aO,aL] JY xB)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SF:(a7 IX IY IZ FU EH Kd 10 [aP,aK,aO,aJ,aM,aH,aL,aG,aE] Kc a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SG:(a7 IM IN IP IQ DQ Ku 11 [aH,aG,aE,aP,aO,aM,aL] Kt a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SH:(a7 Dn Dx Dz CP Al KC 10 [] KB DS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SI:(a7 KI KJ KK CP EH KM 10 [aE,aR,aO,aM] KL DS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SJ:(a7 K1 K2 K3 wC B9 K6 10 [aK,aH,aE,aP,aO,aL] K5 xB)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SK:(a7 K9 La Lb vt vv Gb 8 [] Lg a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SM:(a7 Lo Lp Lq Lr DQ Lv 10 [aH,aG,aE,aR,aP,aM] Lu vO)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SN:(a7 Et Eu Ev vC zD Lz 10 [aH,aE,aR,aO,aM,aL] Ly DS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SP:(a7 wm wn wo wp DQ LG 9 [] LF vX)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SQ:(a7 wm wn wo wp wU LI 9 [aG,aR,aP,aO] LH xB)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SR:(a7 wm wn wo wp EH E2 9 [aR,aK,aP,aJ,aO,aH,aM,aG] LR a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SS:(a7 Ag Ah Ai wS DQ HI 9 [aH,aQ,aM,aL] LV vO)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SV:(a7 LS LT LU CP EH Mp 11 [aH,aG,aR,aQ,aO,aM] Mo JL)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SW:(a7 Ag Ah Ai wS EH E2 9 [aL,aH,aG,aE] Mu zS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SX:(a7 LS LT LU CP vv zO 10 [aK,aJ,aH,aG,aR,aP,aO,aM] Mz a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SY:(a7 MQ MR MS wS vv Gb 10 [] MT uU)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma SZ:(a7 Lo Lp Lq Lr EH Ns 11 [aR,aM,aI,aH,aG,aE] Nr vo)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ta:(a7 NN NO NP vC B9 NR 11 [] NQ vO)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tb:(a7 Oh Oi Oj wS EH E2 9 [aL,aI,aH,aG] Ok zS)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tc:(a7 FA FB FC FD B9 Oo 12 [aE,aR,aQ,aO,aL] On xB)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Td:(a7 KI KJ KK CP zD OK 10 [] OJ uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Te:(a7 FQ FR FT FU vv OY 10 [aP,aM,aK,aJ,aI,aH] OX uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:(a7 O7 Pa Pb CP DQ Pg 10 [] Pf xB)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:(a7 O7 Pa Pb CP wU Pl 10 [aR,aP,aO,aM,aK,aJ,aH,aG] Pk a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Th:(a7 Pv Pw Px FD B9 Pz 11 [] Py a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ti:(a7 PF PG PH FU vl Me 9 [] PI a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tj:(a7 PO PP PQ IQ B9 PT 12 [] PS vX)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tk:(a7 P9 Qa Qb Lr EH Qd 10 [aJ,aI,aH,aP,aO,aM] Qc vj)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tl:(a7 P1 P2 P3 PY B9 QA 12 [aO,aM,aK,aJ,aI,aE] Qz vf)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tm:(a7 Qe Qf Qg CP DQ QN 10 [] QM vG)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tn:(a7 P9 Qa Qb Lr DQ QT 10 [aO,aM,aK,aJ,aI,aH] QS uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma To:(a7 P9 Qa Qb Lr Al QW 9 [aE] QV a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tp:(a7 P1 P2 P3 PY B9 Q4 11 [aR,aK,aP,aJ,aO,aI,aM,aH,aL,aE] Q3 a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tq:(a7 wP wQ wR wS Al Q6 9 [aL,aJ,aH,aG] Q5 uJ)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tr:(a7 Gm Gn Go FU B9 Rc 10 [aJ,aQ,aH,aO,aG,aM,aE,aL] Rb a5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ts:((((a7 yF yG yH wp 2080 2209 8 [] KH DS)&&((a7 xR xS xT uR 32 33 8 [] [(uL,7)] xG)&&(a7 HX Ah HY CP Al IA 10 [] HZ vj)))&&(a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] xG))&&((a7 xL xM xN vT 2080 2145 8 [] xO xG)&&(a7 wf wg 35340 uK 0 0 4 [] aS a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tt:((((a7 wz wA wB wC vl wE 11 [] wD uU)&&((a7 C1 Da Dc vd 32 33 8 [] [(C0,7)] xC)&&(a7 wP wQ wR wS wU wV 10 [] wT vI)))&&(a7 zJ zK zL zM vv zO 9 [] zN vj))&&((a7 xL xM xN vT 2080 2209 8 [] yP xZ)&&(a7 wf wg 35340 uK 0 0 5 [] aS vO)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tu:((((a7 wr uX wt wu 32 34 8 [] [(uW,6)] uN)&&((a7 NH NI NJ wp EH Pr 8 [] Pq a5)&&(a7 Dn Dx Dz CP Al DB 10 [] DA vG)))&&((a7 vH vJ vK uR 2080 2145 8 [] EM vX)&&(a7 CW F2 Dz wS vv Oc 10 [] Ob uN)))&&((a7 Cw Cx CE uR 32 32 6 [] [(Ab,6)] a5)&&(a7 wr uX wt wu 32 32 6 [] [(uW,6)] uJ)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tv:((((a7 xL xM xN vT vl zU 8 [] zT v5)&&((a7 PC PD PE vt 32 33 8 [] [(OU,7)] uJ)&&(a7 En Eo Ep uR 32 33 7 [] [(Em,6)] zS)))&&((a7 yz yA 10262 uR 2080 2145 8 [] LW wZ)&&(a7 Kx Ky Kz JQ vl GS 8 [] KA a5)))&&((a7 Kr MD ME wS wU wV 10 [] MF MB)&&(a7 Hd 16769 45646 vd 32 32 6 [] [(uI,6)] vX)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tw:(((((a7 wm wn wo wp wU MJ 10 [] MI MG)&&(a7 EV EW EX wp vv zO 9 [] EY vf))&&(((a7 Dj Dk Dl wS vl Me 9 [] Md xB)&&(a7 Eb Ec Ed wp vv zO 9 [] Ek vf))&&(a7 uM uO uQ uR 32 34 8 [] [(uW,6)] xC)))&&((a7 v4 wc wd vT 32 34 8 [] [(yU,6)] uN)&&(a7 wI wJ 12370 uR 32 33 8 [] [(xE,7)] xG)))&&(((a7 xY ym yn uR 32 32 5 [] [(PA,5)] a5)&&(a7 Gm Gn Go FU 2080 2080 10 [] Q9 zS))&&(a7 Gm Gn Go FU 32 32 10 [] [(DM,10)] DS)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tx:(((((a7 va vb vc vd 32 34 8 [] [(uW,6)] vg)&&(a7 vH vJ vK uR 32 34 8 [] [(wM,6)] vR))&&((a7 wi wk wl vT 32 34 8 [] [(wh,6)] wj)&&(a7 GO GP GQ wS vl GS 8 [] GR a5)))&&((a7 Oy Oz 45658 wp 2080 2208 8 [] OA zS)&&(a7 PV PW PX PY vv JH 10 [] PZ a5)))&&((a7 vQ vS 14406 vT 32 33 8 [] [(vD,7)] vR)&&(a7 vW vY vZ uK 0 0 5 [] aS vX)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ty:((((((a7 va vb vc vd 32 34 8 [] [(uW,6)] uN)&&(a7 v4 wc wd vT 32 34 8 [] [(v3,6)] v5))&&(a7 wm wn wo wp vv LL 9 [] LK vO))&&(((a7 Kk Kl Km CP DQ OF 10 [] OE zS)&&(a7 PC PD PE vt 2080 2209 8 [] P6 vj))&&(a7 De Df 14418 vt vv CK 8 [] Dg a5)))&&(((a7 wI wJ 12370 uR 32 33 7 [] [(v3,6)] zS)&&(a7 KQ KR KS KT vl zU 8 [] KU uJ))&&(a7 Lo Lp Lq Lr wU Fx 11 [aM,aI,aH,aG,aE] Nq uU)))&&(((a7 Gm Gn Go FU 2080 2080 10 [] Q9 vf)&&(a7 Gm Gn Go FU 32 32 10 [] [(wP,10)] vO))&&(a7 Gm Gn Go FU 2080 2080 10 [] Q8 vX)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tz:(((((a7 yF yG yH wp wU yJ 9 [] yI vj)&&(a7 uM uO uQ uR vl vm 8 [] vk uJ))&&(((a7 vq vr vs vt vv vw 10 [] vu uU)&&(a7 QX QY QZ wS 32 32 7 [] [(Ny,7)] a5))&&(a7 Ag Ah Ai wS vv CK 8 [] GI a5)))&&(((a7 JD JE JF vt 2080 2145 8 [] P4 vj)&&(a7 PC PD PE vt 32 33 7 [] [(PB,6)] a5))&&(a7 DM DN DO vt zD Pt 8 [] Ps a5)))&&(((a7 vQ vS 14406 vT vl zU 8 [] FW vg)&&(a7 P1 P2 P3 PY wU Qx 12 [aK,aJ,aI,aE] Qw xC))&&(a7 uM uO uQ uR 32 32 6 [] [(uI,6)] a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TA:(((((((a7 LS LT LU CP wU Fx 11 [aG,aR,aQ,aO,aM] Mn Ma)&&(a7 vQ vS 14406 vT 32 33 8 [] [(uI,7)] xG))&&(a7 Dj Dk Dl wS 32 32 8 [] [(Dh,8)] vG))&&(a7 An Ao Ap vC vv B7 11 [aH,aE,aQ,aO,aM] A3 v5))&&((((a7 LS LT LU CP wU Fx 11 [aR,aQ,aO,aM] Mm LY)&&(a7 zV 83329 12374 vT 2080 2145 8 [] HA xG))&&(a7 NH NI NJ wp Al Am 9 [] NK vO))&&(a7 Et Eu Ev vC vv Ez 10 [aQ,aO,aM,aL] Ey xI)))&&((((a7 CG CH CI wS vv CK 9 [] CJ uJ)&&(a7 JP vS 47694 JQ 32 32 8 [] [(vQ,8)] vf))&&(a7 GO GP GQ wS DQ Kf 9 [] Ke vO))&&(a7 Fj Fk Fl vC vv B7 11 [aM,aJ,aI,aG,aE] Fp vR)))&&((((a7 Gm Gn Go FU 32 32 10 [] [(wP,10)] xB)&&(a7 Gm Gn Go FU 2080 2080 10 [] Q7 uJ))&&(a7 wP wQ wR wS 32 32 9 [aJ,aH,aG] [(vQ,9)] xG))&&(a7 wP wQ wR wS 32 32 9 [aH,aG] [(zF,9)] EC)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TB:(((((((a7 vQ vS 14406 vT vv vw 7 [] Ad a5)&&(a7 vq vr vs vt vv vw 10 [] xD wZ))&&(a7 Et Eu Ev vC wU Pp 9 [] Po a5))&&(a7 wW vE 39500 uR 32 33 8 [] [(vD,7)] wX))&&((((a7 P1 P2 P3 PY wU LI 12 [aM,aK,aJ,aI,aE] Qy vR)&&(a7 wm wn wo wp vv zO 9 [] LN JL))&&(a7 uM uO uQ uR 32 33 8 [] [(uI,7)] vg))&&(a7 vH vJ vK uR 32 33 8 [] [(vF,7)] vI)))&&((((a7 G3 G4 G5 CP Al G7 9 [] G6 a5)&&(a7 Qr Qs Qt wS vv B7 8 [] QJ zS))&&(a7 xL xM xN vT 2080 2145 8 [] xO zP))&&(a7 wW vE 39500 uR 32 32 6 [] [(vD,6)] a5)))&&((((a7 Ag Ah Ai wS Al Am 9 [] Aj vj)&&(a7 Cw Cx CE uR 32 32 7 [] [(Ab,7)] xB))&&(a7 Hf Hg Hh vt 32 32 8 [] [(He,8)] vX))&&(a7 EP wk EQ uZ 0 0 5 [] aS a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TC:(((((((a7 zW zX 6228 uR 32 32 7 [] [(vD,7)] uJ)&&(a7 vH vJ vK uR 2080 2145 8 [] EM xI))&&(a7 vH vJ vK uR 32 33 7 [] [(vF,6)] uJ))&&(a7 wP wQ wR wS vv EO 9 [] EN vX))&&((((a7 HP HQ HR wS 32 32 8 [] [(yB,8)] vj)&&(a7 uM uO uQ uR 32 33 7 [] [(uI,6)] vX))&&(a7 IM IN IP IQ vv Ez 12 [aE,aQ,aP,aO,aM] IU v5))&&(a7 An Ao Ap vC vv A0 11 [aE,aQ,aO,aM] Ar vg)))&&((((a7 v4 wc wd vT 32 33 7 [] [(v3,6)] zS)&&(a7 xY ym yn uR 32 33 7 [] [(xX,6)] xZ))&&(a7 FQ FR FT FU vl wE 11 [] FV FM))&&(a7 MQ MR MS wS wU yJ 10 [] Nb wZ)))&&((((a7 Gj Gl EQ wu 32 33 7 [] [(Gi,6)] Gk)&&(a7 yF yG yH wp 32 32 8 [] [(Er,8)] xB))&&(a7 uM uO uQ uR 2080 2145 8 [] uS uN))&&(a7 wW vE 39500 uR 32 32 7 [] [(vD,7)] FZ)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TD:(((((((a7 wW vE 39500 uR 32 32 7 [] [(vD,7)] uJ)&&(a7 IM IN IP IQ wU IT 12 [aQ,aP,aO,aM] IS xG))&&(a7 C1 Da Dc vd 32 32 7 [] [(C0,7)] xB))&&(a7 DM DN DO vt EH EI 9 [aJ,aH,aG] EG xG))&&((((a7 GY GZ G2 wS 32 32 7 [] [(GX,7)] a5)&&(a7 zW zX 6228 uR 32 32 6 [] [(vD,6)] a5))&&(a7 C1 Da Dc vd 32 32 6 [] [(C0,6)] a5))&&(a7 Fj Fk Fl vC vv Fo 11 [aJ,aI,aG,aE] Fn xC)))&&((((a7 xL xM xN vT 32 32 7 [] [(uL,7)] vj)&&(a7 vD vE 6212 uK 0 0 6 [] aS uJ))&&(a7 uI 16769 12358 uK 0 0 6 [] aS uJ))&&(a7 wi wk wl vT 32 32 6 [] [(EP,6)] a5)))&&((((a7 wI wJ 12370 uR 32 32 7 [] [(xE,7)] vj)&&(a7 An Ao Ap vC wU yv 11 [aQ,aO,aM] Aq xG))&&(a7 wP wQ wR wS wU yJ 10 [] NZ vR))&&(a7 uI 16769 12358 uK 0 0 5 [] aS a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TE:(((((((a7 IF IG IH Hb 32 33 7 [] [(uI,6)] a5)&&(a7 vD vE 6212 uK 0 0 5 [] aS a5))&&(a7 JD JE JF vt 32 32 7 [] [(Eg,7)] a5))&&(a7 vW vY vZ uK 0 0 5 [] aS xB))&&((((a7 yF yG yH wp 32 32 7 [] [(xL,7)] a5)&&(a7 wI wJ 12370 uR 32 32 6 [] [(xE,6)] a5))&&(a7 Lo Lp Lq Lr wU Np 11 [aI,aH,aG,aE] No K4))&&(a7 Gd Gf Gg Gh 0 0 5 [] aS vf)))&&((((a7 xL xM xN vT 32 32 6 [] [(xK,6)] a5)&&(a7 uW uX uY uZ 0 0 5 [] aS uJ))&&(a7 wP wQ wR wS 32 32 9 [aG] [(vQ,9)] CR))&&(a7 wP wQ wR wS 32 32 9 [] [(vQ,9)] CQ)))&&((((a7 Gm Gn Go FU 32 32 10 [] [(Ag,10)] vj)&&(a7 P9 Qa Qb Lr 32 32 10 [aM,aK,aJ,aI,aH] [(JD,10)] wX))&&(a7 P9 Qa Qb Lr 32 33 10 [aK,aJ,aI,aH] [(OU,9)] uN))&&(a7 P9 Qa Qb Lr 32 33 10 [aJ,aI,aH] [(QQ,9)] IC)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TF:(((((((a7 P9 Qa Qb Lr 32 33 10 [aI,aH] [(Eg,9)] EC)&&(a7 P9 Qa Qb Lr 32 33 10 [aH] [(wr,9)] OM))&&(a7 P9 Qa Qb Lr 32 32 10 [] [(JD,10)] CR))&&(a7 P1 P2 P3 PY 2080 2080 11 [] QP vG))&&((((a7 P1 P2 P3 PY 2080 2080 11 [] QH zS)&&(a7 PF PG PH FU 32 32 10 [] [(Jz,10)] zS))&&(a7 P1 P2 P3 PY 32 32 11 [] [(P9,11)] vO))&&(a7 P9 Qa Qb Lr 2080 2080 10 [] QG vO)))&&((((a7 P1 P2 P3 PY 2080 2080 11 [] QF D9)&&(a7 Qi Ec Qj FU 32 32 10 [] [(Eb,10)] D9))&&(a7 P1 P2 P3 PY 32 32 11 [] [(QD,11)] xB))&&(a7 PF PG PH FU 2080 2080 10 [] QC vj)))&&((((a7 P1 P2 P3 PY 32 33 12 [aJ,aI,aE] [(Qi,11)] Nl)&&(a7 P1 P2 P3 PY 32 33 12 [aI,aE] [(Qe,11)] DD))&&(a7 P1 P2 P3 PY 32 33 12 [aE] [(Qe,11)] Fm))&&(a7 P1 P2 P3 PY 32 33 12 [] [(Qe,11)] CR)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TG:(((((((a7 Qr Qs Qt wS 2080 2080 8 [] Qu vX)&&(a7 Qi Ec Qj FU 32 32 10 [] [(Eb,10)] vf))&&(a7 Qe Qf Qg CP 2080 2080 10 [] Qh vf))&&(a7 P1 P2 P3 PY 32 32 11 [] [(P9,11)] vj))&&((((a7 P9 Qa Qb Lr 32 33 10 [aI,aH,aP,aO,aM] [(OU,9)] v5)&&(a7 P9 Qa Qb Lr 32 33 10 [aH,aP,aO,aM] [(OU,9)] Os))&&(a7 P9 Qa Qb Lr 32 32 10 [aP,aO,aM] [(JD,10)] vg))&&(a7 P9 Qa Qb Lr 32 33 10 [aO,aM] [(wr,9)] HD)))&&((((a7 P9 Qa Qb Lr 32 32 10 [aM] [(JD,10)] yL)&&(a7 P9 Qa Qb Lr 32 33 10 [] [(wr,9)] yK))&&(a7 v4 wc wd vT 32 32 6 [] [(yU,6)] vj))&&(a7 wr uX wt wu 32 34 8 [] [(uW,6)] HD)))&&((((a7 P1 P2 P3 PY 32 32 11 [] [(wz,11)] uJ)&&(a7 PJ Fk PK PL 32 32 12 [] [(Fj,12)] vf))&&(a7 O7 Pa Pb CP 2080 2080 10 [] Pj vG))&&(a7 O7 Pa Pb CP 2080 2080 10 [] Pi JL)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TH:(((((((a7 O7 Pa Pb CP 2080 2080 10 [] Ph vO)&&(a7 O7 Pa Pb CP 32 32 10 [] [(vq,10)] vo))&&(a7 O7 Pa Pb CP 32 32 10 [] [(NL,10)] zS))&&(a7 EV EW EX wp 32 32 9 [] [(wN,9)] zS))&&((((a7 O7 Pa Pb CP 32 32 10 [] [(wm,10)] vf)&&(a7 O7 Pa Pb CP 32 32 10 [] [(NL,10)] vX))&&(a7 FQ FR FT FU 32 33 10 [aM,aK,aJ,aI,aH] [(OU,9)] FZ))&&(a7 FQ FR FT FU 32 33 10 [aK,aJ,aI,aH] [(v4,9)] uN)))&&((((a7 FQ FR FT FU 32 33 10 [aJ,aI,aH] [(OR,9)] IC)&&(a7 FQ FR FT FU 32 33 10 [aI,aH] [(OQ,9)] EC))&&(a7 FQ FR FT FU 32 33 10 [aH] [(OL,9)] OM))&&(a7 FQ FR FT FU 32 33 10 [] [(OL,9)] CR)))&&((((a7 v4 wc wd vT 32 32 6 [] [(yU,6)] uJ)&&(a7 wr uX wt wu 32 34 8 [] [(uW,6)] yK))&&(a7 OO OP 45642 uR 32 34 8 [] [(ON,6)] EC))&&(a7 wr uX wt wu 32 34 8 [] [(uW,6)] CR)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TI:(((((((a7 Ov Ow Ox IQ 32 32 12 [] [(An,12)] vj)&&(a7 Kp MD Ou CP 32 32 11 [] [(Kr,11)] MB))&&(a7 FA FB FC FD B9 Om 12 [aR,aQ,aO,aL] Ol uN))&&(a7 FA FB FC FD 32 33 12 [aQ,aO,aL] [(CM,11)] Ew))&&((((a7 FA FB FC FD 32 33 12 [aO,aL] [(CM,11)] KE)&&(a7 FA FB FC FD 32 33 12 [aL] [(CM,11)] JW))&&(a7 FA FB FC FD 32 32 12 [] [(An,12)] yK))&&(a7 Oh Oi Oj wS 32 32 9 [aI,aH,aG] [(zQ,9)] v5)))&&((((a7 Oh Oi Oj wS 32 32 9 [aH,aG] [(zQ,9)] HJ)&&(a7 Oh Oi Oj wS 32 32 9 [aG] [(zQ,9)] DD))&&(a7 Oh Oi Oj wS 32 32 9 [] [(zQ,9)] Ms))&&(a7 xL xM xN vT 32 33 8 [] [(xK,7)] CT)))&&((((a7 xL xM xN vT 32 33 8 [] [(uL,7)] CQ)&&(a7 xL xM xN vT 32 33 8 [] [(xK,7)] Ms))&&(a7 zJ zK zL zM 32 32 9 [] [(zH,9)] uJ))&&(a7 Od Oe Of JQ 32 32 9 [] [(DZ,9)] xB)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TJ:(((((((a7 vz vA vB vC 32 32 11 [] [(vx,11)] wZ)&&(a7 NU yq NV FU 32 32 11 [] [(yp,11)] xI))&&(a7 Fj Fk Fl vC 32 32 11 [] [(CG,11)] NS))&&(a7 NA NB NC vT 32 32 7 [] [(EZ,7)] vO))&&((((a7 wI wJ 12370 uR 32 32 7 [] [(xE,7)] uJ)&&(a7 Lo Lp Lq Lr 32 33 11 [aH,aG,aE] [(Li,10)] Nn))&&(a7 Lo Lp Lq Lr 32 33 11 [aG,aE] [(vq,10)] Nl))&&(a7 Lo Lp Lq Lr 32 33 11 [aE] [(vq,10)] Nk)))&&((((a7 Lo Lp Lq Lr 32 33 11 [] [(vq,10)] IC)&&(a7 va vb vc vd 32 32 6 [] [(uW,6)] vj))&&(a7 wr uX wt wu 32 32 6 [] [(uW,6)] vj))&&(a7 Nc Nd Nf L3 32 32 9 [] [(DZ,9)] xB)))&&((((a7 MW MX MY CP 32 32 11 [] [(MU,11)] wZ)&&(a7 MW MX MY CP 32 32 11 [] [(MU,11)] uU))&&(a7 LS LT LU CP 2080 2080 10 [] Mw vo))&&(a7 Dj Dk Dl wS 32 32 9 [] [(Dh,9)] D9)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TK:(((((((a7 LS LT LU CP 2080 2080 10 [] Mv zS)&&(a7 Ag Ah Ai wS 32 32 9 [aH,aG,aE] [(wI,9)] v5))&&(a7 Ag Ah Ai wS 32 32 9 [aE] [(zF,9)] Ms))&&(a7 Ag Ah Ai wS 32 32 9 [] [(zF,9)] EC))&&((((a7 vQ vS 14406 vT 32 33 8 [] [(vD,7)] DC)&&(a7 vQ vS 14406 vT 32 33 8 [] [(uI,7)] D6))&&(a7 LS LT LU CP 2080 2080 10 [] Mr vX))&&(a7 LS LT LU CP 32 33 11 [aQ,aO,aM] [(GG,10)] Ml)))&&((((a7 LS LT LU CP 32 33 11 [aO,aM] [(Kr,10)] Mk)&&(a7 LS LT LU CP 32 33 11 [aM] [(Kr,10)] Ls))&&(a7 LS LT LU CP 32 33 11 [] [(Kr,10)] JX))&&(a7 L0 L1 L2 L3 32 32 8 [] [(wN,8)] vj)))&&((((a7 LS LT LU CP 32 32 10 [] [(Kr,10)] vO)&&(a7 Ag Ah Ai wS 32 32 9 [aQ,aM,aL] [(zF,9)] vR))&&(a7 Ag Ah Ai wS 32 32 9 [aM,aL] [(zY,9)] KG))&&(a7 Ag Ah Ai wS 32 32 9 [aL] [(zV,9)] JW)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TL:(((((((a7 Ag Ah Ai wS 32 32 9 [] [(zV,9)] yL)&&(a7 zV 83329 12374 vT 32 34 8 [] [(uI,6)] JW))&&(a7 zV 83329 12374 vT 32 33 8 [] [(uI,7)] yL))&&(a7 LS LT LU CP 32 32 10 [] [(wm,10)] xB))&&((((a7 wm wn wo wp 32 32 9 [] [(vn,9)] vo)&&(a7 wm wn wo wp 32 32 9 [] [(vL,9)] zS))&&(a7 wm wn wo wp 32 32 9 [aR,aP,aO] [(JS,9)] wj))&&(a7 wm wn wo wp 32 32 9 [aP,aO] [(vL,9)] Ew)))&&((((a7 wm wn wo wp 32 32 9 [aO] [(vL,9)] JX)&&(a7 wm wn wo wp 32 32 9 [] [(JS,9)] JW))&&(a7 vH vJ vK uR 32 34 8 [] [(wM,6)] DD))&&(a7 vH vJ vK uR 32 34 8 [] [(wM,6)] CR)))&&((((a7 Et Eu Ev vC 32 32 10 [aE,aR,aO,aM,aL] [(y4,10)] Gc)&&(a7 Et Eu Ev vC 32 33 10 [aR,aO,aM,aL] [(v4,9)] Hi))&&(a7 Et Eu Ev vC 32 32 10 [aM,aL] [(y4,10)] KG))&&(a7 Et Eu Ev vC 32 32 10 [aL] [(D7,10)] KE)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TM:(((((((a7 Et Eu Ev vC 32 32 10 [] [(y4,10)] yM)&&(a7 Lo Lp Lq Lr 32 33 10 [aG,aE,aR,aP,aM] [(Fd,9)] vR))&&(a7 Lo Lp Lq Lr 32 33 10 [aE,aR,aP,aM] [(Fd,9)] xZ))&&(a7 Lo Lp Lq Lr 32 32 10 [aR,aP,aM] [(Lc,10)] wX))&&((((a7 Lo Lp Lq Lr 32 32 10 [aP,aM] [(Lc,10)] DC)&&(a7 Lo Lp Lq Lr 32 32 10 [aM] [(vq,10)] Ls))&&(a7 Lo Lp Lq Lr 32 32 10 [] [(K8,10)] JW))&&(a7 K9 La Lb vt 32 32 9 [] [(wx,9)] vo)))&&((((a7 K1 K2 K3 wC 32 32 10 [aH,aE,aP,aO,aL] [(IF,10)] K4)&&(a7 K1 K2 K3 wC 32 33 10 [aE,aP,aO,aL] [(uM,9)] xC))&&(a7 K1 K2 K3 wC 32 32 10 [aP,aO,aL] [(IF,10)] uN))&&(a7 K1 K2 K3 wC 32 32 10 [aO,aL] [(KP,10)] JX)))&&((((a7 K1 K2 K3 wC 32 33 10 [aL] [(Hd,9)] JW)&&(a7 K1 K2 K3 wC 32 32 10 [] [(KN,10)] yK))&&(a7 Hd 16769 45646 vd 32 32 6 [] [(uI,6)] vO))&&(a7 Hd 16769 45646 vd 32 34 8 [] [(uI,6)] JW)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TN:(((((((a7 KN uO KO Hb 32 32 9 [] [(uM,9)] vj)&&(a7 KI KJ KK CP 32 33 10 [aR,aO,aM] [(FX,9)] Hi))&&(a7 KI KJ KK CP 32 32 10 [aO,aM] [(Ft,10)] Ee))&&(a7 KI KJ KK CP 32 33 10 [aM] [(KD,9)] KG))&&((((a7 KI KJ KK CP 32 32 10 [] [(Fy,10)] KE)&&(a7 KD Gf KF uR 32 34 8 [] [(Gd,6)] KE))&&(a7 Ft Fu Fv vt 32 32 9 [] [(vH,9)] vG))&&(a7 IM IN IP IQ 2080 2080 11 [] Kq vf)))&&((((a7 HX Ah HY CP 32 32 10 [] [(Ag,10)] vf)&&(a7 IM IN IP IQ 2080 2145 11 [] Ko vX))&&(a7 IM IN IP IQ 2080 2080 11 [] Kn uJ))&&(a7 Kk Kl Km CP 32 32 10 [] [(IK,10)] uJ)))&&((((a7 IM IN IP IQ 2080 2080 11 [] Kj vO)&&(a7 Kg Kh Ki CP 32 32 10 [] [(Jz,10)] vO))&&(a7 GT GU GV vC 32 32 10 [] [(GO,10)] vO))&&(a7 xL xM xN vT 32 32 7 [] [(uL,7)] uJ)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TO:(((((((a7 IM IN IP IQ 32 32 11 [] [(IX,11)] xB)&&(a7 IX IY IZ FU 2080 2080 10 [] J0 vO))&&(a7 JD JE JF vt 32 32 9 [] [(Eg,9)] vO))&&(a7 IX IY IZ FU 32 32 10 [] [(Jz,10)] zS))&&((((a7 IX IY IZ FU 32 32 10 [aG,aE,aP,aO,aL] [(JI,10)] xC)&&(a7 IX IY IZ FU 32 32 10 [aE,aP,aO,aL] [(Jz,10)] wj))&&(a7 IX IY IZ FU 32 32 10 [aP,aO,aL] [(IF,10)] uN))&&(a7 IX IY IZ FU 32 32 10 [aO,aL] [(Jz,10)] JX)))&&((((a7 IX IY IZ FU 32 32 10 [aL] [(Jz,10)] JW)&&(a7 IX IY IZ FU 32 32 10 [] [(Jz,10)] yK))&&(a7 Hd 16769 45646 vd 32 32 6 [] [(uI,6)] xB))&&(a7 y4 zA zB wS 32 32 9 [] [(Eg,9)] vO)))&&((((a7 IX IY IZ FU 32 32 10 [] [(JI,10)] vf)&&(a7 IX IY IZ FU 2080 2080 10 [] JB vj))&&(a7 IX IY IZ FU 32 32 10 [] [(Jz,10)] vX))&&(a7 IX IY IZ FU 32 32 10 [] [(IF,10)] uJ)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TP:(((((((a7 IM IN IP IQ 32 33 12 [aP,aO,aM] [(GT,11)] yM)&&(a7 IM IN IP IQ 32 33 12 [aO,aM] [(GT,11)] HD))&&(a7 IM IN IP IQ 32 33 12 [aM] [(GT,11)] yL))&&(a7 IM IN IP IQ 32 33 12 [] [(GT,11)] yK))&&((((a7 IF IG IH Hb 32 32 9 [aK,aH,aG] [(Hd,9)] xG)&&(a7 IF IG IH Hb 32 32 9 [aH,aG] [(IB,9)] IC))&&(a7 IF IG IH Hb 32 32 9 [aG] [(Hd,9)] CR))&&(a7 IF IG IH Hb 32 32 9 [] [(Hd,9)] CQ)))&&((((a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] CR)&&(a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] CQ))&&(a7 HT zX 39516 zM vv HV 8 [] HU uJ))&&(a7 Hf Hg Hh vt 32 32 8 [] [(yD,8)] vj)))&&((((a7 y4 zA zB wS 32 32 9 [aI,aH,aE] [(v4,9)] v5)&&(a7 y4 zA zB wS 32 32 9 [aH,aE] [(Eg,9)] HJ))&&(a7 y4 zA zB wS 32 32 9 [aE] [(v4,9)] DD))&&(a7 y4 zA zB wS 32 32 9 [] [(Eg,9)] EC)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TQ:(((((((a7 v4 wc wd vT 32 34 8 [] [(v3,6)] EC)&&(a7 GO GP GQ wS 32 32 9 [aP,aO,aM] [(zF,9)] xG))&&(a7 GO GP GQ wS 32 32 9 [aO,aM] [(Hd,9)] HD))&&(a7 GO GP GQ wS 32 32 9 [aM] [(Hd,9)] yL))&&((((a7 GO GP GQ wS 32 32 9 [] [(Hd,9)] yK)&&(a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] HD))&&(a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] yL))&&(a7 Hd 16769 45646 vd 32 33 8 [] [(uI,7)] yK)))&&((((a7 GT GU GV vC 32 32 10 [] [(Ag,10)] vj)&&(a7 Hd 16769 45646 vd 32 32 7 [] [(uI,7)] vj))&&(a7 G8 vE Ha Hb 32 32 8 [] [(wW,8)] uJ))&&(a7 GT GU GV vC 2080 2080 9 [] GW a5)))&&((((a7 Ag Ah Ai wS 32 32 9 [aJ,aG,aE] [(yQ,9)] vg)&&(a7 Ag Ah Ai wS 32 32 9 [aG,aE] [(zF,9)] DD))&&(a7 Ag Ah Ai wS 32 32 9 [aE] [(zV,9)] CS))&&(a7 Ag Ah Ai wS 32 32 9 [] [(zV,9)] CR)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TR:(((((((a7 vQ vS 14406 vT 32 33 8 [] [(uI,7)] yL)&&(a7 zV 83329 12374 vT 32 34 8 [] [(uI,6)] CS))&&(a7 zV 83329 12374 vT 32 33 8 [] [(uI,7)] CR))&&(a7 FA FB FC FD 32 32 12 [aE,aQ,aO,aM,aL] [(Fj,12)] vI))&&((((a7 FA FB FC FD B9 FG 12 [aQ,aO,aM,aL] FE xI)&&(a7 FA FB FC FD 32 33 12 [aO,aM,aL] [(CM,11)] Ee))&&(a7 FA FB FC FD 32 33 12 [aM,aL] [(CM,11)] DC))&&(a7 FA FB FC FD 32 33 12 [aL] [(CM,11)] Ew)))&&((((a7 FA FB FC FD 32 32 12 [] [(An,12)] D6)&&(a7 Fj Fk Fl vC 32 33 11 [aI,aG,aE] [(wP,10)] DD))&&(a7 Fj Fk Fl vC 32 33 11 [aG,aE] [(Eb,10)] Fm))&&(a7 Fj Fk Fl vC 32 33 11 [aE] [(wP,10)] CS)))&&((((a7 Fj Fk Fl vC 32 33 11 [] [(Eb,10)] CR)&&(a7 wP wQ wR wS 32 32 9 [] [(wN,9)] zS))&&(a7 DM DN DO vt 32 32 9 [aH,aG] [(zY,9)] EC))&&(a7 DM DN DO vt 32 32 9 [aG] [(zW,9)] CR)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TS:(((((((a7 DM DN DO vt 32 32 9 [] [(zW,9)] CQ)&&(a7 zW zX 6228 uR 32 34 8 [] [(vD,6)] D6))&&(a7 zW zX 6228 uR 32 33 8 [] [(vD,7)] CQ))&&(a7 Et Eu Ev vC 32 32 10 [aE,aQ,aO,aM,aL] [(Eb,10)] vI))&&((((a7 Et Eu Ev vC 32 33 10 [aO,aM,aL] [(Dh,9)] Ee)&&(a7 Et Eu Ev vC 32 32 10 [aM,aL] [(Eb,10)] DC))&&(a7 Et Eu Ev vC 32 32 10 [aL] [(D7,10)] Ew))&&(a7 Et Eu Ev vC 32 33 10 [] [(DZ,9)] D6)))&&((((a7 Eb Ec Ed wp 32 32 9 [] [(DZ,9)] D9)&&(a7 DM DN DO vt 32 32 9 [aJ,aG,aE] [(DE,9)] vg))&&(a7 DM DN DO vt 32 32 9 [aG,aE] [(zY,9)] DD))&&(a7 DM DN DO vt 32 32 9 [aE] [(zW,9)] CS)))&&((((a7 DM DN DO vt 32 32 9 [] [(zW,9)] CR)&&(a7 zW zX 6228 uR 32 33 8 [] [(vD,7)] DC))&&(a7 zW zX 6228 uR 32 34 8 [] [(vD,6)] CS))&&(a7 zW zX 6228 uR 32 33 8 [] [(vD,7)] CR)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TT:(((((((a7 CM CN CO CP 32 32 10 [] [(CG,10)] vG)&&(a7 CG CH CI wS 32 32 9 [aI,aH,aE] [(uM,9)] zP))&&(a7 CG CH CI wS 32 32 9 [aH,aE] [(uM,9)] CT))&&(a7 CG CH CI wS 32 32 9 [aE] [(vQ,9)] CS))&&((((a7 CG CH CI wS 32 32 9 [] [(vQ,9)] CQ)&&(a7 uM uO uQ uR 32 34 8 [] [(uI,6)] CS))&&(a7 vQ vS 14406 vT 32 33 8 [] [(uI,7)] CR))&&(a7 vQ vS 14406 vT 32 33 8 [] [(uI,7)] CQ)))&&((((a7 CM CN CO CP 32 32 10 [] [(CG,10)] xB)&&(a7 wW vE 39500 uR 32 32 7 [] [(vD,7)] vO))&&(a7 An Ao Ap vC 32 33 11 [aO,aM] [(yw,10)] yM))&&(a7 An Ao Ap vC 32 33 11 [aM] [(yw,10)] yL)))&&((((a7 An Ao Ap vC 32 33 11 [] [(yw,10)] yK)&&(a7 zV 83329 12374 vT 32 32 7 [] [(uI,7)] vj))&&(a7 y4 zA zB wS 32 32 9 [aQ,aO,aM] [(yQ,9)] xG))&&(a7 y4 zA zB wS 32 32 9 [aO,aM] [(va,9)] yM)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma TU:(((((a7 y4 zA zB wS 32 32 9 [aM] [(va,9)] yL)&&(a7 y4 zA zB wS 32 32 9 [] [(va,9)] yK))&&(((a7 xL xM xN vT 32 32 7 [] [(xK,7)] vX)&&(a7 va vb vc vd 32 34 8 [] [(uW,6)] yL))&&(a7 va vb vc vd 32 34 8 [] [(uW,6)] yK)))&&((a7 yz yA 10262 uR 32 32 7 [] [(vF,7)] vG)&&(a7 xR xS xT uR 32 32 7 [] [(uL,7)] vj)))&&(((a7 yw yx yy wS 32 32 9 [] [(uM,9)] vj)&&(a7 wW vE 39500 uR 32 32 7 [] [(vD,7)] xG))&&(a7 vz vA vB vC 32 32 11 [] [(vx,11)] uU)))=AC:=by decide +kernel
lemma aT:U uI uJ 6:=aD (O (H (H Rv))) (O (H (H Rz))) a6 (E (E TD))
lemma aU:U uL uJ 6:=a4 (O (H (H RK))) aT
lemma aV:U uM uN 8:=aD (N (H (H Rv))) (N (H (H Rz))) (I (b9 (N (H (H RK))) aT) (I (b9 (N (H (H RK))) aU) a6)) (E (G TC))
lemma aW:U uT uU 8:=a4 (O (F (H RK))) aV
lemma aX:U uW uJ 5:=aD (O (F (H Rv))) (O (F (H Rz))) a6 (F (E TE))
lemma aZ:U va uN 8:=aD (N (F (H Rv))) (N (F (H Rz))) (I (b9 (N (H (H RK))) aX) a6) (O (O (H Ty)))
lemma a8:U ve uU 8:=a4 (N (F (H RK))) aZ
lemma bA:U uW vf 5:=a4 (O (E (H RK))) aX
lemma bB:U va vg 8:=aD (N (F (H Rv))) (N (F (H Rz))) (I (b9 (N (E (H RK))) bA) a6) (O (H Tx))
lemma b3:U vh uU 8:=a4 (O (G (H RK))) bB
lemma b5:U uI vj 6:=a4 (N (G (H RK))) aT
lemma b7:U uL vj 6:=a4 (O (H (F RK))) aT
lemma c9:U uW vj 5:=a4 (N (H (F RK))) aX
lemma da:U uM vj 8:=aD (N (H (H Rv))) (O (E (H Rz))) (I b5 (I b7 (I c9 a6))) Sb
lemma db:U vn vo 8:=a4 (O (F (F RK))) da
lemma dc:U vq uU 10:=aD (O (E (H Rv))) (N (E (H Rz))) (aC aW a8 b3 (b9 (N (F (F RK))) db) a6) (O (O (F Tz)))
lemma df:U vD uJ 6:=aD (O (G (H Rv))) (N (G (H Rz))) a6 (F (E TD))
lemma dg:U vF vG 6:=a4 (N (E (F RK))) df
lemma dh:U vH vI 8:=aD (N (G (H Rv))) (O (H (F Rz))) (I (b9 (O (G (F RK))) dg) a6) (G (F TB))
lemma dj:U vD vO 6:=a4 (O (H (E RK))) df
lemma dk:U vQ vR 8:=aD (O (H (F Rv))) (N (H (F Rz))) (I (b9 (N (H (E RK))) dj) a6) (O (G Tx))
lemma dm:U vW vX 5:=aD (N (H (F Rv))) (O (F (F Rz))) a6 (N (G Tx))
lemma dn:U v3 vj 5:=a4 (N (F (E RK))) dm
lemma dp:U v4 v5 8:=aD (O (F (F Rv))) (N (F (F Rz))) (I (b9 (O (E (E RK))) dn) a6) (N (O (H Ty)))
lemma dr:U wf vO 5:=aD (N (F (F Rv))) (O (E (F Rz))) a6 (N (G Tt))
lemma ds:U wh vX 5:=a4 (O (G (E RK))) dr
lemma dw:U wr uN 8:=aD (O (G (F Rv))) (N (G (F Rz))) (I (b9 (N (H (H RK))) aX) a6) (H Tu)
lemma dz:U wx vo 8:=a4 (N (F (G RK))) da
lemma ec:U wI v5 8:=aD (O (H (E Rv))) (N (H (E Rz))) (I (b9 (O (E (E RK))) dn) a6) Sd
lemma ee:U wM vf 5:=a4 (N (G (G RK))) dm
lemma ef:U vH vR 8:=aD (N (G (H Rv))) (O (F (E Rz))) (I (b9 (O (H (H RL))) ee) a6) (N (H Tx))
lemma ei:U wW wX 8:=aD (O (F (E Rv))) (O (E (E Rz))) (I (b9 (N (F (H RL))) dj) a6) (G (H TB))
lemma el:U uW xB 5:=a4 (O (G (H RL))) aX
lemma em:U uM xC 8:=aD (N (H (H Rv))) (N (E (E Rz))) (I (b9 (N (G (H RL))) el) a6) (N (F Tw))
lemma ep:U vq wZ 10:=aD (O (E (H Rv))) (O (G (E Rz))) (aC (a4 (O (E (H RL))) ei) (a4 (N (E (H RL))) ei) (a4 (O (H (F RL))) em) (a4 (N (H (F RL))) bB) a6) (F (H TB))
lemma er:U xE uJ 6:=a4 (O (F (F RL))) aT
lemma es:U wI xG 8:=aD (O (H (E Rv))) (N (G (E Rz))) (I (b9 (N (F (F RL))) er) a6) (N (E Tw))
lemma eu:U xK vj 6:=a4 (N (E (F RL))) df
lemma ev:U xL xG 8:=aD (N (F (E Rv))) (O (H (G Rz))) (I (b9 (O (G (F RL))) b7) (I (b9 (O (G (F RL))) eu) a6)) (O (G Ts))
lemma ey:U xU xI 8:=a4 (O (H (E RL))) (aD (O (E (E Rv))) (N (H (G Rz))) (I (b9 (O (G (F RL))) b7) a6) (O (F Ts)))
lemma fb:U yo xI 7:=a4 (O (E (E RL))) (aD (N (E (E Rv))) (N (F (G Rz))) (I (b9 (N (F (E RL))) (a4 (O (F (E RL))) dm)) a6) (F (E TC)))
lemma fc:U yp xI 10:=aD (O (G (E Rv))) (O (E (G Rz))) (I (a4 (O (E (F RL))) es) (aC (a4 (N (G (F RL))) ev) ey (a4 (N (H (E RL))) (aD (O (F (E Rv))) (O (F (G Rz))) (I (b9 (N (F (F RL))) df) a6) (N (O (G TU))))) fb a6)) Se
lemma fd:U yw vj 9:=aD (N (G (E Rv))) (N (E (G Rz))) (I da a6) (O (O (G TU)))
lemma ff:U xL vj 7:=aD (N (F (E Rv))) (N (G (G Rz))) (I b7 a6) (H (E TD))
lemma fh:U yB vj 7:=a4 (N (E (E RL))) (aD (O (H (G Rv))) (O (H (H RA))) (I dg a6) (O (E TU)))
lemma fi:U xE vj 6:=a4 (O (G (E RL))) aT
lemma fj:U wI vj 7:=aD (O (H (E Rv))) (N (H (H RA))) (I fi a6) (H (G TD))
lemma fk:U yC vj 7:=a4 (N (G (E RL))) fj
lemma fl:U wW uJ 7:=aD (O (F (E Rv))) (O (F (G Rz))) (I df a6) (H (H TD))
lemma fm:U yD vj 7:=a4 (O (H (G RL))) fl
lemma fo:U yF vj 9:=aD (N (H (G Rv))) (O (F (H RA))) (I (aD (O (E (E Rv))) (O (G (G Rz))) (I b7 a6) (N (E TU))) (aC ff fh fk fm a6)) (O (H Tz))
lemma fr:U va yL 8:=aD (N (F (H Rv))) (N (F (H Rz))) (I (b9 (N (F (G RL))) (a4 (O (F (G RL))) aX)) a6) (N (O (F TU)))
lemma ft:U xK vX 6:=a4 (N (E (G RL))) df
lemma fu:U xL xZ 8:=aD (N (F (E Rv))) (N (F (H RA))) (I (b9 (N (F (E RL))) ft) (I (b9 (N (F (E RL))) dm) a6)) (O (G Tt))
lemma fv:U yQ xG 8:=a4 (O (G (G RL))) fu
lemma fw:U xL vX 7:=aD (N (F (E Rv))) (O (E (H RA))) (I ft a6) (O (O (F TU)))
lemma fx:U yQ vj 7:=a4 (N (G (G RL))) fw
lemma fy:U yS vj 7:=a4 (O (H (H RM))) fl
lemma fz:U yU vj 5:=a4 (N (H (H RM))) aX
lemma fB:U yV vj 5:=a4 (O (F (H RM))) dr
lemma fE:U uI a5 5:=aD (O (H (H Rv))) (N (E (H RA))) a6 (G (G TD))
lemma fF:U yW a5 5:=a4 (N (F (H RM))) fE
lemma fG:U yY a5 5:=a4 (O (E (H RM))) fE
lemma fI:U y4 vj 9:=i7 (c5 aM (N (E (H RM))) (b8 (b4 (O (F (G Rv))) (O (G (H RA)))) (I (aD (N (F (H Rv))) (N (F (H Rz))) (I (b9 (N (H (G RL))) el) a6) (N (F TU))) a6) (N (H TU))) (c5 aO (O (G (H RM))) (b8 (b4 (O (F (G Rv))) (O (G (H RA)))) (I fr a6) (O (H TU))) (c5 aQ (N (G (H RM))) (b8 (b4 (O (F (G Rv))) (O (G (H RA)))) (I (a4 (O (E (G RL))) fr) a6) (G (G TT))) (c5 aE (O (H (F RM))) (b8 (b4 (O (F (G Rv))) (N (G (H RA)))) (I fv a6) (E (G TT))) (b8 (b4 (O (F (G Rv))) (O (H (F RA)))) (aC fx fy c9 fz (aC dn fB (c6 4031 (d9 fF)) (c6 4031 (d9 fG)) a6)) Sf)))))
lemma fQ:U vQ xG 8:=aD (O (H (F Rv))) (N (H (F RA))) (I (b9 (N (F (F RL))) aT) a6) (F (H TA))
lemma f6:U zF xG 8:=a4 (N (H (F RM))) fQ
lemma f7:U zH vj 8:=a4 (O (F (F RM))) da
lemma gb:U xL zP 8:=aD (N (F (E Rv))) (O (H (G Rz))) (I (b9 (O (E (F RM))) b7) (I (b9 (O (E (F RM))) eu) a6)) (E (E TB))
lemma gc:U yQ vg 8:=a4 (N (E (F RM))) gb
lemma gg:U zQ v5 8:=a4 (N (G (F RM))) fu
lemma gh:U vW zS 5:=a4 (O (H (E RM))) dm
lemma gi:U xL v5 8:=aD (N (F (E Rv))) (O (E (F RA))) (I (b9 (O (E (E RK))) eu) (I (b9 (N (H (E RM))) gh) (I (b9 (O (E (E RK))) fB) a6))) (H Tv)
lemma gj:U zV vj 7:=aD (O (E (G Rv))) (N (E (F RA))) (I b5 a6) (F (G TT))
lemma gk:U zW uJ 7:=aD (N (E (G Rv))) (O (G (F RA))) (I df a6) (H (H TC))
lemma gl:U zY vj 7:=a4 (O (F (E RM))) gk
lemma gm:U vD a5 5:=aD (O (G (H Rv))) (N (G (F RA))) a6 (F (H TE))
lemma gn:U vF a5 5:=a4 (N (F (E RM))) gm
lemma gp:U Ab a5 5:=a4 (O (E (E RM))) fE
lemma gq:U vQ a5 7:=aD (O (H (F Rv))) (O (H (E RA))) (aC gm gn fE gp a6) (H (H TB))
lemma gr:U zF a5 7:=a4 (N (E (E RM))) gq
lemma gu:U Ag vj 9:=aD (O (G (G Rv))) (N (H (E RA))) (I gj (I fh (aC fx fj gl (c6 4031 (d9 gr)) a6))) (H (G TB))
lemma gv:U An vj 11:=i7 (c5 aM (N (E (H RM))) (b8 (b4 (N (G (G Rv))) (O (F (E RA)))) (I (b9 (O (G (E RM))) fd) a6) (H (G TT))) (c5 aO (O (G (H RM))) (b8 (b4 (N (G (G Rv))) (O (F (E RA)))) (I (b9 (N (G (E RM))) fd) a6) (G (E TT))) (c5 aQ (N (G (H RM))) (b8 (b4 (N (G (G Rv))) (O (F (E RA)))) (I (b9 (O (H (G RM))) fd) a6) (E (E TT))) (c5 aE (O (H (F RM))) (b8 (b4 (N (G (G Rv))) (N (F (E RA)))) (I (b9 (O (G (F RL))) fd) (aC (b9 (O (G (F RL))) fo) (b9 (O (G (F RL))) fI) es f6 a6)) (F (G TD))) (c5 aH (N (H (G RM))) (b8 (b4 (N (G (G Rv))) (O (E (E RA)))) (aC (b9 (O (G (F RM))) (aD (N (F (G Rv))) (O (F (F RA))) (aC f7 fj fk dn a6) (E Tt))) (a4 (N (F (F RM))) ei) gc (aD (N (H (H Rv))) (N (F (F RA))) (I (b9 (O (G (F RM))) b5) a6) (E (F TB))) a6) (G (F TC))) (c5 aJ (O (F (G RM))) (b8 (b4 (N (G (G Rv))) (N (E (E RA)))) (aC gg dp gi ec a6) (G (H TA))) (b8 (b4 (N (G (G Rv))) (O (G (E RA)))) (I gu (I fo (aC fI da f7 gl (aC fm fy fi eu a6)))) Sg)))))))
lemma gw:U uM uJ 8:=aD (N (H (H Rv))) (O (E (H Rz))) (I aT (I aU (I aX a6))) (N (H Tz))
lemma gx:U wW vO 7:=aD (O (F (E Rv))) (O (F (G Rz))) (I dj a6) (F (E TT))
lemma gz:U Ab xB 6:=a4 (O (E (G RM))) aT
lemma gJ:U Cw xB 7:=aD (O (H (H Rw))) (N (G (E RA))) (I gz a6) (F (G TB))
lemma gS:U CG uJ 9:=aD (N (H (H Rw))) (O (H (G RA))) (aC gw (a4 (N (F (G RM))) gx) (a4 (N (E (G RM))) gJ) (c6 4094 (d9 gq)) a6) (H (E TA))
lemma gT:U CG xB 9:=a4 (O (G (G RM))) gS
lemma gU:U CM xB 10:=aD (O (F (H Rw))) (N (H (G RA))) (I gT a6) (H (E TT))
lemma gV:U vQ CQ 8:=aD (O (H (F Rv))) (N (H (F RA))) (I (b9 (N (G (G RM))) aT) a6) (G (F TT))
lemma gW:U vQ CR 8:=aD (O (H (F Rv))) (N (H (F RA))) (I (b9 (O (H (H RN))) aT) a6) (E (F TT))
lemma gY:U uM CS 8:=aD (N (H (H Rv))) (O (F (G RA))) (I (c6 4089 (d9 fE)) a6) (F (F TT))
lemma g0:U uM vX 7:=aD (N (H (H Rv))) (N (F (G RA))) (I (c6 4093 (d9 fE)) a6) (F (F TC))
lemma hD:U Ab vX 6:=a4 (N (F (H RN))) aT
lemma hE:U vF vX 6:=a4 (O (E (H RN))) df
lemma hV:U CG vX 9:=i7 (c5 aE (N (E (H RN))) (b8 (b4 (N (H (H Rw))) (O (E (G RA)))) (I gV a6) (H (F TT))) (c5 aH (O (G (H RN))) (b8 (b4 (N (H (H Rw))) (O (E (G RA)))) (I (a4 (N (H (H RN))) gW) a6) (G (H TT))) (c5 aI (N (G (H RN))) (b8 (b4 (N (H (H Rw))) (N (E (G RA)))) (I (a4 (O (F (H RN))) gY) a6) (E (H TT))) (c5 aL (O (H (F RN))) (b8 (b4 (N (H (H Rw))) (N (E (G RA)))) (I (b9 (O (E (F RM))) da) a6) (F (H TT))) (b8 (b4 (N (H (H Rw))) (O (G (G RA)))) (I g0 (aC hD hE (c6 4093 (d9 fE)) (c6 4093 (d9 gm)) a6)) Sh)))))
lemma hW:U CG vG 9:=a4 (N (H (F RN))) hV
lemma hZ:U CM vG 10:=aD (O (F (H Rw))) (N (H (G RA))) (I hW a6) (H (H TT))
lemma ia:U CW vG 9:=a4 (O (F (F RN))) hV
lemma ib:U CY a5 7:=a4 (N (F (F RN))) gq
lemma ic:U xE a5 5:=a4 (O (E (F RN))) fE
lemma ie:U wI a5 6:=aD (O (H (E Rv))) (N (G (G RA))) (I ic a6) (F (F TE))
lemma ii:U C0 a5 5:=a4 (O (G (F RN))) gm
lemma ij:U C1 a5 6:=aD (N (F (H Rw))) (O (H (H RB))) (I ii a6) (E (F TD))
lemma ik:U Dd a5 6:=a4 (N (G (F RN))) ij
lemma il:U De a5 8:=aD (O (E (H Rw))) (N (H (H RB))) (aC ib ie (a4 (N (E (F RN))) ie) ik a6) (N (F Ty))
lemma im:U Dh vG 7:=a4 (O (H (E RN))) g0
lemma ip:U Dj vG 8:=aD (N (E (H Rw))) (O (F (H RB))) (I im a6) (E (H TA))
lemma iq:U xH vG 7:=a4 (N (H (E RN))) fj
lemma ir:U Dm vG 5:=a4 (O (F (E RN))) dm
lemma it:U Dn vG 10:=aD (O (G (H Rw))) (N (F (H RB))) (I ia (I (c6 2047 (d9 il)) (aC ip iq (c6 2047 (d9 ik)) ir a6))) (N (F Tu))
lemma iu:U zW CR 8:=aD (N (E (G Rv))) (O (E (H RB))) (I (b9 (O (H (H RN))) df) a6) (G (G TS))
lemma iv:U zW CS 8:=aD (N (E (G Rv))) (N (E (H RB))) (I (c6 4089 (d9 gm)) a6) (E (G TS))
lemma iy:U C0 xB 6:=a4 (N (E (E RN))) df
lemma iB:U DG vf 6:=a4 (N (G (E RN))) df
lemma iC:U zW a5 6:=aD (N (E (G Rv))) (N (G (H RB))) (I gm a6) (F (F TD))
lemma iD:U DI a5 6:=a4 (O (H (G RN))) ij
lemma iE:U DJ a5 6:=a4 (N (H (G RN))) ij
lemma iF:U DK a5 5:=a4 (O (F (G RN))) gm
lemma iG:U DL a5 5:=a4 (N (F (G RN))) gm
lemma iH:U DM vf 9:=i7 (c5 aE (O (E (G RN))) (b8 (b4 (N (G (H Rw))) (O (H (F RB)))) (I iu a6) (H (G TS))) (c5 aG (N (E (G RN))) (b8 (b4 (N (G (H Rw))) (O (H (F RB)))) (I iv a6) (G (E TS))) (c5 aJ (O (G (G RN))) (b8 (b4 (N (G (H Rw))) (N (H (F RB)))) (I (a4 (O (E (E RN))) (aD (N (E (G Rv))) (O (E (H RB))) (I (b9 (N (F (E RN))) dj) a6) (F (G TS)))) a6) (E (E TS))) (c5 aL (N (G (G RN))) (b8 (b4 (N (G (H Rw))) (O (F (F RB)))) (I (a4 (O (G (E RN))) (aD (N (F (H Rw))) (O (G (H RB))) (I (b9 (N (G (H RL))) iy) a6) (O (F Tt)))) a6) (F (E TS))) (b8 (b4 (N (G (H Rw))) (N (F (F RB)))) (I iB (I (c6 4091 (d9 iC)) (I (c6 4091 (d9 iD)) (aC (c6 4091 (d9 iE)) (c6 4091 (d9 gm)) (c6 4091 (d9 iF)) (c6 4091 (d9 iG)) a6)))) Si)))))
lemma iI:U DM DS 9:=a4 (O (H (H RO))) iH
lemma iJ:U DT DS 7:=a4 (N (H (H RO))) fl
lemma iK:U wW a5 6:=aD (O (F (E Rv))) (O (E (F RB))) (I gm a6) (G (E TB))
lemma iL:U yD a5 6:=a4 (O (F (H RO))) iK
lemma iM:U yS a5 6:=a4 (N (F (H RO))) iK
lemma iN:U xV a5 6:=a4 (O (E (H RO))) iK
lemma iS:U DV vG 10:=a4 (N (E (H RO))) (aD (O (H (F Rw))) (N (E (F RB))) (I iI (aC iJ (c6 3071 (d9 iL)) (c6 3071 (d9 iM)) (c6 3071 (d9 iN)) a6)) Sj)
lemma iV:U D7 xB 9:=a4 (N (G (H RO))) fo
lemma iW:U DZ D9 8:=a4 (O (H (F RO))) da
lemma iX:U Eb D9 9:=aD (N (H (F Rw))) (O (G (F RB))) (I iW a6) (H (E TS))
lemma ja:U Dh Ee 8:=a4 (O (F (F RO))) gY
lemma jb:U vW xB 5:=aD (N (H (F Rv))) (O (F (F Rz))) a6 (G (H TE))
lemma jc:U v3 zS 5:=a4 (N (F (F RO))) jb
lemma jd:U wI zS 7:=aD (O (H (E Rv))) (N (G (F RB))) (I jc a6) (O (O (E Ty)))
lemma je:U wK vG 7:=a4 (O (E (F RO))) jd
lemma jf:U DE a5 6:=a4 (N (E (F RO))) ij
lemma jg:U Eg vf 8:=a4 (O (G (F RO))) gw
lemma jh:U wK vf 7:=a4 (N (G (F RO))) fj
lemma ji:U Ei vf 7:=a4 (O (H (E RO))) ff
lemma jj:U Eb vf 9:=aD (N (H (F Rw))) (O (H (E RB))) (aC jg jh ji ee a6) (N (O (F Tw)))
lemma jk:U Em zS 5:=a4 (N (H (E RO))) jb
lemma jl:U En zS 7:=aD (O (F (F Rw))) (N (H (E RB))) (I jk a6) (N (F Tv))
lemma jm:U Er xB 7:=a4 (O (F (E RO))) jl
lemma jn:U yF xB 8:=aD (N (H (G Rv))) (O (F (E RB))) (I jm a6) (F (G TC))
lemma jo:U D7 vG 8:=a4 (N (F (E RO))) jn
lemma jp:U DZ vG 7:=a4 (O (E (E RO))) g0
lemma jr:U Et vG 10:=i7 (c5 aL (O (G (E RO))) (b8 (b4 (N (F (F Rw))) (N (F (E RB)))) (I (a4 (O (G (H RO))) gY) a6) (G (F TS))) (c5 aM (N (G (E RO))) (b8 (b4 (N (F (F Rw))) (O (E (E RB)))) (I (b9 (O (H (G RO))) iV) a6) (E (F TS))) (c5 aO (N (H (G RO))) (b8 (b4 (N (F (F Rw))) (N (E (E RB)))) (I (b9 (N (F (E RN))) (a4 (N (H (F RO))) iX)) a6) (F (F TS))) (c5 aQ (O (F (G RO))) (b8 (b4 (N (F (F Rw))) (O (G (E RB)))) (I ja a6) (H (F TS))) (c5 aE (N (F (G RO))) (b8 (b4 (N (F (F Rw))) (N (G (E RB)))) (aC (b9 (O (E (G RO))) im) (b9 (O (E (G RO))) je) fb (c6 2046 (d9 jf)) a6) (G (F TA))) (c5 aH (N (E (G RO))) (b8 (b4 (N (F (F Rw))) (N (E (E RB)))) (I (b9 (O (F (H RL))) jj) a6) (G (H TS))) (b8 (b4 (N (F (F Rw))) (O (H (G RB)))) (I jo (I ip (I jp (aC je (c6 2047 (d9 jf)) ir (a4 (N (E (E RO))) dm) a6)))) Sk)))))))
lemma jv:U DK uJ 6:=a4 (N (G (G RO))) df
lemma jw:U ED a5 6:=a4 (O (H (H RP))) iC
lemma jx:U EE a5 5:=a4 (N (H (H RP))) gm
lemma jy:U DG a5 5:=a4 (O (F (H RP))) gm
lemma jz:U EF a5 5:=a4 (N (F (H RP))) gm
lemma jA:U DM uJ 9:=i7 (c5 aG (O (E (H RP))) (b8 (b4 (N (G (H Rw))) (O (H (F RB)))) (I (aD (N (E (G Rv))) (O (E (H RB))) (I (b9 (N (G (G RM))) df) a6) (E (H TS))) a6) (H (H TS))) (c5 aH (N (E (H RP))) (b8 (b4 (N (G (H Rw))) (O (H (F RB)))) (I iu a6) (G (G TR))) (c5 aJ (O (G (H RP))) (b8 (b4 (N (G (H Rw))) (N (H (F RB)))) (I (a4 (O (G (G RO))) (aD (N (E (G Rv))) (N (E (H RB))) (I (c6 1983 (d9 gm)) a6) (F (H TS)))) a6) (E (G TR))) (c5 aL (N (G (H RP))) (b8 (b4 (N (G (H Rw))) (N (H (G RB)))) (I (b9 (N (F (F RL))) gk) (aC (b9 (O (G (F RL))) gl) (b9 (N (F (F RL))) df) (b9 (N (F (F RL))) jv) (c6 4030 (d9 jw)) (aC (c6 4030 (d9 jf)) (c6 4030 (d9 jx)) (c6 4030 (d9 jy)) (c6 4030 (d9 jz)) a6))) (G (H TD))) (b8 (b4 (N (G (H Rw))) (O (F (G RB)))) (aC gk df jv (c6 4094 (d9 jw)) (aC (c6 4094 (d9 jf)) (c6 4094 (d9 jx)) (c6 4094 (d9 jy)) (c6 4094 (d9 jz)) a6)) Sl)))))
lemma jB:U EL vG 6:=a4 (O (H (F RP))) df
lemma jE:U EL vX 6:=a4 (N (H (F RP))) df
lemma jF:U vH vX 8:=aD (N (G (H Rv))) (N (F (G RB))) (I hE (I jE a6)) (O (E Tu))
lemma jG:U wP vX 9:=aD (N (H (E Rv))) (O (E (G RB))) (aC jF hD ft (c6 4093 (d9 gm)) a6) (G (H TC))
lemma jH:U EP a5 5:=aD (O (E (F Rw))) (N (E (G RB))) a6 (G (G TB))
lemma jI:U vH vG 8:=aD (N (G (H Rv))) (O (G (G RB))) (I dg (I jB (I (c6 2047 (d9 jH)) a6))) Sm
lemma jJ:U wN zS 8:=a4 (O (F (F RP))) jI
lemma jK:U wP zS 9:=aD (N (H (E Rv))) (N (G (G RB))) (I jJ a6) (F (G TR))
lemma jL:U ES vf 8:=a4 (N (F (F RP))) jF
lemma jM:U EU vf 7:=a4 (O (E (F RP))) fl
lemma jO:U EV vf 9:=aD (N (E (F Rw))) (O (H (H RC))) (aC jL jM ji (c6 4091 (d9 fG)) a6) (N (H Tw))
lemma jP:U yW vf 6:=a4 (N (E (F RP))) aT
lemma jQ:U EZ a5 5:=a4 (O (G (F RP))) gm
lemma jR:U wP vf 9:=aD (N (H (E Rv))) (N (H (H RC))) (I (c6 4091 (d9 gq)) (aC jh jP (c6 4091 (d9 fE)) (c6 4091 (d9 gp)) (aC (c6 4091 (d9 jQ)) (c6 4091 (d9 iG)) ee (c6 4091 (d9 jH)) a6))) Sn
lemma jS:U wP xB 9:=a4 (N (G (F RP))) jR
lemma jT:U Fb xC 8:=a4 (O (H (E RP))) gb
lemma jU:U zF vR 8:=a4 (N (H (E RP))) fQ
lemma jV:U Ei vR 8:=a4 (O (F (E RP))) ev
lemma jW:U Fd vR 8:=a4 (N (F (E RP))) dk
lemma jZ:U CG vf 9:=aD (N (H (H Rw))) (O (F (H RC))) (I (c6 4091 (d9 gq)) (I jM (I (a4 (O (E (E RP))) df) (aC (c6 4091 (d9 gp)) (c6 4091 (d9 gn)) bA (a4 (N (E (E RP))) dr) a6)))) So
lemma j9:U yY vf 6:=a4 (O (G (E RP))) aT
lemma kd:U Fj vf 11:=i7 (c5 aE (O (E (G RN))) (b8 (b4 (O (G (F Rw))) (N (F (H RC)))) (I (b9 (O (H (G RP))) jj) a6) (H (G TR))) (c5 aG (N (E (G RN))) (b8 (b4 (O (G (F Rw))) (O (E (H RC)))) (I (b9 (N (H (G RP))) jG) a6) (G (E TR))) (c5 aI (O (F (G RP))) (b8 (b4 (O (G (F Rw))) (N (F (H RC)))) (I (b9 (N (F (G RP))) iX) a6) (E (E TR))) (c5 aJ (O (G (G RN))) (b8 (b4 (O (G (F Rw))) (O (E (H RC)))) (I (b9 (O (E (G RP))) jK) a6) (F (E TR))) (c5 aM (N (E (G RP))) (b8 (b4 (O (G (F Rw))) (N (E (H RC)))) (aC (b9 (O (G (G RP))) jO) (b9 (N (G (H RL))) jS) jT em a6) (G (F TD))) (c5 aO (N (G (G RP))) (b8 (b4 (O (G (F Rw))) (O (G (H RC)))) (aC jU jV jW ef a6) (G (E TA))) (b8 (b4 (O (G (F Rw))) (N (G (H RC)))) (I jZ (I jR (aC jj jO jg jL (aC j9 (a4 (N (G (E RP))) df) (c6 4091 (d9 gp)) bA a6)))) Sq)))))))
lemma kf:U Fs a5 6:=a4 (N (H (H RQ))) ij
lemma kg:U Ft a5 8:=aD (N (G (F Rw))) (O (H (F RC))) (I kf (aC iD gn jz jH a6)) Sr
lemma kh:U Fy a5 8:=a4 (O (F (H RQ))) kg
lemma kn:U FQ FM 11:=aD (N (H (E Rw))) (O (G (F RC))) (I (a4 (O (H (F RQ))) dp) (I (a4 (N (H (F RQ))) dp) (I (a4 (O (F (F RQ))) dp) a6))) (E (E TC))
lemma ko:U vQ vg 8:=aD (O (H (F Rv))) (N (G (F RC))) (I (b9 (O (G (F RM))) b5) (I (c6 4027 (d9 gp)) (I (c6 4027 (d9 gm)) a6))) (O (O (G Tz)))
lemma kr:U Dh D9 8:=a4 (N (E (F RQ))) da
lemma ks:U wW FZ 7:=aD (O (F (E Rv))) (O (F (G Rz))) (I (b9 (O (G (F RQ))) df) a6) (G (G TC))
lemma ku:U CW FY 10:=aD (O (F (E Rw))) (O (H (E RC))) (aC (a4 (N (F (F RQ))) ko) (a4 (O (E (F RQ))) em) (b9 (O (H (E RQ))) kr) (a4 (N (G (F RQ))) ks) a6) St
lemma ky:U Gd vf 5:=aD (N (F (E Rw))) (N (H (E RC))) a6 (G (F TE))
lemma kz:U Gi vX 5:=a4 (N (F (E RQ))) ky
lemma kD:U Gr vX 6:=a4 (N (G (E RQ))) df
lemma kE:U Ft vX 9:=aD (N (G (F Rw))) (O (E (E RC))) (I jF (aC kD jE kz (c6 4093 (d9 jz)) a6)) Sv
lemma kF:U CW DS 9:=a4 (O (H (G RQ))) jZ
lemma kH:U y4 vf 9:=aD (O (F (G Rv))) (N (E (E RC))) (I jg (aC (a4 (N (H (G RQ))) ff) iB bA (c6 4091 (d9 ii)) a6)) Sw
lemma kI:U GA vX 9:=a4 (O (F (G RQ))) kH
lemma kM:U zF DD 8:=a4 (N (F (G RQ))) (aD (O (H (F Rv))) (N (H (F RA))) (I (b9 (N (G (E RM))) b5) a6) (H (H TR)))
lemma kN:U Ag vf 9:=i7 (c5 aE (O (E (G RN))) (b8 (b4 (O (G (G Rv))) (O (H (G RC)))) (I (aD (O (E (G Rv))) (O (G (E RC))) (I (b9 (O (H (H RN))) aT) a6) (E (H TR))) a6) (G (G TQ))) (c5 aG (N (E (G RN))) (b8 (b4 (O (G (G Rv))) (O (H (G RC)))) (I (aD (O (E (G Rv))) (N (G (E RC))) (I (c6 4089 (d9 fE)) a6) (F (H TR))) a6) (E (G TQ))) (c5 aJ (O (G (G RN))) (b8 (b4 (O (G (G Rv))) (N (H (G RC)))) (I kM a6) (F (G TQ))) (c5 aL (N (G (G RN))) (b8 (b4 (O (G (G Rv))) (O (F (G RC)))) (I gc a6) (H (G TQ))) (b8 (b4 (O (G (G Rv))) (N (F (G RC)))) (I jP (I iB (aC ky (c6 4091 (d9 jQ)) (c6 4091 (d9 fE)) (c6 4091 (d9 ic)) a6))) Sx)))))
lemma kO:U GG vX 9:=a4 (O (E (G RQ))) kN
lemma kP:U xK a5 5:=a4 (N (E (G RQ))) gm
lemma kQ:U xL a5 6:=aD (N (F (E Rv))) (O (E (G RC))) (I kP a6) (H (E TE))
lemma kS:U zY a5 6:=a4 (N (G (G RQ))) iC
lemma kT:U Ag a5 8:=aD (O (G (G Rv))) (N (E (G RC))) (aC gr (a4 (O (G (G RQ))) kQ) ie kS a6) (N (F Tz))
lemma kV:U GJ a5 6:=a4 (O (H (H RR))) (aD (O (H (H Rw))) (O (G (G RC))) (I gp a6) (O (G Tu)))
lemma kW:U GM a5 6:=a4 (N (H (H RR))) iK
lemma kX:U GO a5 8:=aD (O (G (E Rw))) (N (G (G RC))) (I gr (I kV (I kW a6))) (N (F Tx))
lemma kZ:U GX a5 6:=a4 (O (F (H RR))) iK
lemma lf:U Hd vj 7:=aD (N (F (G Rw))) (O (E (H RD))) (I b5 a6) (F (E TQ))
lemma lg:U He vX 7:=a4 (O (E (H RR))) lf
lemma lh:U Hf vX 8:=aD (O (E (G Rw))) (N (E (H RD))) (I lg a6) (E (G TB))
lemma lj:U GT vj 10:=aD (N (G (E Rw))) (O (G (H RD))) (I gu a6) (H (E TQ))
lemma lk:U GA vj 9:=a4 (O (G (H RR))) fI
lemma ll:U zV xG 8:=aD (O (E (G Rv))) (N (G (H RD))) (I (b9 (N (F (F RL))) aT) (I (b9 (N (F (F RL))) er) a6)) (F (F TA))
lemma lq:U Hd HD 8:=aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (O (H (F RR))) b5) a6) (F (F TQ))
lemma lr:U HE a5 5:=a4 (N (H (F RR))) fE
lemma lu:U HF a5 5:=a4 (O (F (F RR))) fE
lemma lv:U GO vj 9:=i7 (c5 aM (N (E (H RM))) (b8 (b4 (O (G (E Rw))) (N (H (F RD)))) (I (aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (O (G (E RM))) b5) a6) (G (F TQ))) a6) (H (F TQ))) (c5 aO (O (G (H RM))) (b8 (b4 (O (G (E Rw))) (N (H (F RD)))) (I (aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (N (G (E RM))) b5) a6) (E (F TQ))) a6) (G (H TQ))) (c5 aP (N (F (F RR))) (b8 (b4 (O (G (E Rw))) (N (H (F RD)))) (I lq a6) (E (H TQ))) (c5 aE (O (H (F RM))) (b8 (b4 (O (G (E Rw))) (O (F (F RD)))) (I f6 a6) (F (H TQ))) (b8 (b4 (O (G (E Rw))) (N (F (F RD)))) (I b5 (I eu (I (c6 4031 (d9 kV)) (aC (c6 4031 (d9 jQ)) (c6 4031 (d9 fF)) (c6 4031 (d9 lr)) (c6 4031 (d9 lu)) a6)))) Sy)))))
lemma lw:U Eg EC 8:=a4 (O (E (F RR))) gY
lemma lA:U v4 zS 7:=aD (O (F (F Rv))) (O (E (F RD))) (I jc a6) (H (E TC))
lemma lC:U HK zS 5:=a4 (N (H (E RR))) dr
lemma lD:U HL zS 5:=a4 (O (F (E RR))) dr
lemma lE:U y4 zS 9:=i7 (c5 aE (N (F (E RR))) (b8 (b4 (O (F (G Rv))) (N (E (F RD)))) (I lw a6) (G (G TP))) (c5 aH (O (E (E RR))) (b8 (b4 (O (F (G Rv))) (O (G (F RD)))) (I (a4 (O (G (F RR))) (aD (O (F (F Rv))) (N (F (F Rz))) (I (b9 (N (E (F RR))) jc) a6) (H (H TQ)))) a6) (E (G TP))) (c5 aI (N (E (E RR))) (b8 (b4 (O (F (G Rv))) (N (E (F RD)))) (I (a4 (N (G (F RR))) gY) a6) (F (G TP))) (c5 aL (O (G (E RR))) (b8 (b4 (O (F (G Rv))) (O (G (F RD)))) (I dp a6) (H (G TP))) (b8 (b4 (O (F (G Rv))) (N (G (F RD)))) (aC lA (a4 (O (H (E RR))) g0) lC lD (aC jc jk (c6 4079 (d9 jy)) (c6 4079 (d9 ii)) a6)) Sz)))))
lemma lF:U HN zS 9:=a4 (N (G (E RR))) lE
lemma lR:U IE uJ 5:=a4 (O (E (G RR))) aX
lemma lS:U IF uJ 9:=i7 (c5 aG (O (E (H RP))) (b8 (b4 (O (H (H Rx))) (O (E (E RD)))) (I (aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (N (G (G RM))) aT) a6) (F (E TP))) a6) (G (F TP))) (c5 aH (N (E (H RP))) (b8 (b4 (O (H (H Rx))) (O (E (E RD)))) (I (aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (O (H (H RN))) aT) a6) (H (E TP))) a6) (E (F TP))) (c5 aK (N (E (G RR))) (b8 (b4 (O (H (H Rx))) (N (E (E RD)))) (I (a4 (O (F (G RR))) lq) a6) (F (F TP))) (c5 aL (N (G (H RP))) (b8 (b4 (O (H (H Rx))) (O (E (E RD)))) (I (aD (N (F (G Rw))) (O (H (F RD))) (I (b9 (N (F (F RL))) aT) a6) (E Ts)) a6) (H (F TP))) (b8 (b4 (O (H (H Rx))) (O (G (E RD)))) (I aT (I (a4 (N (F (G RR))) aX) (I lR a6))) SA)))))
lemma lW:U IL a5 8:=a4 (N (H (H RS))) kX
lemma lX:U IM vj 12:=i7 (c5 aM (N (E (H RM))) (b8 (b4 (N (H (H Rx))) (N (G (E RD)))) (I (b9 (O (G (E RM))) lj) a6) (G (H TP))) (c5 aO (O (G (H RM))) (b8 (b4 (N (H (H Rx))) (N (G (E RD)))) (I (b9 (N (G (E RM))) lj) a6) (E (H TP))) (c5 aP (N (F (F RR))) (b8 (b4 (N (H (H Rx))) (N (G (E RD)))) (I (b9 (O (H (F RR))) lj) a6) (F (H TP))) (c5 aQ (N (G (H RM))) (b8 (b4 (N (H (H Rx))) (N (G (E RD)))) (I (b9 (O (H (G RM))) lj) a6) (H (H TP))) (c5 aE (O (H (F RM))) (b8 (b4 (N (H (H Rx))) (O (H (G RD)))) (I (b9 (O (G (F RL))) lk) (aC es ll (a4 (N (G (H RR))) fu) fv a6)) (F (H TD))) (c5 aJ (O (F (G RM))) (b8 (b4 (N (H (H Rx))) (N (H (G RD)))) (aC (b9 (O (E (E RK))) lk) (b9 (O (E (E RK))) lv) (b9 (N (H (E RM))) lF) ec a6) (E (F TC))) (b8 (b4 (N (H (H Rx))) (O (F (G RD)))) (I (aD (N (G (G Rw))) (N (F (E RD))) (I gu (I (aD (N (E (G Rw))) (O (H (E RD))) (I fh a6) (H (F TC))) (aC (a4 (O (H (G RR))) (aD (O (E (G Rw))) (N (H (E RD))) (I fm a6) (G (E TP)))) (a4 (N (H (G RR))) (aD (O (G (G Rw))) (O (F (E RD))) (aC fl gk df jv a6) (E (E TP)))) b5 fi a6))) (N (F Ts))) (I lv (aC (a4 (O (G (G RR))) lS) (a4 (N (G (G RR))) lS) lk (a4 (O (H (H RS))) fI) (aC (c6 4031 (d9 lW)) gl fx fi a6)))) SB)))))))
lemma lY:U IX uJ 10:=aD (O (F (H Rx))) (N (F (G RD))) (I lS a6) (G (G TO))
lemma lZ:U Jz vX 9:=a4 (O (F (H RS))) kH
lemma mb:U Jz vj 9:=a4 (N (F (H RS))) fI
lemma md:U IX vj 10:=aD (O (F (H Rx))) (N (E (G RD))) (I mb (I lv a6)) (F (G TO))
lemma me:U JC vf 7:=a4 (O (E (H RS))) lf
lemma mg:U JD vf 9:=aD (N (F (H Rx))) (O (G (G RD))) (aC jg me j9 (a4 (N (E (H RS))) aT) a6) SC
lemma mh:U JI vf 9:=a4 (O (G (H RS))) mg
lemma mj:U Eg vO 8:=a4 (N (G (H RS))) da
lemma mk:U y4 vO 9:=aD (O (F (G Rv))) (N (E (F RD))) (I mj a6) (G (E TO))
lemma ml:U Jz vO 9:=a4 (O (H (F RS))) mk
lemma mn:U JM a5 6:=a4 (O (F (F RS))) iK
lemma mo:U y4 a5 8:=aD (O (F (G Rv))) (O (H (H RE))) (I iM (I mn (aC fF fG jy ii a6))) SD
lemma mq:U Jz a5 8:=a4 (N (F (F RS))) mo
lemma mr:U JP vf 8:=aD (O (E (H Rx))) (N (H (H RE))) (I (c6 4091 (d9 gq)) a6) (F (E TA))
lemma mt:U JS a5 7:=a4 (N (E (F RS))) gq
lemma mu:U uM a5 6:=aD (N (H (H Rv))) (O (F (H RE))) (I fE a6) (N (G Tz))
lemma mv:U Eg a5 6:=a4 (O (G (F RS))) mu
lemma mw:U JD a5 7:=aD (N (F (H Rx))) (N (F (H RE))) (I mv a6) (E (H TE))
lemma my:U wr uJ 6:=aD (O (G (F Rv))) (O (E (H RE))) (I aX a6) (N (G Tu))
lemma mD:U Jz zS 9:=a4 (O (F (G RS))) lE
lemma mF:U JD vO 9:=aD (N (F (H Rx))) (N (G (H RE))) (I mj a6) (E (H TO))
lemma mG:U JI vO 9:=a4 (N (F (G RS))) mF
lemma mK:U J9 a5 5:=a4 (O (G (G RS))) gm
lemma mL:U Ka a5 5:=a4 (N (G (G RS))) gm
lemma mM:U IX a5 10:=i7 (c5 aE (O (H (H RT))) (m2 [] lY) (c5 aG (N (H (H RT))) (m2 [aE] (aD (O (F (H Rx))) (O (E (G RD))) (I lZ a6) (E (G TO)))) (c5 aL (O (F (H RT))) (m2 [aG,aE] md) (c5 aH (N (F (H RT))) (m2 [aL,aG,aE] (aD (O (F (H Rx))) (N (G (G RD))) (I mh a6) (H (G TO)))) (c5 aM (O (E (H RT))) (m2 [aH,aL,aG,aE] (i7 (c5 aL (O (F (E RS))) (b8 (b4 (O (F (H Rx))) (O (E (G RD)))) (I (b9 (O (G (E RM))) mb) a6) (F (E TO))) (c5 aO (N (F (E RS))) (b8 (b4 (O (F (H Rx))) (O (E (G RD)))) (I (b9 (O (E (E RS))) ml) a6) (H (E TO))) (c5 aP (N (E (E RS))) (b8 (b4 (O (F (H Rx))) (O (E (G RD)))) (I (b9 (O (G (E RS))) (a4 (N (H (F RS))) fI)) a6) (G (F TO))) (c5 aE (N (G (E RS))) (b8 (b4 (O (F (H Rx))) (N (F (G RD)))) (I (b9 (N (H (H RK))) lS) a6) (E (F TO))) (c5 aG (O (H (G RS))) (b8 (b4 (O (F (H Rx))) (O (E (G RD)))) (I (b9 (N (G (E RK))) lZ) a6) (F (F TO))) (c5 aH (N (H (G RS))) (b8 (b4 (O (F (H Rx))) (N (G (G RD)))) (I (b9 (O (G (G RP))) mh) a6) (H (F TO))) (b8 (b4 (O (F (H Rx))) (O (G (H RE)))) (aC (c6 3967 (d9 mq)) (a4 (O (E (F RS))) mr) (c6 3967 (d9 gr)) (c6 3967 (d9 mt)) (aC (c6 3967 (d9 (a4 (N (G (F RS))) mw))) (a4 (O (H (E RS))) my) (a4 (N (H (E RS))) (aD (N (F (G Rw))) (N (E (H RE))) (I (c6 3967 (d9 fE)) a6) (E (E TO)))) (c6 3967 (d9 fF)) a6)) SE))))))))) (c5 aJ (N (E (H RT))) (m2 [aM,aH,aL,aG,aE] (aD (O (F (H Rx))) (O (E (G RD))) (I mD a6) (G (H TO)))) (c5 aO (O (G (H RT))) (m2 [aJ,aM,aH,aL,aG,aE] (aD (O (F (H Rx))) (O (H (F RE))) (I ml (I mG a6)) (F (H TO)))) (c5 aK (N (G (H RT))) (m2 [aO,aJ,aM,aH,aL,aG,aE] (a4 (O (E (G RS))) lY)) (c5 aP (O (H (F RT))) (m2 [aK,aO,aJ,aM,aH,aL,aG,aE] (a4 (N (E (G RS))) md)) (b8 (b4 (O (F (H Rx))) (N (H (F RE)))) (I kX (aC lW mq gr mt (aC kP mK mL fE a6))) SF))))))))))
lemma mR:U HB vO 7:=a4 (N (F (F RT))) (aD (N (F (E Rv))) (N (G (G Rz))) (I aU a6) (G (G TN)))
lemma mS:U EZ vO 6:=a4 (O (E (F RT))) df
lemma mT:U GO vO 9:=aD (O (G (E Rw))) (N (F (F RE))) (I (c6 3839 (d9 gr)) (I (a4 (N (H (F RT))) gJ) (I (a4 (O (F (F RT))) fl) (aC mR mS (c6 3839 (d9 fE)) (c6 3839 (d9 lu)) a6)))) (E (E TA))
lemma mY:U IK uJ 9:=a4 (O (G (F RT))) lS
lemma mZ:U Kk uJ 10:=aD (O (G (H Rx))) (N (G (F RE))) (I mY a6) (G (E TN))
lemma nd:U HX vf 10:=aD (N (G (G Rw))) (O (F (E RE))) (I kN a6) (H (E TN))
lemma nh:U Kr a5 8:=a4 (O (H (E RT))) kT
lemma ni:U GA a5 8:=a4 (N (H (E RT))) mo
lemma nj:U HN a5 8:=a4 (O (F (E RT))) mo
lemma nl:U IF a5 7:=aD (O (H (H Rx))) (O (E (E RE))) (I fE a6) (H (H TE))
lemma no:U FX a5 7:=a4 (O (E (E RT))) gq
lemma np:U Kw a5 6:=a4 (N (E (E RT))) ie
lemma nq:U Kx a5 8:=aD (N (G (H Rx))) (O (G (E RE))) (I no (I np (I kf a6))) (N (E Tv))
lemma nr:U v3 DS 5:=a4 (O (G (E RT))) dm
lemma ns:U Em DS 5:=a4 (N (G (E RT))) dm
lemma nv:U Ft vG 9:=aD (N (G (F Rw))) (O (H (G RE))) (I jI a6) (E (F TN))
lemma nC:U yF DS 8:=aD (N (H (G Rv))) (O (F (G RE))) (I (c6 3071 (d9 iL)) (I (c6 3071 (d9 jx)) a6)) (H Ts)
lemma nE:U D7 DS 8:=a4 (O (G (G RT))) nC
lemma nG:U KN vj 9:=aD (O (F (F Rx))) (O (H (H RF))) (I da a6) (H (H TN))
lemma nK:U KQ uJ 8:=aD (N (F (F Rx))) (O (F (H RF))) (I my (I aX (I lR a6))) (N (O (E Ty)))
lemma nL:U KQ xB 8:=a4 (N (E (H RU))) nK
lemma nM:U Hd vO 6:=aD (N (F (G Rw))) (N (E (H RE))) (I (c6 3839 (d9 fE)) a6) (E (G TM))
lemma nO:U Hd vX 6:=aD (N (F (G Rw))) (N (E (H RE))) (I (c6 4093 (d9 fE)) a6) (N (G Tv))
lemma nV:U K1 xB 10:=i7 (c5 aL (O (F (E RS))) (b8 (b4 (O (E (F Rx))) (N (F (H RF)))) (I (b9 (O (G (E RM))) nG) a6) (F (G TM))) (c5 aO (N (F (E RS))) (b8 (b4 (O (E (F Rx))) (O (E (H RF)))) (I (aD (N (F (G Rw))) (N (H (H RF))) (I (c6 3711 (d9 fE)) a6) (G (G TM))) a6) (H (G TM))) (c5 aP (N (E (E RS))) (b8 (b4 (O (E (F Rx))) (N (E (H RF)))) (I (b9 (O (G (E RS))) (a4 (N (F (H RU))) nG)) a6) (G (E TM))) (c5 aE (N (G (E RS))) (b8 (b4 (O (E (F Rx))) (O (G (H RF)))) (I (b9 (N (H (H RK))) lS) a6) (E (E TM))) (c5 aH (N (H (G RS))) (b8 (b4 (O (E (F Rx))) (N (G (H RF)))) (I em a6) (F (E TM))) (c5 aK (N (E (F RU))) (b8 (b4 (O (E (F Rx))) (O (G (H RF)))) (I (b9 (O (G (F RU))) (a4 (O (E (H RU))) lS)) a6) (H (E TM))) (b8 (b4 (O (E (F Rx))) (O (H (F RF)))) (I nL (I (a4 (O (G (H RU))) nM) (aC (a4 (N (G (H RU))) nO) (a4 (O (H (F RU))) nO) (a4 (N (H (F RU))) nM) (c6 3967 (d9 fE)) (aC el (a4 (O (F (F RU))) dr) (a4 (N (F (F RU))) dr) (a4 (O (E (F RU))) aX) a6)))) SJ)))))))
lemma nX:U K8 xB 9:=a4 (O (H (E RU))) lS
lemma nY:U K9 vo 9:=aD (N (E (F Rx))) (N (H (F RF))) (I dz a6) (G (F TM))
lemma nZ:U vq JL 9:=a4 (N (H (E RU))) nY
lemma oa:U Lc uJ 9:=a4 (N (F (E RU))) lS
lemma oe:U K9 a5 8:=aD (N (E (F Rx))) (O (F (F RF))) (aC (a4 (N (E (E RU))) mu) (a4 (O (G (E RU))) mu) iK gm a6) SK
lemma og:U vq a5 8:=a4 (N (G (E RU))) oe
lemma oi:U Fd a5 7:=a4 (N (H (G RU))) gq
lemma os:U v4 uN 8:=aD (O (F (F Rv))) (O (H (E RF))) (I (b9 (O (H (F RV))) (a4 (N (G (H RV))) aX)) a6) (O (E Tw))
lemma oA:U LE a5 5:=a4 (O (F (E RV))) gm
lemma oB:U wm vX 9:=aD (N (E (F Rv))) (O (E (E RF))) (I (a4 (N (G (F RV))) df) (I (a4 (O (H (E RV))) aT) (I (a4 (N (H (E RV))) aX) (aC ds (c6 4093 (d9 mK)) (c6 4093 (d9 oA)) (c6 4093 (d9 jH)) a6)))) SP
lemma oI:U wi a5 6:=aD (O (E (F Rv))) (N (E (E RF))) (I jH a6) (G (E TD))
lemma oJ:U wm xB 9:=i7 (c5 aO (N (F (E RS))) (b8 (b4 (N (E (F Rv))) (O (G (E RF)))) (I (a4 (N (F (E RV))) gW) a6) (F (E TL))) (c5 aP (N (E (E RS))) (b8 (b4 (N (E (F Rv))) (N (G (E RF)))) (I (a4 (O (E (E RV))) (aD (N (G (H Rv))) (O (F (E Rz))) (I (b9 (O (H (G RP))) ee) a6) (G (E TL)))) a6) (H (E TL))) (c5 aR (O (H (G RV))) (b8 (b4 (N (E (F Rv))) (N (G (E RF)))) (I (a4 (O (G (E RV))) (aD (N (G (H Rv))) (O (F (E Rz))) (I (b9 (N (E (E RV))) ee) a6) (E (E TL)))) a6) (G (F TL))) (c5 aG (O (H (G RS))) (b8 (b4 (N (E (F Rv))) (O (G (E RF)))) (I (a4 (N (G (E RV))) dk) a6) (E (F TL))) (b8 (b4 (N (E (F Rv))) (O (H (G RF)))) (I (c6 3967 (d9 mt)) (aC (c6 3967 (d9 oI)) (c6 3967 (d9 mK)) (c6 3967 (d9 mL)) (c6 3967 (d9 jH)) a6)) SQ)))))
lemma oN:U vL zS 8:=a4 (N (F (G RV))) jI
lemma oP:U vn JL 8:=a4 (O (E (G RV))) gw
lemma oR:U wm JL 9:=aD (N (E (F Rv))) (O (F (G RF))) (aC oP (c6 3583 (d9 mt)) (a4 (N (E (G RV))) fw) (c6 3583 (d9 oA)) a6) (F (F TB))
lemma oV:U LO a5 5:=a4 (O (H (H RW))) fE
lemma oW:U LQ a5 5:=a4 (N (H (H RW))) fE
lemma oX:U wm a5 9:=i7 (c5 aG (N (H (H RT))) (m2 [] oB) (c5 aM (O (E (H RT))) (m2 [aG] oJ) (c5 aH (N (F (H RT))) (m2 [aM,aG] (a4 (N (H (G RV))) oB)) (c5 aO (O (G (H RT))) (m2 [aH,aM,aG] (aD (N (E (F Rv))) (N (H (G RF))) (aC (a4 (O (F (G RV))) jF) (c6 3839 (d9 mt)) (c6 3839 (d9 oI)) (c6 3839 (d9 mL)) a6) (N (H Ty)))) (c5 aJ (N (E (H RT))) (m2 [aO,aH,aM,aG] (aD (N (E (F Rv))) (N (G (E RF))) (I oN a6) (F (F TL)))) (c5 aP (O (H (F RT))) (m2 [aJ,aO,aH,aM,aG] oR) (c5 aK (N (G (H RT))) (m2 [aP,aJ,aO,aH,aM,aG] (aD (N (E (F Rv))) (N (F (G RF))) (I db a6) (H (F TL)))) (c5 aR (O (F (H RW))) (m2 [aK,aP,aJ,aO,aH,aM,aG] (a4 (O (G (G RV))) oJ)) (b8 (b4 (N (E (F Rv))) (O (E (G RF)))) (I mt (aC (a4 (N (G (G RV))) gq) oI mK oA (aC mL jH oV oW a6))) SR)))))))))
lemma oY:U LS xB 10:=aD (N (G (F Rx))) (N (E (G RF))) (I (c6 3967 (d9 oX)) a6) (G (H TL))
lemma pe:U Kr JL 9:=a4 (O (H (F RW))) gu
lemma pf:U GG JL 9:=a4 (N (H (F RW))) gu
lemma pg:U yz wZ 8:=aD (O (H (G Rv))) (N (H (H RG))) (I (b9 (O (F (F RW))) dg) (I (b9 (N (F (F RW))) kD) a6)) (O (E Tv))
lemma pk:U LZ JL 8:=a4 (N (E (F RW))) gw
lemma pl:U vH uJ 7:=aD (N (G (H Rv))) (O (F (H RG))) (I (c6 4094 (d9 gn)) a6) (E (H TC))
lemma po:U L4 JL 8:=a4 (N (G (F RW))) (aD (O (H (E Rx))) (N (F (H RG))) (I (a4 (O (G (F RW))) pl) a6) (G (E TK)))
lemma pr:U Dh xB 8:=a4 (N (H (E RW))) gw
lemma pt:U Dj xB 9:=aD (N (E (H Rw))) (O (E (H RG))) (I pr (I (a4 (O (F (E RW))) fj) (I (c6 3967 (d9 np)) a6))) (O (O (F Tw)))
lemma pA:U LS vX 10:=aD (N (G (F Rx))) (O (F (F RG))) (I kO (I (c6 4093 (d9 oX)) a6)) (E (F TK))
lemma pD:U zF EC 8:=a4 (O (F (H RX))) (aD (O (H (F Rv))) (N (H (F RA))) (I (b9 (N (F (H RQ))) b5) a6) (F (F TK)))
lemma pH:U Mt zS 7:=a4 (O (E (H RX))) (aD (N (F (H Rw))) (N (F (F RG))) (I iy a6) (E (H TD)))
lemma pI:U EZ zS 6:=a4 (N (E (H RX))) df
lemma pJ:U Ag zS 9:=i7 (c5 aE (N (F (E RR))) (b8 (b4 (O (G (G Rv))) (N (H (G RC)))) (I pD a6) (G (H TK))) (c5 aG (O (G (H RX))) (b8 (b4 (O (G (G Rv))) (N (H (G RC)))) (I (a4 (N (F (H RX))) (aD (O (H (F Rv))) (N (H (F Rz))) (I (b9 (N (F (E RN))) dj) a6) (H (F TK)))) a6) (E (H TK))) (c5 aH (O (E (E RR))) (b8 (b4 (O (G (G Rv))) (N (H (G RC)))) (I kM a6) (F (G TQ))) (c5 aL (O (G (E RR))) (b8 (b4 (O (G (G Rv))) (O (E (F RG)))) (I ec a6) (F (H TK))) (b8 (b4 (O (G (G Rv))) (N (E (F RG)))) (I jd (aC pH pI (c6 4079 (d9 kP)) (c6 4079 (d9 fF)) (aC jc (c6 4079 (d9 jx)) (c6 4079 (d9 jy)) lD a6))) SW)))))
lemma pK:U Kr zS 9:=a4 (N (G (H RX))) pJ
lemma pQ:U GG a5 8:=a4 (O (F (F RX))) kT
lemma pR:U Mx a5 6:=a4 (N (F (F RX))) ie
lemma pU:U MA a5 8:=a4 (N (E (F RX))) oe
lemma pZ:U Kr MB 10:=aD (N (H (E Rx))) (O (F (E RG))) (I (a4 (O (G (F RX))) fQ) (aC (a4 (N (G (F RX))) es) (a4 (O (H (E RX))) ll) (a4 (N (H (E RX))) fu) (c6 3551 (d9 mL)) a6)) (O (G Tv))
lemma qi:U MQ uU 10:=aD (O (F (E Rx))) (O (E (E RG))) (aC (a4 (N (G (E RX))) aZ) (a4 (O (H (G RX))) os) (a4 (N (H (G RX))) em) (a4 (O (F (G RX))) ks) a6) SY
lemma qk:U MW uU 11:=aD (N (F (E Rx))) (N (E (E RG))) (I (a4 (N (F (G RX))) qi) a6) (F (G TJ))
lemma qr:U MQ wZ 10:=aD (O (F (E Rx))) (O (G (E RG))) (I (a4 (N (E (G RX))) aV) (aC (a4 (O (G (G RX))) ei) (a4 (N (G (G RX))) gb) (a4 (O (H (H RY))) os) (a4 (N (H (H RY))) bB) a6)) (G (E TC))
lemma qt:U MW wZ 11:=aD (N (F (E Rx))) (N (E (E RG))) (I (a4 (O (F (H RY))) qr) a6) (H (G TJ))
lemma qx:U vq vo 9:=a4 (O (G (H RY))) nY
lemma qy:U Li vo 9:=a4 (N (G (H RY))) nY
lemma qz:U Lc vo 9:=a4 (O (H (F RY))) lS
lemma qA:U DZ xB 8:=a4 (N (H (F RY))) gw
lemma qB:U Nc xB 9:=aD (O (E (E Rx))) (N (G (E RG))) (I qA a6) (G (E TJ))
lemma qE:U K8 vo 9:=a4 (O (E (F RY))) lS
lemma qJ:U wr vj 6:=aD (O (G (F Rv))) (O (E (H RE))) (I c9 a6) (E (E TJ))
lemma qL:U va vj 6:=aD (N (F (H Rv))) (O (H (G RG))) (I c9 a6) (F (E TJ))
lemma qO:U Lo vo 11:=i7 (c5 aE (O (E (E RY))) (b8 (b4 (O (G (F Rx))) (N (H (G RG)))) (I (b9 (N (E (E RY))) qx) a6) (H (E TJ))) (c5 aG (O (G (E RY))) (b8 (b4 (O (G (F Rx))) (N (H (G RG)))) (I (b9 (N (G (E RY))) qx) a6) (G (F TJ))) (c5 aH (O (H (G RY))) (b8 (b4 (O (G (F Rx))) (N (H (G RG)))) (I (b9 (N (H (G RY))) qx) a6) (E (F TJ))) (c5 aI (O (F (G RY))) (b8 (b4 (O (G (F Rx))) (O (F (G RG)))) (I (b9 (N (F (G RY))) qy) a6) (F (F TJ))) (c5 aM (O (E (G RY))) (b8 (b4 (O (G (F Rx))) (N (F (G RG)))) (I (b9 (O (G (F RU))) qx) (aC (b9 (O (G (F RU))) qz) (b9 (N (E (G RY))) nX) (b9 (O (G (F RU))) (a4 (O (F (F RY))) qB)) (a4 (N (F (F RY))) bB) a6)) (E (F TE))) (c5 aR (O (G (G RY))) (b8 (b4 (O (G (F Rx))) (O (E (G RG)))) (I (b9 (N (F (F RK))) qy) (aC (b9 (N (F (F RK))) qE) aW a8 b3 a6)) (N (E Ty))) (b8 (b4 (O (G (F Rx))) (N (E (G RG)))) (I qz (aC qE (a4 (N (E (F RY))) gw) (a4 (O (G (F RY))) gw) (a4 (N (G (F RY))) aT) (aC (a4 (O (H (E RY))) aT) (a4 (N (H (E RY))) qJ) (a4 (O (F (E RY))) qL) (a4 (N (F (E RY))) qL) a6))) SZ)))))))
lemma qR:U wP vO 9:=a4 (N (H (H RZ))) jG
lemma qV:U Ny vO 7:=a4 (O (E (H RZ))) (aD (O (H (E Rv))) (N (H (H RA))) (I er a6) (H (F TJ)))
lemma qX:U ND vO 7:=a4 (N (E (H RZ))) (aD (N (E (E Rx))) (O (G (G RG))) (I mS a6) (G (H TJ)))
lemma q3:U NL vO 9:=a4 (N (G (H RZ))) jO
lemma q4:U wN vO 8:=a4 (O (H (F RZ))) jF
lemma q5:U NN vO 11:=aD (N (G (E Rx))) (O (H (H RH))) (I mT (I qR (aC (aD (O (G (E Rx))) (N (G (G RG))) (I gx (I (a4 (O (F (H RZ))) ff) (aC (a4 (N (F (H RZ))) gj) qV qX (a4 (O (G (H RZ))) gk) a6))) (E (F TA))) q3 q4 mR (aC qV qX dj (c6 3839 (d9 iG)) a6)))) Ta
lemma rf:U wK vR 8:=a4 (N (G (F RZ))) es
lemma ri:U zH uJ 8:=a4 (N (H (E RZ))) gw
lemma rj:U Oa uJ 6:=a4 (O (F (E RZ))) aT
lemma rk:U CW uN 10:=aD (O (F (E Rw))) (O (E (H RH))) (aC (b9 (N (H (H RK))) ri) (b9 (O (H (F RV))) pr) (b9 (O (H (F RV))) gz) (b9 (N (H (H RK))) rj) a6) (N (E Tu))
lemma rl:U CG uN 10:=a4 (N (F (E RZ))) rk
lemma rL:U Oy zS 8:=aD (N (E (G Rx))) (N (G (F RH))) (I jd (I jc a6)) (O (E Tx))
lemma rM:U OB zS 8:=a4 (O (G (H R1))) rL
lemma rP:U Kk zS 10:=aD (O (G (H Rx))) (O (H (E RH))) (I rL (I rM (I jd (aC (a4 (N (G (H R1))) lA) (a4 (O (H (F R1))) lA) (c6 4079 (d9 pR)) jc a6)))) (O (O (F Ty)))
lemma rQ:U OG zS 10:=a4 (N (H (F R1))) rP
lemma rS:U Fb a5 6:=a4 (N (F (F R1))) kQ
lemma rV:U wr CR 8:=aD (O (G (F Rv))) (N (G (F Rz))) (I (b9 (O (H (H RN))) aX) a6) (G (G TH))
lemma rY:U ON zS 5:=a4 (N (G (F R1))) jb
lemma r4:U wr yK 8:=aD (O (G (F Rv))) (N (G (F Rz))) (I (b9 (N (H (G RL))) el) a6) (F (G TH))
lemma r8:U yU uJ 5:=a4 (O (E (E R1))) aX
lemma sc:U v4 uJ 6:=aD (O (F (F Rv))) (N (F (E RH))) (I r8 a6) (H (G TH))
lemma sd:U OU uJ 6:=a4 (N (E (E R1))) sc
lemma sh:U NL vX 9:=a4 (N (F (G R1))) jO
lemma sk:U EV zS 9:=aD (N (E (F Rw))) (O (E (G RH))) (I jJ a6) (G (H TH))
lemma sq:U MU a5 8:=a4 (N (E (G R1))) mo
lemma sC:U O7 a5 10:=i7 (c5 aG (N (H (H RT))) (m2 [] (aD (N (G (G Rx))) (O (F (G RH))) (I sh a6) (F (F TH)))) (c5 aH (N (F (H RT))) (m2 [aG] (aD (N (G (G Rx))) (N (F (G RH))) (I (c6 4091 (d9 oX)) a6) (H (F TH)))) (c5 aJ (N (E (H RT))) (m2 [aH,aG] (aD (N (G (G Rx))) (O (F (G RH))) (I (a4 (O (E (G R1))) sk) a6) (E (H TH)))) (c5 aK (N (G (H RT))) (m2 [aJ,aH,aG] (aD (N (G (G Rx))) (N (E (G RH))) (I qx a6) (F (H TH)))) (c5 aM (O (E (H RT))) (m2 [aK,aJ,aH,aG] (aD (N (G (G Rx))) (O (G (G RH))) (I oJ (I (c6 3967 (d9 og)) (I (c6 3967 (d9 sq)) (aC (a4 (O (G (G R1))) mr) (c6 3967 (d9 kW)) (c6 3967 (d9 gn)) (a4 (N (G (G R1))) dm) a6)))) Tf)) (c5 aO (O (G (H RT))) (m2 [aM,aK,aJ,aH,aG] (aD (N (G (G Rx))) (N (G (G RH))) (I (a4 (O (H (H R2))) mk) (I q3 a6)) (H (H TH)))) (c5 aP (O (H (F RT))) (m2 [aO,aM,aK,aJ,aH,aG] (aD (N (G (G Rx))) (O (H (H RI))) (I nZ (I (a4 (N (H (H R2))) fI) a6)) (G (G TG)))) (c5 aR (O (F (H RW))) (m2 [aP,aO,aM,aK,aJ,aH,aG] (aD (N (G (G Rx))) (N (H (H RI))) (I (a4 (O (F (H R2))) sk) (I (a4 (N (F (H R2))) fI) a6)) (E (G TG)))) (b8 (b4 (N (G (G Rx))) (O (F (H RI)))) (I oX (aC og sq kW gn a6)) Tg)))))))))
lemma sI:U Et a5 9:=aD (N (F (F Rw))) (N (F (H RI))) (I mo (aC (a4 (O (G (H R2))) mu) rS np jf a6)) (E (H TB))
lemma sK:U NE a5 6:=a4 (O (H (F R2))) iC
lemma sM:U Ny a5 6:=a4 (O (F (F R2))) ie
lemma sN:U NH a5 8:=aD (O (G (E Rx))) (O (E (H RI))) (I iK (aC kV sK (a4 (N (H (F R2))) kQ) sM (aC lr lu iG oA a6))) (O (F Tu))
lemma sO:U DM a5 8:=aD (N (G (H Rw))) (N (E (H RI))) (aC iC kS sK jw (aC ik iD jf iE a6)) (N (E Tz))
lemma sP:U Pu a5 8:=a4 (N (F (F R2))) kX
lemma sQ:U FJ a5 8:=a4 (O (E (F R2))) oe
lemma sR:U MQ a5 8:=a4 (N (E (F R2))) mo
lemma sS:U Pv a5 11:=aD (O (O (H Ry))) (O (G (H RI))) (I (a4 (N (G (H R2))) sI) (I sN (aC sO ni nj oe (aC sP sQ sR pQ a6)))) Th
lemma sW:U PB a5 5:=a4 (N (G (F R2))) (aD (N (E (E Rv))) (O (H (F RI))) (I (a4 (O (G (F R2))) (aD (N (F (F Rv))) (N (G (H RI))) a6 (N (G Ts)))) a6) (O (O (G Tw))))
lemma sX:U PC a5 7:=aD (N (O (H Ry))) (N (H (F RI))) (I sW a6) (N (O (E Tz)))
lemma sY:U PF a5 9:=aD (N (H Ry)) (O (F (F RI))) (I mq (I sX (I kQ a6))) Ti
lemma s7:U wz uJ 10:=a4 (N (F (E R2))) nV
lemma tc:U wr HD 8:=aD (O (G (F Rv))) (N (G (F Rz))) (I (b9 (O (H (F RR))) c9) a6) (G (E TG))
lemma tf:U JD vj 8:=aD (N (F (H Rx))) (O (H (E RI))) (I qJ (I (c6 4031 (d9 mv)) a6)) (O (O (E Tz)))
lemma tp:U P8 a5 6:=a4 (O (E (G R2))) mu
lemma ts:U Qe vf 10:=aD (N (E Ry)) (N (G (E RI))) (I jj (I mg a6)) (E (H TG))
lemma tw:U Ql vf 9:=a4 (N (G (G R2))) kH
lemma tx:U wz vf 10:=a4 (O (H (H R4))) nV
lemma tK:U P1 xB 11:=aD (O (O (E Ry))) (H (H RJ)) (I (a4 (O (E (F R4))) (aD (N (H Ry)) (N (G (G RI))) (I mb (I (a4 (N (F (F R4))) lS) a6)) (G (E TF)))) a6) (E (E TF))
lemma tN:U P1 D9 11:=aD (O (O (E Ry))) (O (F (H RJ))) (I (aD (H (G Ry)) (O (H (G RI))) (I iX a6) (F (E TF))) (I (a4 (N (E (F R4))) mZ) a6)) (H (E TF))
lemma tY:U Mb a5 6:=a4 (N (F (E R4))) ie
lemma ua:U Qe vG 10:=aD (N (E Ry)) (N (G (H RJ))) (I (a4 (N (H (E R4))) (aD (F (G Ry)) (O (G (H RJ))) (aC gh rY (c6 4079 (d9 lr)) (c6 4079 (d9 sW)) a6) (F (E TB)))) (I jp (I je (aC (a4 (O (F (E R4))) jd) (c6 2047 (d9 tY)) ir (a4 (O (E (E R4))) dm) a6)))) Tm
lemma um:U QX a5 7:=aD (E (G Ry)) (O (G (F RJ))) (I sM a6) (N (O (F Tz)))
abbrev Uh:=l5 c7 h5 Rg Gk
abbrev Ui:List g6:=[⟨0,CC Rh (g1 Uh),Uh⟩]
set_option maxHeartbeats 0 in
lemma Uj:Ui.all (y3 c7 h5 Re Rf zD 14)=AC:=by decide +kernel
lemma Ug:V c7 Gk 14 Gk:=C3 (b4 (G (G Ry)) (O (F (G RJ)))) (aC (b9 (O (E (E RQ))) kE) (b9 (O (F (E R5))) kF) (b9 (O (E (E RQ))) kI) (b9 (O (E (E RQ))) kO) (aC (c6 3069 (d9 (aD (N (G (E Rw))) (O (H (H RD))) (I kT (I kX a6)) (G (E TQ))))) (c6 3069 (d9 (aD (N (H (G Rw))) (O (F (H RD))) (I kh (I (aD (O (H (G Rw))) (N (H (H RD))) (I kZ a6) (H (F TD))) (aC kZ jQ fG iG a6))) (H (E TB))))) (b9 (O (F (E R5))) (a4 (N (F (H RR))) (aD (O (F (G Rw))) (N (F (H RD))) (I fl a6) (E (E TQ))))) (b9 (O (E (E RQ))) lh) a6)) Uj
abbrev Up:=0x41000040000001000000000
abbrev Uq:=0x40000000
abbrev Ur:=0x1001000000000000000
abbrev Us:=0x1040041000041001040000001
abbrev Ut:=0x41001040000000040001040000
abbrev Uu:=0x41000000041041040000001040
abbrev Uv:=0x41041000000001041040001
abbrev Uw:=0x41040040000001001001000
abbrev Ux:=0x40040001000001000040000000
abbrev Uy:=0x41001040000000040001040040
abbrev Uz:=0x1001040000000040001
def Um:List J:=[⟨63,0x7ffffff00000000000000000007fff,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208f0f,0x7ffffff000000000000000000070f0,0x38003c000e000e0007000f003800f000e0038007001c003fffffff0080844002002041020f0f0,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208000,Up,0,Up,0x41000041001041040041041041⟩,⟨4032,0x7ffffffffff8000000000000000000003ffff8000,0xc000c0007000300038003001c0030007001c000000000000006003010808020008000e1c71010,0x7ffffffffff80000000000000000000031e388000,0xc000c0007000300038003001c0030007001c7ffffffffff80060030108080200080031e389010,0xc000c0007000300038003001c0030007001c00000000000000600301080802000800000001010,Uq,0,Uq,0x41041041041041041001041041⟩,⟨0x3f000,0x7ffffffffff8000000000000000000000000001ffffc00000000,0x3000700038000c000c000c006000000000000003800e000c003800c020010840471c3800080020,0x7ffffffffff80000000000000000000000000018e3c400000000,0x3000700038000c000c000c00607ffffffffff803800e000c003800c02001084058e3c400080020,0x3000700038000c000c000c006000000000000003800e000c003800c02001084040000000080020,Ur,0,Ur,0x41041040040041041041041041⟩,⟨0xfc0000,0xfff8000000000000000000000000000000000001fe0000000000000,0x3c0078003c000f001f000f0000003c007801e003c00f001f003c00f004112008f88204102002040,0xfff8000000000000000000000000000000000001060000000000000,0x3c0078003c000f001f000f00fff83c007801e003c00f001f003c00f004112009068204102002040,0x3c0078003c000f001f000f0000003c007801e003c00f001f003c00f004112008008204102002040,Us,0,Us,0x40001000041000040001041040⟩,⟨0x3f000000,0x7ffffffffffffffffffff00000000000000000000000000000000007ffffe000000000000000,0x4000000000000000000000000800400080000004000000200040010000224110000008004000000,0x7ffffffffffffffffffff00000000000000000000000000000000005dbeee000000000000000,0x4007ffffffffffffffffffff08004000800000040000002000400100005dbeee000008004000000,0x4000000000000000000000000800400080000004000000200040010000000000000008004000000,Ut,0,Ut,0x40001041041001040001041⟩,⟨0xfc0000000,0x7ff80000000000000000000000000000000000000000000000000000ff800000000000000000000,0x78003c001f001e000f000f007800f001e007800f003c007801e00f8440221010410208104080,0x7ff8000000000000000000000000000000000000000000000000000007800000000000000000000,0x7fff8003c001f001e000f000f007800f001e007800f003c007801e0007c40221010410208104080,0x78003c001f001e000f000f007800f001e007800f003c007801e0000440221010410208104080,Uu,0,Uu,Uv⟩,⟨0x41041041,0xffff00000000000000000000000000001fff0000003e0000000000000ff,0x540894044901150214800001240850109022408481120414084a0000800002e0810408204100f0,0xffff00000000000000000000000000001fff0000001000000000000000f,0x5408940449011502148ffff1240850109022408481120414084bfff0800001008104082041000f,0x540894044901150214800001240850109022408481120414084a00008000000081040820410000,Uw,0,Uw,0x41000001001041040040040041⟩,⟨0x82082082,0x1ffff0000fff8000000000000000003fff8000000000003c1fe00000001f8000,0x2090204810220820000104100010012002400901120440001010204100002c1062081000188101,0x1ffff0000fff8000000000000000003fff800000000000100f80000000070000,0x209020481022083ffff1041fff9001200240090112047fff901020410000100f82081000070101,0x209020481022082000010410001001200240090112044000101020410000000002081000000101,Ux,0,Ux,0x1001040041040041001041041⟩,⟨0x104104104,0x1fff8000fffc00000000000000000000001fc0fe00000,0x481210090804420442012102280a482490400024820000a20a4805102022411010001c40e200202,0x1fff8000fffc000000000000000000000003801c00000,0x481210090804420442012102280a4824905fffa482fffca20a48051020224110100003801c00202,0x481210090804420442012102280a482490400024820000a20a48051020224110100000000000202,Uy,0,Uy,0x40001041041001040001001⟩,⟨0x208208208,0x7ff800000001fffe0000000000000000000000000000000000000000ff807c00000000000000000,0x249012280000049202940490124022804901240288049012402907803c00204102040820404,0x7ff800000001fffe0000000000000000000000000000000000000000f8004000000000000000000,0x7ff824901229fffe0492029404901240228049012402880490124029f8004000204102040820404,0x249012280000049202940490124022804901240288049012402900000000204102040820404,Uu,0,Uu,Uv⟩,⟨0x820820820,0x7fffc00000000000000000007fff0000000000000000007ffe0000078000001f800000007f00,0x2080000220410821102088208100000844111042008802100000108280580000818800081047000,0x7fffc00000000000000000007fff0000000000000000007ffe00000200000007000000000f00,0x2087fffe20410821102088208107fff8441110420088021007fff08280200000807000081040f00,0x2080000220410821102088208100000844111042008802100000108280000000800000081040000,Uz,0,Uz,0x41041040040001041041001040⟩]
set_option maxHeartbeats 0 in
lemma Un:Um=l5 c7 h5 Ri DS:=by decide +kernel
abbrev Uo:List g6:=[⟨0,CC Rk (g1 Um),Um⟩]
abbrev UA:=Uo.flatMap (fun s=>p6 c7 Rf Rj 13 (AC,s))
abbrev UB:=J3 c7 h5 Re Rf Rj 13
set_option maxHeartbeats 0 in
lemma UC:(UA.take 4).all UB=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma UD:((UA.drop 4).take 4).all UB=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma UE:(UA.drop 8).all UB=AC:=by decide +kernel
lemma UF:UA.all UB=AC:=G9 UC (n0 UD UE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma UG:Uo.all (y3 c7 h5 Re Rf Rj 14)=AC:=M2 c7 h5 Re Rf Rj 11 Uo (by decide +kernel) UF
lemma Ul:V c7 DS 14 DS:=bP Un (b4 (G (G Ry)) (N (F (G RJ)))) (I (c6 3071 (d9 (i7 (c5 aL (O (F (H RT))) (m2w [] (by decide) lX) (c5 aM (O (E (H RT))) (m2 [aL] (aD (N (H (H Rx))) (O (F (F RE))) (I (c6 3967 (d9 mM)) a6) (H (H TO)))) (c5 aO (O (G (H RT))) (m2 [aM,aL] (aD (N (H (H Rx))) (O (G (F RE))) (I (aD (N (G (E Rw))) (O (E (F RE))) (I mT a6) (E (G TN))) (I (aD (N (E (H Rx))) (N (E (F RE))) (I ml a6) (F (G TN))) a6)) (H (G TN)))) (c5 aP (O (H (F RT))) (m2w [aO,aM,aL] (by decide) (a4 (N (E (F RT))) lX)) (c5 aE (O (H (H RT))) (m2 [aP,aO,aM,aL] (aD (N (H (H Rx))) (O (H (E RE))) (I mZ (I (c6 4094 (d9 mM)) a6)) (E (E TN)))) (c5 aG (N (H (H RT))) (m2 [aE,aP,aO,aM,aL] (aD (N (H (H Rx))) (N (H (E RE))) (I lZ (I kI a6)) (F (E TN)))) (c5 aH (N (F (H RT))) (m2 [aG,aE,aP,aO,aM,aL] (aD (N (H (H Rx))) (N (F (E RE))) (I nd (I (a4 (N (G (F RT))) nd) a6)) (G (F TN)))) (b8 (b4 (N (H (H Rx))) (N (E (E RE)))) (I mM (I kT (I nh (aC ni nj (a4 (N (F (E RT))) nl) ie a6)))) SG))))))))))) (I (aD (O (G (H Rw))) (N (G (E RE))) (I kF (I (c6 3071 (d9 il)) (aC (c6 3071 (d9 nq)) (c6 3071 (d9 ik)) nr ns a6))) SH) (aC (i7 (c5 aM (N (G (G RT))) (b8 (b4 (N (H (F Rx))) (N (F (G RE)))) (I (b9 (O (F (G RT))) (a4 (O (H (G RT))) nv)) a6) (H (F TN))) (c5 aO (O (H (H RU))) (b8 (b4 (N (H (F Rx))) (O (E (G RE)))) (I (a4 (N (F (G RT))) (aD (O (H (F Rx))) (N (H (G RE))) (I (b9 (O (F (G RT))) (a4 (N (H (G RT))) ky)) a6) (F (F TN)))) a6) (G (H TN))) (c5 aR (N (H (H RU))) (b8 (b4 (N (H (F Rx))) (N (E (G RE)))) (I (b9 (N (E (H RQ))) nv) a6) (E (H TN))) (c5 aE (O (F (H RU))) (b8 (b4 (N (H (F Rx))) (O (G (G RE)))) (I (a4 (O (E (G RT))) ko) a6) (F (H TN))) (b8 (b4 (N (H (F Rx))) (N (G (G RE)))) (I (c6 3071 (d9 kg)) (aC (a4 (N (E (G RT))) nC) nE (c6 3071 (d9 kh)) (c6 3071 (d9 nq)) (aC (c6 3071 (d9 no)) (c6 3071 (d9 ij)) (c6 3071 (d9 iD)) (c6 3071 (d9 iN)) a6))) SI)))))) (a4 (N (G (F RU))) nV) (a4 (O (G (H RV))) (i7 (c5 aM (N (E (G RU))) (b8 (b4 (O (G (F Rx))) (N (F (F RF)))) (I (b9 (O (G (G RU))) nX) a6) (E (F TM))) (c5 aP (N (G (G RU))) (b8 (b4 (O (G (F Rx))) (O (E (F RF)))) (I (b9 (O (H (H RV))) nZ) a6) (F (F TM))) (c5 aR (N (H (H RV))) (b8 (b4 (O (G (F Rx))) (N (E (F RF)))) (I (b9 (O (E (H RQ))) (a4 (O (F (E RU))) lS)) a6) (H (F TM))) (c5 aE (O (F (H RV))) (b8 (b4 (O (G (F Rx))) (N (E (F RF)))) (I (b9 (N (F (H RV))) oa) a6) (G (H TM))) (c5 aG (O (E (H RV))) (b8 (b4 (O (G (F Rx))) (O (G (F RF)))) (I (a4 (O (E (E RU))) dk) a6) (E (H TM))) (c5 aH (N (E (H RV))) (b8 (b4 (O (G (F Rx))) (O (G (F RF)))) (I jW a6) (F (H TM))) (b8 (b4 (O (G (F Rx))) (N (G (F RF)))) (I (c6 3839 (d9 og)) (I (c6 3839 (d9 (a4 (O (H (G RU))) oe))) (I (c6 3839 (d9 oi)) (aC (a4 (O (F (G RU))) my) (c6 3839 (d9 (a4 (N (F (G RU))) mu))) (a4 (O (E (G RU))) my) dr a6)))) SM))))))))) (a4 (O (G (F RV))) (i7 (c5 aL (N (F (F RV))) (b8 (b4 (N (F (F Rw))) (N (H (E RF)))) (I (b9 (O (H (G RM))) fI) a6) (H (H TM))) (c5 aM (N (G (G RT))) (b8 (b4 (N (F (F Rw))) (O (E (E RB)))) (I (b9 (O (F (G RT))) iV) a6) (G (G TL))) (c5 aO (O (H (H RU))) (b8 (b4 (N (F (F Rw))) (N (H (E RF)))) (I (b9 (O (E (F RV))) mk) a6) (E (G TL))) (c5 aR (N (H (H RU))) (b8 (b4 (N (F (F Rw))) (O (G (E RB)))) (I ja a6) (H (F TS))) (c5 aE (O (F (H RU))) (b8 (b4 (N (F (F Rw))) (O (F (E RF)))) (I (a4 (N (H (F RV))) os) a6) (F (G TL))) (c5 aH (N (E (F RV))) (b8 (b4 (N (F (F Rw))) (N (H (E RF)))) (I (b9 (O (G (E RQ))) kH) a6) (H (G TL))) (b8 (b4 (N (F (F Rw))) (N (F (E RF)))) (aC nE (c6 3071 (d9 mo)) (c6 3071 (d9 np)) (c6 3071 (d9 jf)) (aC (c6 3071 (d9 iM)) (a4 (O (F (F RV))) aX) nr ns a6)) SN))))))))) (aC (c6 3071 (d9 (i7 (c5 aM (O (E (H RT))) (m2 [] oY) (c5 aO (O (G (H RT))) (m2 [aM] (aD (N (G (F Rx))) (O (H (H RG))) (I (a4 (N (G (H RW))) (i7 (c5 aL (N (E (H RW))) (b8 (b4 (O (G (G Rv))) (O (H (G RC)))) (I (aD (O (E (G Rv))) (O (G (E RC))) (I (b9 (N (G (E RM))) b5) a6) (E (H TL))) a6) (H (H TL))) (c5 aM (N (E (G RU))) (b8 (b4 (O (G (G Rv))) (O (H (G RC)))) (I (aD (O (E (G Rv))) (N (G (E RC))) (I (c6 3711 (d9 fE)) a6) (F (H TL))) a6) (G (G TK))) (c5 aQ (O (G (H RW))) (b8 (b4 (O (G (G Rv))) (O (G (G RF)))) (I (a4 (N (F (H RW))) iv) a6) (E (G TK))) (c5 aH (N (E (H RV))) (b8 (b4 (O (G (G Rv))) (N (H (G RC)))) (I jU a6) (F (G TK))) (b8 (b4 (O (G (G Rv))) (N (G (G RF)))) (I (a4 (O (E (H RW))) aT) (I mS (I (c6 3839 (d9 kS)) (aC (c6 3839 (d9 fE)) (c6 3839 (d9 kP)) (c6 3839 (d9 jx)) (c6 3839 (d9 jy)) a6)))) SS))))))) a6) (H (G TK)))) (c5 aP (O (H (F RT))) (m2w [aO,aM] (by decide) (i7 (c5 aM (O (G (E RW))) (b8 (b4 (N (G (F Rx))) (N (E (H RG)))) (I (b9 (O (G (E RS))) pe) a6) (E (E TK))) (c5 aO (N (G (E RW))) (b8 (b4 (N (G (F Rx))) (N (E (H RG)))) (I (b9 (O (H (H RV))) pe) a6) (F (E TK))) (c5 aQ (O (H (G RW))) (b8 (b4 (N (G (F Rx))) (N (E (H RG)))) (I (b9 (N (H (G RW))) pe) a6) (H (E TK))) (c5 aR (O (F (G RW))) (b8 (b4 (N (G (F Rx))) (O (G (H RG)))) (I (b9 (N (F (G RW))) pf) a6) (G (F TK))) (c5 aG (O (E (G RW))) (b8 (b4 (N (G (F Rx))) (N (G (H RG)))) (I (b9 (N (E (G RW))) pf) (aC (c6 3581 (d9 oX)) (a4 (O (E (F RW))) pg) (b9 (N (E (G RW))) pk) (b9 (N (E (G RW))) po) a6)) (H (F TA))) (c5 aH (O (G (G RW))) (b8 (b4 (N (G (F Rx))) (O (H (F RG)))) (I (b9 (N (G (G RW))) pe) (aC (c6 3579 (d9 oX)) (a4 (O (H (E RW))) pg) (b9 (N (G (G RW))) pk) (b9 (N (G (G RW))) po) a6)) (H (H TA))) (b8 (b4 (N (G (F Rx))) (N (H (F RG)))) (I pe (aC oR (a4 (N (F (E RW))) pt) pf oP (aC po (a4 (O (E (E RW))) fw) (a4 (N (E (E RW))) fw) (c6 3583 (d9 oV)) a6))) SV))))))))) (c5 aR (O (F (H RW))) (m2 [aP,aO,aM] (a4 (O (H (H RX))) oY)) (c5 aG (N (H (H RT))) (m2 [aR,aP,aO,aM] pA) (c5 aH (N (F (H RT))) (m2 [aG,aR,aP,aO,aM] (a4 (N (H (H RX))) pA)) (c5 aJ (N (E (H RT))) (m2 [aH,aG,aR,aP,aO,aM] (aD (N (G (F Rx))) (O (G (F RG))) (I pK (I (a4 (O (H (F RX))) pJ) a6)) (H (H TK)))) (c5 aK (N (G (H RT))) (m2 [aJ,aH,aG,aR,aP,aO,aM] (aD (N (G (F Rx))) (O (H (E RG))) (I (a4 (N (H (F RX))) (aD (N (E (H Rw))) (N (G (F RG))) (I kr a6) (G (G TJ)))) (I (c6 4063 (d9 oX)) a6)) (E (G TJ)))) (b8 (b4 (N (G (F Rx))) (N (H (E RG)))) (aC oX nh pQ pR a6) SX)))))))))))) kF iI (c6 3071 (d9 kT)) (aC nC (c6 3071 (d9 kh)) (c6 3071 (d9 ni)) (c6 3071 (d9 (a4 (O (E (F RX))) oe))) (aC (c6 3071 (d9 pU)) (c6 3071 (d9 pQ)) (c6 3071 (d9 ib)) iJ a6)))))) UG
abbrev Vm:=l5 c7 h5 Rm zS
abbrev Vn:List g6:=[⟨0,CC Rn (g1 Vm),Vm⟩]
set_option maxHeartbeats 0 in
lemma Vo:Vn.all (y3 c7 h5 Re Rf zD 14)=AC:=by decide +kernel
lemma Vl:V c7 zS 14 zS:=C3 (b4 (G (G Ry)) (O (E (G RJ)))) (aC rP rQ pK mD (aC lF jJ rL rM a6)) Vo
abbrev Vt:=0x40000000001000
abbrev Vu:=0x1000041040040
abbrev Vv:=0x40000000000
abbrev Vw:=0x40000041040000
abbrev Vx:=0x1000041000001
abbrev Vy:=0x40041000041040
abbrev Vz:=0x40000000041001
abbrev VA:=0x1000000000
abbrev VB:=0x40000040040040
abbrev VC:=0x40001001000
abbrev VD:=0x1040000000040
def Vq:List J:=[⟨63,0x7ffffff00000000000000000007fff,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208f0f,0x7ffffff000000000000000000070f0,0x38003c000e000e0007000f003800f000e0038007001c003fffffff0080844002002041020f0f0,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208000,Vt,0,Vt,0x1041041040041⟩,⟨4032,0x7ffffffffff8000000000000000000003ffff8000,0xc000c0007000300038003001c0030007001c000000000000006003010808020008000e1c71010,0x7ffffffffff80000000000000000000031e388000,0xc000c0007000300038003001c0030007001c7ffffffffff80060030108080200080031e389010,0xc000c0007000300038003001c0030007001c00000000000000600301080802000800000001010,Vu,0,Vu,0x40041000001001⟩,⟨0x3f000,0x7ffffffffff8000000000000000000000000001ffffc00000000,0x3000700038000c000c000c006000000000000003800e000c003800c020010840471c3800080020,0x7ffffffffff80000000000000000000000000018e3c400000000,0x3000700038000c000c000c00607ffffffffff803800e000c003800c02001084058e3c400080020,0x3000700038000c000c000c006000000000000003800e000c003800c02001084040000000080020,Vv,0,Vv,0x41001041041041⟩,⟨0x3f000000,0x7ffffffffffffffffffff00000000000000000000000000000000007ffffe000000000000000,0x4000000000000000000000000800400080000004000000200040010000224110000008004000000,0x7ffffffffffffffffffff00000000000000000000000000000000005dbeee000000000000000,0x4007ffffffffffffffffffff08004000800000040000002000400100005dbeee000008004000000,0x4000000000000000000000000800400080000004000000200040010000000000000008004000000,Vw,0,Vw,0x1041000001041⟩,⟨0xfc0000000,0x7ff80000000000000000000000000000000000000000000000000000ff800000000000000000000,0x78003c001f001e000f000f007800f001e007800f003c007801e00f8440221010410208104080,0x7ff8000000000000000000000000000000000000000000000000000007800000000000000000000,0x7fff8003c001f001e000f000f007800f001e007800f003c007801e0007c40221010410208104080,0x78003c001f001e000f000f007800f001e007800f003c007801e0000440221010410208104080,Vx,0,Vx,Vy⟩,⟨0x41041041,0xffff00000000000000000000000000001fff0000003e0000000000000ff,0x540894044901150214800001240850109022408481120414084a0000800002e0810408204100f0,0xffff00000000000000000000000000001fff0000001000000000000000f,0x5408940449011502148ffff1240850109022408481120414084bfff0800001008104082041000f,0x540894044901150214800001240850109022408481120414084a00008000000081040820410000,Vz,0,Vz,0x1041041000040⟩,⟨0x82082082,0x1ffff0000fff8000000000000000003fff8000000000003c1fe00000001f8000,0x2090204810220820000104100010012002400901120440001010204100002c1062081000188101,0x1ffff0000fff8000000000000000003fff800000000000100f80000000070000,0x209020481022083ffff1041fff9001200240090112047fff901020410000100f82081000070101,0x209020481022082000010410001001200240090112044000101020410000000002081000000101,VA,0,VA,0x41040041041041⟩,⟨0x104104104,0x1fff8000fffc00000000000000000000001fc0fe00000,0x481210090804420442012102280a482490400024820000a20a4805102022411010001c40e200202,0x1fff8000fffc000000000000000000000003801c00000,0x481210090804420442012102280a4824905fffa482fffca20a48051020224110100003801c00202,0x481210090804420442012102280a482490400024820000a20a48051020224110100000000000202,VB,0,VB,0x1041001001001⟩,⟨0x208208208,0x7ff800000001fffe0000000000000000000000000000000000000000ff807c00000000000000000,0x249012280000049202940490124022804901240288049012402907803c00204102040820404,0x7ff800000001fffe0000000000000000000000000000000000000000f8004000000000000000000,0x7ff824901229fffe0492029404901240228049012402880490124029f8004000204102040820404,0x249012280000049202940490124022804901240288049012402900000000204102040820404,Vx,0,Vx,Vy⟩,⟨0x410410410,0x3fffe0000000000000000000fffe0007fff00000000000000000780000007e03f0000000,0x1024402000008408880444084024208000088200004411082420084040058000400620310000808,0x3fffe0000000000000000000fffe0007fff00000000000000000200000001c00e0000000,0x10244023fffe8408880444084024208fffe8827fff44110824200840400200004001c00e0000808,0x1024402000008408880444084024208000088200004411082420084040000000400000000000808,VC,0,VC,0x41001040040041⟩,⟨0x820820820,0x7fffc00000000000000000007fff0000000000000000007ffe0000078000001f800000007f00,0x2080000220410821102088208100000844111042008802100000108280580000818800081047000,0x7fffc00000000000000000007fff0000000000000000007ffe00000200000007000000000f00,0x2087fffe20410821102088208107fff8441110420088021007fff08280200000807000081040f00,0x2080000220410821102088208100000844111042008802100000108280000000800000081040000,VD,0,VD,0x40001041041001⟩]
set_option maxHeartbeats 0 in
lemma Vr:Vq=l5 c7 h5 Ro D9:=by decide +kernel
abbrev Vs:List g6:=[⟨0,CC Rp (g1 Vq),Vq⟩]
abbrev VE:=Vs.flatMap (fun s=>p6 c7 Rf B9 13 (AC,s))
abbrev VF:=J3 c7 h5 Re Rf B9 13
set_option maxHeartbeats 0 in
lemma VG:(VE.take 1).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VH:((VE.drop 1).take 3).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VI:((VE.drop 4).take 1).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VJ:((VE.drop 5).take 2).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VK:((VE.drop 7).take 3).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VL:((VE.drop 10).take 3).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VM:((VE.drop 13).take 3).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VN:((VE.drop 16).take 6).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VO:((VE.drop 22).take 6).all VF=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma VP:(VE.drop 28).all VF=AC:=by decide +kernel
lemma VQ:VE.all VF=AC:=G9 VG (n0 VH (n0 VI (n0 VJ (n0 VK (n0 VL (n0 VM (n0 VN (n0 VO VP))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma VR:Vs.all (y3 c7 h5 Re Rf B9 14)=AC:=M2 c7 h5 Re Rf B9 11 Vs (by decide +kernel) VQ
lemma Vp:V c7 D9 14 D9:=bP Vr (b4 (G (G Ry)) (N (E (G RJ)))) (I (a4 (O (E (F R1))) (aD (N (H (F Rx))) (N (H (E RH))) (aC (c6 4094 (d9 kg)) pl (a4 (O (F (F R1))) aT) rj (aC (c6 4094 (d9 mn)) (c6 4094 (d9 rS)) (c6 4094 (d9 np)) (c6 4094 (d9 jz)) a6)) Td)) (I (a4 (O (F (G R1))) (i7 (c5 aH (N (E (H RP))) (b8 (b4 (N (H (E Rw))) (O (E (E RH)))) (I (a4 (N (E (F R1))) rV) a6) (G (E TH))) (c5 aI (N (G (E R1))) (b8 (b4 (N (H (E Rw))) (O (E (E RH)))) (I (a4 (O (G (F R1))) rV) a6) (E (E TH))) (c5 aJ (O (G (H RP))) (b8 (b4 (N (H (E Rw))) (N (E (E RH)))) (I (a4 (O (H (E R1))) (aD (O (G (G Rx))) (O (F (E RH))) (I (b9 (N (E (F RR))) rY) a6) (E (G TH)))) a6) (F (E TH))) (c5 aK (N (E (G RR))) (b8 (b4 (N (H (E Rw))) (O (G (E RH)))) (I (a4 (N (H (E R1))) r4) a6) (H (E TH))) (c5 aM (O (H (G R1))) (b8 (b4 (N (H (E Rw))) (N (G (E RH)))) (I os a6) (G (F TH))) (c5 aP (N (H (G R1))) (b8 (b4 (N (H (E Rw))) (O (H (G RH)))) (I (a4 (O (F (E R1))) os) a6) (E (F TH))) (b8 (b4 (N (H (E Rw))) (N (H (G RH)))) (aC (a4 (N (F (E R1))) nK) sd (a4 (O (G (E R1))) sc) r8 a6) Te))))))))) (aC (c6 4087 (d9 (a4 (O (E (H R2))) sC))) (a4 (N (E (H R2))) lS) iW kr (aC (c6 4087 (d9 sS)) (c6 4087 (d9 sY)) (c6 4087 (d9 mo)) (c6 4087 (d9 pU)) a6)))) VR
abbrev VV:=l5 c7 h5 Rq uJ
abbrev VW:List g6:=[⟨0,CC Rr (g1 VV),VV⟩]
set_option maxHeartbeats 0 in
lemma VX:VW.all (y3 c7 h5 Re Rf EH 14)=AC:=by decide +kernel
lemma VU:V c7 uJ 14 uJ:=C3 (b4 (G (G Ry)) (O (G (G RJ)))) (I s7 (aC jA lS mY oa (aC gw ri (c6 4094 (d9 (aD (N (F Ry)) (O (G (F RI))) (aC sY ni (aD (N (H (G Rv))) (N (E (F RI))) (I kQ a6) (H (F TE))) (a4 (O (E (E R2))) nl) a6) (N (E Tx))))) (c6 4094 (d9 sI)) a6))) VX
abbrev Wc:=0x40041000040000040000000
abbrev Wd:=0x1040000001000000001
abbrev We:=0x1000000001000000000000000
abbrev Wf:=0x1001040041001040041041040
abbrev Wg:=0x1040041000000000000000000000
abbrev Wh:=0x1040000000000041041000001000
abbrev Wi:=0x1041040001000040000041000000
abbrev Wj:=0x1001040040000040000000040
abbrev Wk:=0x1000041000000001000000000000
abbrev Wl:=0x1040000000000041001000001000
abbrev Wm:=0x40000040001000040041040001
abbrev Wn:=0x1041000001000040000
def VZ:List J:=[⟨63,0x7ffffff00000000000000000007fff,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208f0f,0x7ffffff000000000000000000070f0,0x38003c000e000e0007000f003800f000e0038007001c003fffffff0080844002002041020f0f0,0x38003c000e000e0007000f003800f000e0038007001c003800000000808440020020410208000,Wc,0,Wc,0x1041001000041001041001041041⟩,⟨4032,0x7ffffffffff8000000000000000000003ffff8000,0xc000c0007000300038003001c0030007001c000000000000006003010808020008000e1c71010,0x7ffffffffff80000000000000000000031e388000,0xc000c0007000300038003001c0030007001c7ffffffffff80060030108080200080031e389010,0xc000c0007000300038003001c0030007001c00000000000000600301080802000800000001010,Wd,0,Wd,0x1041041040001041040041041040⟩,⟨0x3f000,0x7ffffffffff8000000000000000000000000001ffffc00000000,0x3000700038000c000c000c006000000000000003800e000c003800c020010840471c3800080020,0x7ffffffffff80000000000000000000000000018e3c400000000,0x3000700038000c000c000c00607ffffffffff803800e000c003800c02001084058e3c400080020,0x3000700038000c000c000c006000000000000003800e000c003800c02001084040000000080020,We,0,We,0x1040041041040041041041041041⟩,⟨0xfc0000,0xfff8000000000000000000000000000000000001fe0000000000000,0x3c0078003c000f001f000f0000003c007801e003c00f001f003c00f004112008f88204102002040,0xfff8000000000000000000000000000000000001060000000000000,0x3c0078003c000f001f000f00fff83c007801e003c00f001f003c00f004112009068204102002040,0x3c0078003c000f001f000f0000003c007801e003c00f001f003c00f004112008008204102002040,Wf,0,Wf,0x1040040001000040001000000001⟩,⟨0x3f000000,0x7ffffffffffffffffffff00000000000000000000000000000000007ffffe000000000000000,0x4000000000000000000000000800400080000004000000200040010000224110000008004000000,0x7ffffffffffffffffffff00000000000000000000000000000000005dbeee000000000000000,0x4007ffffffffffffffffffff08004000800000040000002000400100005dbeee000008004000000,0x4000000000000000000000000800400080000004000000200040010000000000000008004000000,Wg,0,Wg,0x1000041041041041041041041⟩,⟨0xfc0000000,0x7ff80000000000000000000000000000000000000000000000000000ff800000000000000000000,0x78003c001f001e000f000f007800f001e007800f003c007801e00f8440221010410208104080,0x7ff8000000000000000000000000000000000000000000000000000007800000000000000000000,0x7fff8003c001f001e000f000f007800f001e007800f003c007801e0007c40221010410208104080,0x78003c001f001e000f000f007800f001e007800f003c007801e0000440221010410208104080,Wh,0,Wh,0x1041041041000000041040041⟩,⟨0x41041041,0xffff00000000000000000000000000001fff0000003e0000000000000ff,0x540894044901150214800001240850109022408481120414084a0000800002e0810408204100f0,0xffff00000000000000000000000000001fff0000001000000000000000f,0x5408940449011502148ffff1240850109022408481120414084bfff0800001008104082041000f,0x540894044901150214800001240850109022408481120414084a00008000000081040820410000,Wi,0,Wi,0x1040041001041000041041⟩,⟨0x82082082,0x1ffff0000fff8000000000000000003fff8000000000003c1fe00000001f8000,0x2090204810220820000104100010012002400901120440001010204100002c1062081000188101,0x1ffff0000fff8000000000000000003fff800000000000100f80000000070000,0x209020481022083ffff1041fff9001200240090112047fff901020410000100f82081000070101,0x209020481022082000010410001001200240090112044000101020410000000002081000000101,Wj,0,Wj,0x1040040001001041001041041001⟩,⟨0x104104104,0x1fff8000fffc00000000000000000000001fc0fe00000,0x481210090804420442012102280a482490400024820000a20a4805102022411010001c40e200202,0x1fff8000fffc000000000000000000000003801c00000,0x481210090804420442012102280a4824905fffa482fffca20a48051020224110100003801c00202,0x481210090804420442012102280a482490400024820000a20a48051020224110100000000000202,Wk,0,Wk,0x41000041041040041041041041⟩,⟨0x208208208,0x7ff800000001fffe0000000000000000000000000000000000000000ff807c00000000000000000,0x249012280000049202940490124022804901240288049012402907803c00204102040820404,0x7ff800000001fffe0000000000000000000000000000000000000000f8004000000000000000000,0x7ff824901229fffe0492029404901240228049012402880490124029f8004000204102040820404,0x249012280000049202940490124022804901240288049012402900000000204102040820404,Wl,0,Wl,0x1041041041000040041040041⟩,⟨0x410410410,0x3fffe0000000000000000000fffe0007fff00000000000000000780000007e03f0000000,0x1024402000008408880444084024208000088200004411082420084040058000400620310000808,0x3fffe0000000000000000000fffe0007fff00000000000000000200000001c00e0000000,0x10244023fffe8408880444084024208fffe8827fff44110824200840400200004001c00e0000808,0x1024402000008408880444084024208000088200004411082420084040000000400000000000808,Wm,0,Wm,0x1001041001040041001000001040⟩,⟨0x820820820,0x7fffc00000000000000000007fff0000000000000000007ffe0000078000001f800000007f00,0x2080000220410821102088208100000844111042008802100000108280580000818800081047000,0x7fffc00000000000000000007fff0000000000000000007ffe00000200000007000000000f00,0x2087fffe20410821102088208107fff8441110420088021007fff08280200000807000081040f00,0x2080000220410821102088208100000844111042008802100000108280000000800000081040000,Wn,0,Wn,0x1041041040000041040041001041⟩]
set_option maxHeartbeats 0 in
lemma Wa:VZ=l5 c7 h5 Rs (B 4095):=by decide +kernel
abbrev Wb:List g6:=[⟨0,CC Ru (g1 VZ),VZ⟩]
abbrev Wo:=Wb.flatMap (fun s=>p6 c7 Rf Rt 13 (AC,s))
abbrev Wp:=J3 c7 h5 Re Rf Rt 13
abbrev Wq:=J3 c7 h5 Re Rf Rt 12
set_option maxHeartbeats 0 in
lemma Wr:(Wo.take 2).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ws:((Wo.drop 2).take 1).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wt:((Wo.drop 3).take 2).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wu:((Wo.drop 5).take 6).all Wp=AC:=by decide +kernel
abbrev Ww:=((Wo.drop 11).take 1).flatMap (p6 c7 Rf Rt 12)
set_option maxHeartbeats 0 in
lemma Wx:(Ww.take 31).all Wq=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wy:(Ww.drop 31).all Wq=AC:=by decide +kernel
lemma Wz:Ww.all Wq=AC:=G9 Wx Wy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:((Wo.drop 11).take 1).all Wp=AC:=Ay c7 h5 Re Rf Rt 10 ((Wo.drop 11).take 1) (by decide +kernel) Wz
set_option maxHeartbeats 0 in
lemma WA:((Wo.drop 12).take 3).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WB:((Wo.drop 15).take 8).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WC:((Wo.drop 23).take 2).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WD:((Wo.drop 25).take 6).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WE:((Wo.drop 31).take 8).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WF:((Wo.drop 39).take 1).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WG:((Wo.drop 40).take 4).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WH:((Wo.drop 44).take 9).all Wp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma WI:(Wo.drop 53).all Wp=AC:=by decide +kernel
lemma WJ:Wo.all Wp=AC:=G9 Wr (n0 Ws (n0 Wt (n0 Wu (n0 Wv (n0 WA (n0 WB (n0 WC (n0 WD (n0 WE (n0 WF (n0 WG (n0 WH WI))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WK:Wb.all (y3 c7 h5 Re Rf Rt 14)=AC:=M2 c7 h5 Re Rf Rt 11 Wb (by decide +kernel) WJ
lemma VY:V c7 (B 4095) 14 (B 4095):=bP Wa (b4 (G (G Ry)) (N (G (G RJ)))) (I (i7 (c5 aE (O (H (H RT))) (m2 [] (aD (O (O (E Ry))) (N (G (F RI))) (I s7 a6) (H (G TG)))) (c5 aL (O (F (H RT))) (m2 [aE] (aD (O (O (E Ry))) (O (G (E RI))) (I (i7 (c5 aM (N (E (H RM))) (b8 (b4 (N (O (E Ry))) (O (F (E RI)))) (I r4 a6) (F (E TG))) (c5 aO (O (G (H RM))) (b8 (b4 (N (O (E Ry))) (N (F (E RI)))) (I (b9 (N (F (G RL))) mF) a6) (H (E TG))) (c5 aP (N (F (F RR))) (b8 (b4 (N (O (E Ry))) (O (F (E RI)))) (I tc a6) (G (F TG))) (c5 aH (N (H (G RM))) (b8 (b4 (N (O (E Ry))) (N (F (E RI)))) (I (b9 (N (E (H RK))) mg) a6) (E (F TG))) (c5 aI (N (E (G R2))) (b8 (b4 (N (O (E Ry))) (O (E (E RI)))) (I (a4 (N (E (E R2))) os) a6) (F (F TG))) (c5 aJ (O (F (G RM))) (b8 (b4 (N (O (E Ry))) (O (E (E RI)))) (I (a4 (O (G (E R2))) dp) a6) (H (F TG))) (b8 (b4 (N (O (E Ry))) (N (E (E RI)))) (I tf (aC (a4 (N (G (E R2))) nK) (a4 (O (H (G R2))) tf) (aD (N (O (H Ry))) (N (H (E RI))) (I (a4 (N (H (G R2))) (aD (O (F (F Rv))) (N (F (E RH))) (I fz a6) (E (E TG)))) (I fB a6)) (N (O (F Ty)))) (c6 4031 (d9 (a4 (O (F (G R2))) mw))) (aC (a4 (N (F (G R2))) my) (c6 4031 (d9 tp)) fB (c6 4031 (d9 lu)) a6))) Tk)))))))) a6) (G (H TG)))) (c5 aH (N (F (H RT))) (m2w [aL,aE] (by decide) (i7 (c5 aE (O (E (G RN))) (b8 (b4 (O (O (E Ry))) (O (F (G RI)))) (I (b9 (O (H (G RP))) ts) a6) (G (G TF))) (c5 aI (O (F (G RP))) (b8 (b4 (O (O (E Ry))) (O (F (G RI)))) (I (b9 (O (H (F R4))) ts) a6) (E (G TF))) (c5 aJ (O (G (G RN))) (b8 (b4 (O (O (E Ry))) (O (F (G RI)))) (I (b9 (N (E (E RV))) ts) a6) (F (G TF))) (c5 aK (N (H (F R4))) (b8 (b4 (O (O (E Ry))) (N (F (G RI)))) (I (b9 (O (F (F R4))) (aD (H (G Ry)) (O (H (G RI))) (I jj a6) (F (H TG)))) a6) (H (G TF))) (c5 aM (N (E (G RP))) (b8 (b4 (O (O (E Ry))) (O (E (G RI)))) (I (b9 (O (G (G RP))) mh) (aC (b9 (N (G (H RL))) (a4 (O (G (G R2))) lS)) (b9 (O (G (G RP))) tw) jT (b9 (N (G (H RL))) nL) a6)) (N (O (G Tz)))) (c5 aO (N (G (G RP))) (b8 (b4 (O (O (E Ry))) (N (E (G RI)))) (I (b9 (O (H (H RL))) tx) (aC (b9 (O (H (H RL))) (a4 (N (H (H R4))) qB)) rf jV (a4 (O (F (H R4))) ev) a6)) (H (F TB))) (b8 (b4 (O (O (E Ry))) (O (G (G RI)))) (I tx (I mg (aC jj (a4 (N (F (H R4))) mg) (a4 (O (E (H R4))) jj) tw (aC (a4 (N (E (H R4))) nK) (a4 (O (G (H R4))) lh) (a4 (N (G (H R4))) (aD (F (G Ry)) (N (H (G RI))) (I fw (I lg a6)) (H (H TG)))) me a6)))) Tl))))))))) (c5 aM (O (E (H RT))) (m2 [aH,aL,aE] tK) (c5 aI (O (F (H R5))) (m2 [aM,aH,aL,aE] tN) (c5 aO (O (G (H RT))) (m2 [aI,aM,aH,aL,aE] (aD (O (O (E Ry))) (O (G (E RI))) (I (aD (N (O (E Ry))) (N (F (H RJ))) (I mF (I mG a6)) (G (F TF))) a6) (E (F TF)))) (c5 aJ (N (E (H RT))) (m2 [aO,aI,aM,aH,aL,aE] (aD (O (O (E Ry))) (N (E (H RJ))) (I (a4 (O (G (F R4))) (aD (N (H Ry)) (O (E (H RJ))) (I mD a6) (F (F TF)))) (I rQ a6)) (H (F TF)))) (c5 aP (O (H (F RT))) (m2 [aJ,aO,aI,aM,aH,aL,aE] (a4 (N (G (F R4))) tK)) (c5 aK (N (G (H RT))) (m2 [aP,aJ,aO,aI,aM,aH,aL,aE] (a4 (O (H (E R4))) tN)) (c5 aR (O (F (H RW))) (m2 [aK,aP,aJ,aO,aI,aM,aH,aL,aE] (aD (O (O (E Ry))) (O (H (F RJ))) (I ua (I (a4 (N (E (E R4))) ua) a6)) (G (H TF)))) (b8 (b4 (O (O (E Ry))) (N (G (F RJ)))) (I (i7 (c5 aE (O (H (H RT))) (m2w [] (by decide) (i7 (c5 aH (N (E (H RP))) (b8 (b4 (N (O (E Ry))) (N (F (E RI)))) (I (b9 (O (H (G RP))) mg) a6) (E (H TF))) (c5 aI (N (G (E R1))) (b8 (b4 (N (O (E Ry))) (O (F (E RI)))) (I (a4 (O (G (E R4))) rV) a6) (F (H TF))) (c5 aJ (O (G (H RP))) (b8 (b4 (N (O (E Ry))) (O (F (F RJ)))) (I lw a6) (H (H TF))) (c5 aK (N (E (G RR))) (b8 (b4 (N (O (E Ry))) (N (F (F RJ)))) (I (a4 (N (G (E R4))) tc) a6) (G (G TE))) (c5 aM (O (H (G R1))) (b8 (b4 (N (O (E Ry))) (O (E (E RI)))) (I (a4 (O (H (G R4))) os) a6) (E (G TE))) (c5 aO (O (F (G R4))) (b8 (b4 (N (O (E Ry))) (N (F (E RI)))) (I (b9 (N (F (H RL))) mF) a6) (F (G TE))) (b8 (b4 (N (O (E Ry))) (O (E (F RJ)))) (I nK (I (aD (N (O (H Ry))) (N (H (F RJ))) (I sd a6) (O (F Tv))) (I my (aC (c6 4094 (d9 fF)) (c6 4094 (d9 lu)) (a4 (N (H (G R4))) aX) lR a6)))) Tn))))))))) (b8 (b4 (N (O (E Ry))) (N (E (F RJ)))) (I mw (I sX (aC tp (a4 (N (F (G R4))) mu) fG oW a6))) To))) (I (a4 (O (E (G R4))) mo) (aC um (a4 (N (E (G R4))) um) (a4 (O (G (G R4))) nl) (a4 (N (G (G R4))) sX) (aC (a4 (O (H (H R5))) mu) tY rS (a4 (N (H (H R5))) ie) a6)))) Tp)))))))))))) (I sS (I (i7 (c5 aL (O (F (H RT))) (m2 [] (aD (N (E (E Rw))) (O (H (E RJ))) (I gu a6) (H (G TE)))) (c5 aE (O (H (H RT))) (m2 [aL] (aD (N (E (E Rw))) (O (E (E RJ))) (I (i7 (c5 aG (O (E (H RP))) (b8 (b4 (N (H (E Rv))) (N (H (E RJ)))) (I gV a6) (G (E TE))) (c5 aH (N (E (H RP))) (b8 (b4 (N (H (E Rv))) (N (H (E RJ)))) (I gW a6) (E (E TE))) (c5 aJ (O (G (H RP))) (b8 (b4 (N (H (E Rv))) (O (F (E RJ)))) (I pD a6) (G (G TA))) (c5 aL (N (G (H RP))) (b8 (b4 (N (H (E Rv))) (N (H (E RJ)))) (I fQ a6) (E (G TA))) (b8 (b4 (N (H (E Rv))) (N (F (E RJ)))) (I pl (I aT (aC df (c6 4094 (d9 (a4 (N (F (H R5))) ie))) (c6 4094 (d9 gp)) (c6 4094 (d9 kP)) a6))) Tq)))))) (I jA a6)) (F (G TA)))) (c5 aM (O (E (H RT))) (m2 [aE,aL] (aD (N (E (E Rw))) (N (E (E RJ))) (I jS a6) (H (G TA)))) (c5 aG (N (H (H RT))) (m2 [aM,aE,aL] (aD (N (E (E Rw))) (O (G (E RJ))) (I jG (I kE a6)) (N (G Ty)))) (c5 aO (O (G (H RT))) (m2 [aG,aM,aE,aL] (aD (N (E (E Rw))) (N (E (E RJ))) (I qR a6) (N (O (G Ty))))) (c5 aH (N (F (H RT))) (m2 [aO,aG,aM,aE,aL] (aD (N (E (E Rw))) (N (G (E RJ))) (I jR (I kN a6)) (O (O (G Ty))))) (c5 aQ (N (E (H R5))) (m2 [aH,aO,aG,aM,aE,aL] (aD (N (E (E Rw))) (O (H (G RJ))) (I iI a6) (N (G Tw)))) (c5 aJ (N (E (H RT))) (m2 [aQ,aH,aO,aG,aM,aE,aL] (aD (N (E (E Rw))) (N (G (E RJ))) (I jK (I pJ a6)) (N (O (G Tw))))) (b8 (b4 (N (E (E Rw))) (N (H (G RJ)))) (I sO (I kg (aC gq ib gr (a4 (O (E (H R5))) iC) (aC iE gn iF fF a6)))) Tr)))))))))) (aC mM sC oX mo (aC sN il kh mq (aC nj (a4 (O (G (H R5))) mo) sP sQ (aC pU sR oi no a6))))))) WK
abbrev WL:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WM:e5 c7 h5 Re Rf 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WN:(u8 Rf 0 0 14 [] c7 (l5 c7 h5 [] a5)).all (fun s=>WL.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WO:d5 c7 14:=fD WM h9 WN (I (i0 h9 i1 (N (G (H R5))) (aD (N (E (H Rv))) (O (G (H Rz))) (I (a4 (O (E (F RK))) dc) a6) (N (G TU)))) (I (i0 h9 i1 (O (H (F R5))) (aD (N (E (F Rv))) (O (G (F Rz))) (aC (a4 (N (G (F RK))) dh) (a4 (O (F (E RK))) dk) (a4 (N (E (E RK))) dp) (a4 (O (H (G RK))) (aD (O (E (F Rv))) (N (E (F Rz))) (I (b9 (N (G (E RK))) ds) a6) (O (F Tx)))) a6) Sc)) (I (i0 h9 i1 (N (H (F R5))) (a4 (O (E (G RK))) (aD (N (G (F Rv))) (O (H (E Rz))) (I (a4 (N (H (G RK))) dw) (I (a4 (O (F (G RK))) dw) (I (b9 (N (F (F RK))) dz) a6))) (H Tt)))) (I (i0 h9 i1 (O (F (F R5))) (aD (N (H (E Rv))) (N (F (E Rz))) (I (a4 (N (E (G RK))) dk) (aC dh (a4 (O (G (G RK))) ec) (a4 (N (H (H RL))) ef) (b9 (O (F (H RL))) ee) a6)) (N (F Tt)))) (I (i0 h9 i1 (N (F (F R5))) ep) (I (i0 h9 i1 (O (E (F R5))) fc) (I (i0 h9 i1 (N (E (F R5))) (i7 (c5 aL (O (G (E RO))) (b8 (b4 (O (H (E Rw))) (N (H (F RC)))) (I (b9 (N (F (H RQ))) gv) a6) (H (E TR))) (c5 aM (N (G (E RO))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (O (H (G RO))) gU) a6) (G (F TR))) (c5 aO (N (H (G RO))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (O (E (H RQ))) hZ) a6) (E (F TR))) (c5 aQ (O (F (G RO))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (N (E (H RQ))) hZ) a6) (F (F TR))) (c5 aE (N (F (G RO))) (b8 (b4 (O (H (E Rw))) (N (F (F RC)))) (I fc (I (b9 (O (E (G RO))) hZ) (aC (b9 (O (E (G RO))) it) (b9 (O (E (G RO))) iS) (b9 (O (E (G RO))) jr) (b9 (O (G (H RQ))) gS) (aC (b9 (O (E (G RO))) ia) (b9 (O (G (H RQ))) jA) ey (aD (N (G (H Rv))) (N (F (G RB))) (I (b9 (O (E (G RO))) dg) (I (b9 (O (E (G RO))) jB) a6)) (F (H TC))) a6)))) (H (F TR))) (c5 aH (N (E (G RO))) (b8 (b4 (O (H (E Rw))) (O (E (F RC)))) (I (b9 (O (F (H RL))) kd) a6) (G (H TR))) (b8 (b4 (O (H (E Rw))) (N (E (F RC)))) (I it (I iS (aC jr hW (a4 (O (H (H RQ))) fo) jI (aC (c6 2047 (d9 il)) jo (c6 2047 (d9 kh)) iq a6)))) Ss))))))))) (I (i0 h9 i1 (O (G (F R5))) (a4 (N (G (H RQ))) dc)) (I (i0 h9 i1 (N (G (F R5))) kn) (I (i0 h9 i1 (O (H (E R5))) ku) (I (i0 h9 i1 (N (H (E R5))) (aD (N (E (E Rw))) (N (F (E RC))) (I (b9 (O (G (E RQ))) iH) (aC (a4 (N (H (E RQ))) dk) (a4 (O (F (E RQ))) gi) (a4 (N (E (E RQ))) (aD (O (E (E Rw))) (O (F (E RC))) (I (b9 (O (E (E RQ))) kz) a6) (H (G TC)))) (c6 3067 (d9 kf)) (aC (c6 3067 (d9 iD)) (c6 3067 (d9 iE)) (c6 3067 (d9 ic)) (b9 (O (G (E RQ))) ky) a6))) Su)) (I Ug (I (i0 h9 i1 (N (F (E R5))) (a4 (N (E (H RR))) ep)) (I Ul (I (i0 h9 i1 (O (E (E R5))) pZ) (I (i0 h9 i1 (N (E (E R5))) (aD (N (E (F Rv))) (N (F (E RG))) (I (b9 (N (E (E RX))) oN) (aC (a4 (O (F (E RX))) dp) (b9 (O (G (E RX))) (a4 (N (F (E RX))) df)) (b9 (O (G (E RX))) (a4 (O (E (E RX))) df)) (c6 3567 (d9 oW)) a6)) (O (H Tw)))) (I (i0 h9 i1 (O (G (E R5))) (a4 (O (E (G RX))) qk)) (I (i0 h9 i1 (N (G (E R5))) (a4 (N (F (H RY))) qt)) (I (i0 h9 i1 (O (H (G R5))) (a4 (O (E (H RY))) qr)) (I (i0 h9 i1 (N (H (G R5))) (a4 (N (E (H RY))) dc)) (I (i0 h9 i1 (O (F (G R5))) (a4 (N (G (G RY))) qO)) (I (i0 h9 i1 (N (F (G R5))) (a4 (O (H (H RZ))) dc)) (I (i0 h9 i1 (O (E (G R5))) (b9 (N (E (G R5))) q5)) (I (i0 h9 i1 (O (G (G R5))) (aD (O (G (F Rw))) (N (H (H RH))) (I (a4 (N (H (F RZ))) ku) a6) (E (H TJ)))) (I (i0 h9 i1 (N (G (G R5))) (b9 (N (H (E RK))) q5)) (I (i0 h9 i1 (H (H Sa)) (b9 (F (H Sa)) q5)) (I (i0 h9 i1 (E (H Sa)) (b9 (N (F (H RL))) q5)) (I (i0 h9 i1 (O (G (H Sa))) q5) (I (i0 h9 i1 (N (G (H Sa))) (a4 (O (F (F RZ))) dc)) (I (i0 h9 i1 (H (F Sa)) (a4 (N (F (F RZ))) kn)) (I (i0 h9 i1 (F (F Sa)) (a4 (O (E (F RZ))) (aD (O (H (G Rx))) (O (F (H RH))) (I fc a6) (F (H TJ))))) (I (i0 h9 i1 (E (F Sa)) (a4 (O (G (F RZ))) (aD (N (E (H Rv))) (O (G (H Rz))) (I (a4 (N (E (F RZ))) ep) a6) (H (H TJ))))) (I (i0 h9 i1 (O (G (F Sa))) (a4 (O (H (E RZ))) (aD (N (H (E Rv))) (N (F (H RH))) (I rf (aC jU dk ef (b9 (N (H (E RK))) q4) a6)) (E (G TD))))) (I (i0 h9 i1 (N (G (F Sa))) rl) (I (i0 h9 i1 (H (E Sa)) (i7 (c5 aL (O (F (E RS))) (b8 (b4 (O (H (E Rw))) (N (H (F RC)))) (I (b9 (O (G (E RM))) gv) a6) (E (F TI))) (c5 aO (N (F (E RS))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (O (G (G RU))) gU) a6) (F (F TI))) (c5 aQ (O (G (G RZ))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (O (F (G RT))) gU) a6) (H (F TI))) (c5 aR (O (H (G RV))) (b8 (b4 (O (H (E Rw))) (O (F (F RC)))) (I (b9 (O (H (G RO))) gU) a6) (G (H TI))) (c5 aE (N (G (E RS))) (b8 (b4 (O (H (E Rw))) (N (F (F RH)))) (I rl (I rk (aC (b9 (O (H (F RV))) jS) (b9 (O (H (F RV))) pt) (b9 (O (H (F RV))) iV) (b9 (O (H (F RV))) (aD (N (H (G Rx))) (N (E (H RH))) (I qA a6) (G (G TI)))) (aC (b9 (N (H (H RK))) (aD (N (F (G Rv))) (O (G (H RH))) (I ri a6) (E (G TI)))) aV (b9 (N (H (H RK))) ri) aZ a6)))) (E (H TI))) (b8 (b4 (O (H (E Rw))) (O (E (F RH)))) (I gT (I (a4 (O (E (E RZ))) gS) (aC (a4 (N (F (G RZ))) (i7 (c5 aG (O (G (H RX))) (b8 (b4 (O (F (G Rx))) (N (H (F RH)))) (I (a4 (O (G (E RZ))) (aD (N (F (E Rv))) (N (G (H RH))) (I (b9 (N (E (E RZ))) ft) a6) (F (G TI)))) a6) (E (E TI))) (c5 aH (O (E (E RR))) (b8 (b4 (O (F (G Rx))) (N (H (F RH)))) (I (a4 (N (G (E RZ))) (aD (N (F (E Rv))) (O (H (F RH))) (I (b9 (N (G (G RM))) aU) a6) (H (G TI)))) a6) (F (E TI))) (c5 aI (N (E (E RR))) (b8 (b4 (O (F (G Rx))) (N (H (F RH)))) (I (a4 (N (H (G RZ))) (aD (N (F (E Rv))) (N (G (H RH))) (I (b9 (O (H (G RZ))) ft) a6) (G (E TI)))) a6) (H (E TI))) (c5 aL (O (G (E RR))) (b8 (b4 (O (F (G Rx))) (N (H (F RH)))) (I gg a6) (G (F TI))) (b8 (b4 (O (F (G Rx))) (O (F (F RH)))) (I jl (aC pH pI gh (c6 4079 (d9 fG)) (aC jk (a4 (O (F (G RZ))) dr) lC (c6 4079 (d9 ii)) a6))) Tb))))))) jS pt qA (aC (a4 (O (E (G RZ))) jI) (a4 (N (E (G RZ))) jn) (c6 3967 (d9 oi)) jm a6)))) Tc)))))))) (I (i0 h9 i1 (F (E Sa)) (a4 (N (G (G RZ))) qk)) (I (i0 h9 i1 (E (E Sa)) (a4 (O (H (H R1))) kn)) (I (i0 h9 i1 (O (G (E Sa))) (a4 (N (H (H R1))) qi)) (I (i0 h9 i1 (N (G (E Sa))) (a4 (O (F (H R1))) qr)) (I (i0 h9 i1 (H (G Sa)) (a4 (N (F (H R1))) qt)) (I (i0 h9 i1 (O (F (G Sa))) (a4 (O (E (H R1))) (aD (N (F (G Rx))) (N (E (F RH))) (I pZ a6) (F (H TI))))) (I (i0 h9 i1 (N (F (G Sa))) (aD (O (E (G Rx))) (O (G (F RH))) (I gv a6) (H (H TI)))) (I (i0 h9 i1 (E (G Sa)) (a4 (N (E (H R1))) qO)) (I Vl (I Vp (I (i0 h9 i1 (O (G (G Sa))) (aD (O (O (F Ry))) (N (F (F RI))) (I kd a6) (F (G TG)))) (I (i0 h9 i1 (N (G (G Sa))) (aD (N (O (F Ry))) (O (E (F RI))) (I jG (I sh (aC lZ (a4 (O (H (E R2))) lS) oB (a4 (N (H (E R2))) gw) (aC (a4 (O (F (E R2))) gw) (c6 4093 (d9 lW)) (c6 4093 (d9 oe)) hE a6)))) Tj)) (I VU (I VY a6)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ct g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(9580529057:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
 exact WO hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem WP (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (9580529057:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124980__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def WQ:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,8]⟩,⟨.or,[1,11]⟩,⟨.or,[2,7]⟩,⟨.not,[12]⟩,⟨.or,[10,12]⟩,⟨.or,[2,13]⟩,⟨.or,[3,13]⟩,⟨.and,[5,9]⟩,⟨.or,[6,17]⟩,⟨.and,[16,20]⟩,⟨.and,[14,18]⟩,⟨.or,[21,22]⟩,⟨.or,[4,19]⟩,⟨.and,[15,24]⟩,⟨.or,[25,23]⟩],26⟩
theorem WR:PEqualNP.MetaComplexity.FanInTwo WQ:=by
 intro g hg
 simp only [WQ,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124980__k15_aux
open PEqualNP.Outside.V_meta_124980__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124980__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨WQ, WR, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => WP C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
