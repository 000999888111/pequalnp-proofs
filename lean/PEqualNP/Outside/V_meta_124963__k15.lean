import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124963__k15_aux
-- Extension-lifting framework (vgVtM/vgVpM/vgVm/vgVn) adapted from V_meta_124776__k15.lean (PR #180024, Apache-2.0).
open Bool renaming rec → AA, false → AB, true → AC, or_eq_false_iff → BO, toNat_true → BP, and_self → CB
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BE, any_eq_false → BG, getElem?_eq_none → BH, mem_append_right → BJ, mem_flatMap → BK, filter_cons → BL, reverse_nil → BM, perm_middle → BN, reverse → BT, toFinset_cons → BW, mem_singleton → BX, getElem?_map → BZ
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, testBit_shiftRight → BF, sub → BU, le_succ_of_le → BY, xor_assoc → CA, mul → CC, pow → CD
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AQ, union_subset_union_right → AR, mem_image_of_mem → AU, disjoint_empty_right → AW, filter_insert → AX, singleton_injective → AY, mem_union → AZ, insert_erase → BQ, notMem_empty → BR, empty_subset → BS, insert_comm → BV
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
def l6:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l6 k (nu - 1) (insert z av))
def n3:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n3 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n3 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n3 u (un - 1) (insert z d) av)
def Mw (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t4 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Mw bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j1:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t4 bop uop AB s z s'/\j1 nu zs s') \/
   (0 < nu/\t4 bop uop AC s z s'/\j1 (nu - 1) zs s')
variable {bop uop goal}
lemma F3 {k e d:ℕ} {o:ac α} (h:l6 bop uop goal k e o) (g:e<=d):l6 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma O5 {k n c nu2:ℕ} {f:ac α} (h:l6 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l6 bop uop goal n nu2 f:=by
 have i:l6 bop uop goal k nu2 f:=F3 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I9 {k nu:ℕ} {f e:ac α} (h:l6 bop uop goal k nu f) (c:f ⊆ e):l6 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Cd {u un:ℕ} {d j i:ac α} (h:n3 bop uop u un d j) (f:i ⊆ j):n3 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Lm {u un m f:ℕ} {d r:ac α} (p:n3 bop uop u un d r) (s:l6 bop uop goal m f r):l6 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using F3 (I9 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Kz {u un:ℕ} {c d:ac α} (h:n3 bop uop u un c d):n3 bop uop (u+1) un c d:=inl h
lemma Lb {u un:ℕ} {d g:ac α} (h:n3 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n3 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Lc {u un:ℕ} {d m:ac α} (h:n3 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n3 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Kx {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n3 bop uop u un h s) (p:t4 bop uop e s z m):n3 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Cd (Lb o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Cd (Lc o l i) (bR z d)
lemma Ky {d c:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal d g s) (i:d<=c):j1 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Lk {k nu:ℕ} {l:ac α} (h:l6 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j1 bop uop goal nu m s:=by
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
      simpa[c,BQ f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BY d,t,sub,Ky g (by omega)⟩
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
lemma Kq {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):l6 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,I9 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,I9 m e⟩)
lemma p6 {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma jN (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma jO (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:j1 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Ck (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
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
def O2 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Mw bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n0:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (O2 bop uop AB ls s z s'/\n0 nu z zs s') \/
   (0 < nu/\O2 bop uop AC ls s z s'/\n0 (nu - 1) z zs s')
variable {bop uop goal}
lemma o3 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:n0 bop uop goal nu p j s):j1 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma jV {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:n0 bop uop goal nu m i s) (l:s.card=i.length+1):n0 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma lC {o m:aa} {s0 s1 g9:ac ℕ} {c j:ℕ} (h1:t4 bop uop o s0 c s1) (h2:t4 bop uop m s1 j g9) (b2:¬ O2 bop uop m c s1 j g9):(∃ d2 ⊆ s0,t4 bop uop o d2 c g9)\/(j < c/\∃ sm,t4 bop uop m s0 j sm/\t4 bop uop o sm c g9):=by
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
def K0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\K0 xs ys)
 | _,_=>False
lemma jU (c:W ℕ) {e d:W ℕ} (h:K0 e d):K0 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma lS:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ K0 m h:=by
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
def t9 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t4 bop uop AB s0 z sm/\t9 bop uop un zs sm s) \/
   (0 < un/\t4 bop uop AC s0 z sm/\t9 bop uop (un - 1) zs sm s)
lemma kI {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:t9 bop uop d p f l) (s:t9 bop uop e q l j):t9 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma lD {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:t9 bop uop un p f e) (g:t4 bop uop c e z d):t9 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply kI h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma jD {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:t9 bop uop d p f j) (r:j1 bop uop goal e q j):j1 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma jR {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:t9 bop uop un p r s):n3 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n3 bop uop u d f o->t9 bop uop c p o l ->
   n3 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Kx q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Kx q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma jJ:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),t9 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\t9 bop uop c L e d/\t4 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BP];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma kG {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j1 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j1 bop uop goal o ys l3)->¬ K0 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->t9 bop uop h m s0 s->j1 bop uop goal f l s->n0 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t4 bop uop p s z2 c ->
    j1 bop uop goal i l c ->
    O2 bop uop p (m.getLastD 0) s z2 c /\
    n0 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:O2 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g9,hz,hs,s1⟩;exact ⟨A,m0,g9,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BT h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      jJ d.reverse h z1 s0 s (hp ▸ b0)
     rcases lC o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n3 bop uop d.reverse.length e1 d3 l3 :=
        Cd (jR p0 a0) e4
       have a2:j1 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BP];omega,q,by simpa using e⟩⟩
       have l1:l6 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Kq a2
       have h0:l6 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        F3 (Lm k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Lk h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:j1 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:j1 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BP];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BP];omega,d1,by simpa using h1⟩⟩
       have e3:j1 bop uop goal o ys s0 :=
        Ky (jD a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:K0 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact jU d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':t9 bop uop (h+p.toNat) (m++[z2]) s0 c:=lD b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma lF {k nu:ℕ} {g:ac ℕ} (h:l6 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n0 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Lk h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j1 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  lS t (fun xs=>∃ s ⊆ g,j1 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=kG y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma nL {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma nZ {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma U1 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 nL L f c e d
lemma C8 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 nZ L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma nN {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma V0 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma nX {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma i1 (a b:ℕ):lor a b=a|||b:=rfl
lemma w9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i9 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma X2 (x l:ℕ):d5 x l=(x/64^l) % 64:=by
 unfold d5;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma p9 (x:ℕ):d5 x 0=x % 64:=by rw[X2];simp
lemma p8 (x l:ℕ):d5 x (l+1)=d5 (x/64) l:=by rw[X2,X2,Nat.div_div_eq_div_mul,ch,ci]
lemma x9 (x y l:ℕ):d5 (x&&&y) l=d5 x l&&&d5 y l:=by unfold d5;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma v9 (x y l:ℕ):d5 (x|||y) l=d5 x l|||d5 y l:=by unfold d5;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ch:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 x l+d5 y l < 64)->x+y < 64^L/\∀ l < L,d5 (x+y) l=d5 x l+d5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[p9] using c 0 (AG L)
  have d:∀ l < L,d5 (x/64) l+d5 (y/64) l < 64:=fun l h=>by
   simpa[p8] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[p9,p9,p9,f]
    | succ l=>rw[p8,p8,p8,g];exact e l (cw h)
lemma n1:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 y l<=d5 x l)->x - y < 64^L/\∀ l < L,d5 (x - y) l=d5 x l - d5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[p9] using g 0 (AG L)
  have c:∀ l < L,d5 (y/64) l<=d5 (x/64) l:=fun l e=>by
   simpa[p8] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d5 b l<=d5 a l)->b<=a:=by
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
def g4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g4 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma v8:∀ (L x:ℕ),x < 64^L->(x&&&g4 L=g4 L<->∀ l < L,32<=d5 x l):=by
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
    | zero=>rw[p9];exact z
    | succ l=>rw[p8];exact m l (cw p)
  . intro h;exact ⟨by simpa[p9] using h 0 (AG L),
     fun l p=>by simpa[p8] using h (l+1) (BA p)⟩
lemma V3 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d5 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m2],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold m2;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[p9];simp only[BB];omega
    | succ l =>
     rw[p8];have f:((32+K - p.2)+64*m2 K d)/64=m2 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma v7 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Dp {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma X8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma mA {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma kR {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma lE {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma mB {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma mJ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v0 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def o5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o5 n
lemma lJ (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o5;rw[ch,ci];omega
lemma Cf (L l:ℕ) (e:l < L):d5 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o5;cases l with
  | zero=>rw[p9];omega
  | succ l =>
   rw[p8];have c:(1+64*o5 L)/64=o5 L:=by omega
   rw[c];exact d l (cw e)
lemma jI (L:ℕ):g4 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g4 o5;rw[c];omega
lemma kW (L:ℕ):shiftRight (g4 L) 5=o5 L:=by
 change (g4 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,jI];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Dg (x y l:ℕ):d5 (x^^^y) l=d5 x l^^^d5 y l:=by unfold d5;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma kS:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 x l=d5 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[p9] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[p8] using c (l+1) (BA h))
  omega
lemma mK {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma mV {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma W5 (a b:ℕ):a<=a|||b:=by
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
lemma I3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact W5 (a&&&b) a
lemma Cl (a b:ℕ):a&&&b<=b:=by rw[bj];exact I3 b a
lemma Dj {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact W5 a b
end BitPacked
section MaskOps
def f6 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g6 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j4 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma nP (M a b:ℕ):f6 M a b=f6 M b a:=by simp[f6,bj,bh,Finset.pair_comm]
lemma D2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma F9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma O4 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma O3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ld {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j4 c o (a&&&c)) (p:j4 c o (b&&&c)) (q:z ∈ f6 M a b):j4 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f6 c t s):=by
 simp only[f6,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D2] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,D2];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[F9] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,O3 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,O3 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Le {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j4 c h (a&&&c)) (i:z ∈ g6 M a):j4 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g6 c o):=by
 simp only[g6,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[O4 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def h5 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma B3 (c w:ℕ):h5 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h5;simp
lemma Dd {d x y:ℕ} {c:ac ℕ} (h:j4 d c y):j4 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma V2 {c a b z:ℕ} {h:ac ℕ} (d:h5 c a=AC) (e:j4 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j4 c h (z&&&c):=by
 rcases (B3 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D2,g];exact inl (by simp)
 . rw[F9,g,Nat.zero_or];exact e
 . rw[D2,f,bj,bi,cg];exact e
 . rw[F9,f,bh,O3 (by rw[bi,cg])];exact inr (inl rfl)
lemma Kl {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),j1 (f6 M) (g6 M) f nu zs s->(∀ w ∈ s,j4 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h5 d w=AC)).card<=zs.length/\l6 (f6 d) (g6 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h5 d f=AB:=by cases h:h5 d f;rfl;exact ((B3 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>h5 d w=AC)=∅:=by ext x;simp only[be,bf,BR,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j4 d t (w&&&d))->∀ w ∈ insert z c,j4 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Dd (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)) (c.filter (fun w=>h5 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)).card <= (if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f6] using (be.mp hz).1
    have v:h5 d a=AC->h5 d b=AC->h5 d z=AC:=fun j l=>by
     rw[B3] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D2];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[F9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h5 d a=AC\/h5 d b=AC\/h5 d z=AC
    . have i:j4 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact V2 j a1 d3
       . exact V2 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((B3 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:h5 d a<;>cases l:h5 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ld t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:h5 d z=h5 d a:=by
     rw[e3,Bool.eq_iff_iff,B3,B3,O4 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if h5 d a=AC then {a} else ∅) (c.filter (fun w=>h5 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:h5 d a=AC
    . have i:j4 d t (z&&&d):=((B3 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,F3 r (by omega)⟩
    . rcases Le c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,F3 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y8:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y8 l
lemma Dh (l:W aa) (i:ℕ):(y8 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y8]
 | cons b l c =>
  cases i with
  | zero=>simp only[y8,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y8];cases b
   . simp
   . simp;omega
lemma Y7 (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma wY (c:W (ℕ×ℕ)) (w:ℕ):t8 c w=y8 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t8 e w))) (CC 2 (t8 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[Y7,f,bu,y8];cases w.testBit d.1<;>simp
lemma wX (c:W (ℕ×ℕ)) (w:ℕ):t7 c w=y8 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t7 e w))) (CC 2 (t7 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[Y7,f,bu,y8];cases w.testBit d.2<;>simp
lemma Lv {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BZ];by_cases h:r < l.length<;>simp[h]
lemma v4 (c:W (ℕ×ℕ)) (w r:ℕ):(t8 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[wY,Dh,Lv]
lemma v3 (c:W (ℕ×ℕ)) (w r:ℕ):(t7 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[wX,Dh,Lv]
lemma oG (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a&&&b)=t8 c a&&&t8 c b:=by apply au;intro r;rw[aq,v4,v4,v4];split_ifs<;>simp
lemma oT (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a|||b)=t8 c a|||t8 c b:=by apply au;intro r;rw[ar,v4,v4,v4];split_ifs<;>simp
lemma oE (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a&&&b)=t7 c a&&&t7 c b:=by apply au;intro r;rw[aq,v3,v3,v3];split_ifs<;>simp
lemma oM (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a|||b)=t7 c a|||t7 c b:=by apply au;intro r;rw[ar,v3,v3,v3];split_ifs<;>simp
lemma oH {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):t8 c (M^^^a)=(2^c.length - 1)^^^t8 c a:=by
 apply au;intro r;rw[ax,aw,v4,v4];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma oF {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):t7 c (M^^^a)=(2^c.length - 1)^^^t7 c a:=by
 apply au;intro r;rw[ax,aw,v3,v3];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def P0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dk (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dk (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dk (p,q)).map fun q=>(p,q))
lemma Cq (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v6 M c d<->g ∈ P0 M c d:=by
 simp only[v6,P0,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Dk (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Da (M c:ℕ) (e:W ℕ):∀ f ∈ v6 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Cq] at d;simp only[P0,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j9 where
 | nil:j9
 | cons:J->ℕ->ℕ->j9->j9
inductive g2 where
 | nil:g2
 | cons:J->ℕ->ℕ->ℕ->g2->g2
inductive e9 where
 | nil:e9
 | cons:J->aa->ℕ->ℕ->e9->e9
section FastEval
def z3 (n:ℕ) (f:ℕ->aa):aa:=f n
def U0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j5 (n:ℕ) (f:ℕ->aa):z3 n f=f n:=rfl
lemma Ee {α:Type} (n:ℕ) (f:ℕ->α):U0 n f=f n:=rfl
lemma g0 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma P6 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g3 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j3 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def G6 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma oI (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j3 c a b s=AC:=by
 unfold j3;simp only[i9];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma nT (c a s:ℕ) (h:c=0\/c=a\/c < s):G6 c a s=AC:=by
 unfold G6;simp only[i9];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma D6 (c a b s:ℕ):j3 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold j3;simp only[i9];by_cases i:beq c 0=AC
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
def e6 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def b9 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma y5 (d:aa):b9 d []=0:=rfl
lemma o6 (d:aa) (w:J) (c:W J):b9 d (w::c)=(e6 d w)|||b9 d c:=rfl
lemma B4 (d:aa) (c e:W J):b9 d (c++e)=b9 d c|||b9 d e:=by
 induction c with
 | nil=>simp[y5]
 | cons x xs f=>simp[o6,f,bg]
lemma z5 (d:aa) (l:W J):b9 d l.reverse=b9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,B4,c,o6,o6,y5,co,bh]
lemma m9 (d:aa) (c:W J) (r:ℕ):(b9 d c).testBit r=c.any (fun w=>(e6 d w).testBit r):=by
 induction c with
 | nil=>simp[y5]
 | cons w c e=>simp[o6,e]
def c7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def K2 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=K2 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g9::_=>lor (e6 d w2) g9::e
  | _,[]=>[0]
lemma mZ (d:aa):∀ c:W J,K2 d c=match c with | []=>[] | _::e=>b9 d e::K2 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold K2
   simp only[f];rfl
lemma g8 (c:W J):c7 c=b9 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c7 c)=lor w.s0 (b9 AB c);rw[d]
lemma k5 (c:W J):e7 c=b9 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e7 c)=lor w.s1 (b9 AC c);rw[d]
def j0:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (j0 tl)
lemma U6 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(j0 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[j0,i1,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Lp {w:J} {ws:W J} (d:w ∈ ws):w.tt<=j0 ws :=
 Dj (fun _ c=>U6 d c)
lemma lH {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (j0 ws) :=
 Dj fun r h=>by
  simp only[i1,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (U6 e d)
lemma lI {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=j0 ws :=
 Dj fun r h=>by
  simp only[i1,ar,ae] at h
  rcases h with f | e
  . exact U6 d f
  . exact U6 c e
def f2:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma J1 (c:W J):AV (f2 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma mC (d:aa) (c:W J):b9 d (f2 c)=b9 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,o6,z5]
lemma F4 (c:W J):c7 (f2 c)=c7 c:=by rw[g8,g8,mC]
def j7:W J->j9
 | []=>.nil
 | w::tl=>.cons w (c7 tl) (lor w.tt (j0 tl)) (j7 tl)
def e5:W J->g2
 | []=>.nil
 | w::tl=>.cons w (e7 tl) (c7 tl) (lor w.tt (j0 tl)) (e5 tl)
def f3 (ck:J->aa):W J->e9
 | []=>.nil
 | w::tl=>.cons w (ck w) (e7 tl) (lor w.tt (j0 tl)) (f3 ck tl)
def P4 (l:j9):W J:=j9.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m7 (l:g2):W J:=g2.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m5 (l:e9):W J:=e9.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma lG (c:W J):P4 (j7 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::P4 (j7 d)=w::d;rw[e]
lemma k4 (c:W J):m7 (e5 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m7 (e5 d)=w::d;rw[e]
lemma o4 (e:J->aa) (c:W J):m5 (f3 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m5 (f3 e d)=w::d;rw[f]
def X4 (ws:W J) (s0 tt:ℕ) (sl:j9) (k:ℕ->ℕ->j9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j9->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def X5 (ws:W J) (s0 s1 tt:ℕ) (sl:g2) (k:ℕ->ℕ->ℕ->g2->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g2->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def W6 (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def V4 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def O7 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Q2 (ws:W J) (k:ℕ->g2->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>X5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Eb (pz d:ℕ) (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>O7 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Ml (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>W6 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Lx (ws:W J) (k:ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>V4 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Ed (ws:W J) (k:ℕ->j9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>X4 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma mD (d:W J):∀ c k,X4 d (c7 c) (j0 c) (j7 c) k=k (c7 (d.reverse++c)) (j0 (d.reverse++c)) (j7 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change X4 e (c7 (w::c)) (j0 (w::c)) (j7 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma mE (d:W J):∀ c k,X5 d (c7 c) (e7 c) (j0 c) (e5 c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (j0 (d.reverse++c)) (e5 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change X5 e (c7 (w::c)) (e7 (w::c)) (j0 (w::c)) (e5 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma kO (d:W J):∀ c k,W6 d (c7 c) (e7 c) (j0 c) (f3 (fun _=>AB) c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (j0 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change W6 e (c7 (w::c)) (e7 (w::c)) (j0 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma lV (e c:ℕ) (f:W J):∀ d k,O7 e c f (c7 d) (e7 d) (j0 d) (f3 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c7 (f.reverse++d)) (e7 (f.reverse++d)) (j0 (f.reverse++d)) (f3 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f3 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f3,j]
  change AA (motive:=fun _=>aa)
   (O7 e c g (c7 (w::d)) (e7 (w::d)) (j0 (w::d)) (.cons w AB (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (O7 e c g (c7 (w::d)) (e7 (w::d)) (j0 (w::d)) (.cons w AC (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma X9 (c:W J) (k:ℕ->j9->aa):Ed c k=k (c7 c) (j7 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change X4 d (c7 []) (j0 []) (j7 []) _=_;rw[mD];simp only[AK,f2,j7];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
lemma G3 (c:W J) (k:ℕ->g2->aa):Q2 c k=k (c7 c) (e5 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change X5 d (c7 []) (e7 []) (j0 []) (e5 []) _=_;rw[mE];simp only[AK,f2,e5];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
lemma X3 (e c:ℕ) (d:W J) (k:ℕ->e9->aa):Eb e c d k=k (c7 d) (f3 (fun w=>beq (land (sub e w.c) c) c) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change O7 e c f (c7 []) (e7 []) (j0 []) (f3 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[lV];simp only[AK,f2,f3];congr 1;change lor a.s0 (c7 f.reverse)=lor a.s0 (c7 f);rw[g8,g8,z5]
lemma Ly (c:W J) (k:ℕ->e9->aa):Ml c k=k (c7 c) (f3 (fun _=>AB) (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change W6 d (c7 []) (e7 []) (j0 []) (f3 (fun _=>AB) []) _=_;rw[kO];simp only[AK,f2,f3];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
def f1:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def e0:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||e0 tl
lemma O6 (c d:W J):f1 (c++d)=f1 c|||f1 d:=by
 induction c with
 | nil=>simp[f1]
 | cons w tl e=>simp[f1,e,bg]
lemma X0 (d c:W J):e0 (d++c)=(f1 d&&&f1 c)|||e0 d|||e0 c:=by
 induction d with
 | nil=>simp[f1,e0]
 | cons w e f=>simp only[cd,e0,f1,O6,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f1 e).testBit r<;>cases (f1 c).testBit r<;>cases (e0 e).testBit r<;>cases (e0 c).testBit r<;>rfl
lemma J0 (l:W J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,O6,c];simp[f1,bh]
lemma Ln (c:W J):f1 c=e7 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f1 d=lor w.s1 (e7 d);rw[e];rfl
lemma O1 (l:W J):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,X0,J0,c];simp only[f1,e0,co,Nat.and_zero];rw[bj,bh]
lemma Dc (c:W J):e0 (f2 c)=e0 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,e0,J0,O1]
lemma jP (d:W J):∀ c k,V4 d (c7 c) (e7 c) (e0 c) (j0 c) (f3 (fun _=>AB) c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (e0 (d.reverse++c)) (j0 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (e0 c) (land w.s1 (e7 c))=e0 (w::c):=by
   rw[<- Ln];change e0 c|||(w.s1&&&f1 c)=(w.s1&&&f1 c)|||e0 c;exact bh _ _
  change V4 e (c7 (w::c)) (e7 (w::c)) (lor (e0 c) (land w.s1 (e7 c))) (j0 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Lg (d:W J) (k:ℕ->ℕ->e9->aa):Lx d k=k (c7 d) (e0 d) (f3 (fun _=>AB) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change V4 c (c7 []) (e7 []) (e0 []) (j0 []) (f3 (fun _=>AB) []) _=_;rw[jP];simp only[AK,f2,f3]
  have e:lor a.s0 (c7 c.reverse)=c7 (a::c):=by
   change lor a.s0 (c7 c.reverse)=lor a.s0 (c7 c);rw[g8,g8,z5]
  have f:lor (e0 c.reverse) (land a.s1 (e7 c.reverse))=e0 (a::c):=by
   rw[<- Ln,J0,O1];change e0 c|||(a.s1&&&f1 c)=(a.s1&&&f1 c)|||e0 c;exact bh _ _
  rw[e,f]
lemma De (c:W J) (r:ℕ):(f1 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f1]
 | cons w tl d=>simp[f1,d]
lemma I1 (i:W J) (r:ℕ):(e0 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[e0,ar,aq,BO,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[De,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[De,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w4 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z6 (c:W J):∀ s d k,w4 c s d k=k (s|||f1 c) (d|||(s&&&f1 c)|||e0 c):=by
 induction c with
 | nil=>intro s d k;simp[w4,f1,e0]
 | cons w e f =>
  intro s d k;change w4 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f1,i1,bg]
  . simp only[f1,e0,i1,i4];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 e).testBit r<;>cases (e0 e).testBit r<;>rfl
def Mn (ws:g2) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma mN (c:g2):∀ s d k,Mn c s d k=w4 (m7 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def l7 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def A0 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m8 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>A0 d w|||m8 d tl
lemma W3 (c:ℕ) (d e:W J):m8 c (d++e)=m8 c d|||m8 c e:=by
 induction d with
 | nil=>simp[m8]
 | cons w tl f=>simp[m8,f,bg]
lemma Cp (c:ℕ) (l:W J):m8 c l.reverse=m8 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,W3,d];simp[m8,bh]
lemma lM (c:ℕ) (d:W J) (r:ℕ):(m8 c d).testBit r=d.any (fun w=>(A0 c w).testBit r):=by
 induction d with
 | nil=>simp[m8]
 | cons w tl e=>simp[m8,e]
def o7 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma W9 (c:ℕ) (e:W J):∀ d k,o7 c e d k=(e.all (l7 c)&&k (d|||m8 c e)):=by
 induction e with
 | nil=>intro d k;simp[o7,m8]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (o7 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (o7 c f (lor d w.a0) k) (o7 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i9,g,all_cons,l7,A0,m8,i1,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def P3 (d:ℕ) (ws:g2) (e:ℕ) (k:ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma mM (c:ℕ) (e:g2):∀ d k,P3 c e d k=o7 c (m7 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (P3 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (P3 c f (lor d w.a0) k) (P3 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def l4 (f:ℕ) (ws:W J):aa:=w4 ws 0 0 fun _ d=>let e:=xor f d;o7 e ws 0 fun g=>beq g f
lemma F8 (c:ℕ) (d:W J):l4 c d=(d.all (l7 (c^^^e0 d))&&beq (m8 (c^^^e0 d) d) c):=by unfold l4;rw[z6,W9];simp
def Ct (k h g f:ℕ) (i j:W J) (e:g2):aa :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun g9 d2 =>
 Mn e g9 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    o7 d i l fun c1 =>
    o7 d j c1 fun c2 =>
    P3 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A6 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma V1 (g:ℕ) (f:J) (d e:W J) (c:g2):Ct g f.s0 f.s1 f.a0 d e c=l4 g (f::f4 d e (m7 c)):=by
 unfold Ct;rw[z6,z6,mN,z6,F8]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m7 c))|||e0 (m7 c))) =
   e0 (f::f4 d e (m7 c)):=by
  simp only[f4,e0,X0,O6,O1,J0];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m7 c)).testBit r<;>cases (e0 (m7 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m7 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m7 c))
 simp only[i9,mM,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Di (ws:e9) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Lt (c:e9):∀ s d k,Di c s d k=w4 (m5 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def D4 (d:ℕ) (ws:e9) (e:ℕ) (k:ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ls (c:ℕ) (e:e9):∀ d k,D4 c e d k=o7 c (m5 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (D4 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (D4 c f (lor d w.a0) k) (D4 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def I0 (j m k l:ℕ) (e:J) (h i:W J) (f:e9):aa :=
 w4 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w4 i s1 d1 fun g9 d2 =>
 Di f g9 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (o7 d h (lor g e.s0) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o7 d h (lor g e.a0) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (o7 d h (lor g e.s1) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Kn (i:ℕ) (h c:J) (e f:W J) (d:e9):I0 i h.s0 h.s1 h.a0 c e f d=l4 i (h::c::f4 e f (m5 d)):=by
 unfold I0;rw[z6,z6,Lt,z6,F8]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f1 e)|||e0 e) |||
    ((lor h.s1 c.s1|||f1 e)&&&f1 f)|||e0 f) |||
    (((lor h.s1 c.s1|||f1 e)|||f1 f)&&&f1 (m5 d))|||e0 (m5 d))) =
   e0 (h::c::f4 e f (m5 d)):=by
  simp only[f4,e0,f1,X0,O6,O1,J0,i4,i1];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f1 e).testBit r <;>
  cases (e0 e).testBit r<;>cases (f1 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f1 (m5 d)).testBit r<;>cases (e0 (m5 d)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (h::c::f4 e f (m5 d)) from congrArg (i^^^·) j];set g:=i^^^e0 (h::c::f4 e f (m5 d))
 simp only[i9,Ls,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,i1,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def U7 (k h g f:ℕ) (i j:W J) (e:e9):aa :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun g9 d2 =>
 Di e g9 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   o7 d i l fun c1 =>
   o7 d j c1 fun c2 =>
   D4 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma U3 (g:ℕ) (f:J) (d e:W J) (c:e9):U7 g f.s0 f.s1 f.a0 d e c=l4 g (f::f4 d e (m5 c)):=by
 unfold U7;rw[z6,z6,Lt,z6,F8]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m5 c))|||e0 (m5 c))) =
   e0 (f::f4 d e (m5 c)):=by
  simp only[f4,e0,X0,O6,O1,J0];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m5 c)).testBit r<;>cases (e0 (m5 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m5 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m5 c))
 simp only[i9,Ls,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Dv (d:ℕ) (ws:W J)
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
lemma Lz (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Dv c s r q p o=match s.filter (fun w=>!l7 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
 have t:∀ (l:W J) (g:W J) (e h:ℕ),
   (g=[]/\e=0/\h=0 \/
    (∃ d,g=[d]/\e=succ d.tt/\h=0) \/
    (∃ d j,g=[d,j]/\e=succ d.tt/\h=succ j.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun e h=>AA (AA (p (AN e) (AN h)) (q (AN e)) (beq h 0)) r (beq e 0))
    (fun w _ i e h=>AA (AA (AA (AA o (i e (succ w.tt)) (beq h 0)) (i (succ w.tt) 0) (beq e 0)) (i e h) (beq (land c w.a0) 0)) (i e h) (beq (land c w.s0) 0))
    l e h =
   match g++l.filter (fun w=>!l7 c w) with
   | []=>r
   | [d]=>q d.tt
   | [d,j]=>p d.tt j.tt
   | _::_::_::_=>o:=by
  intro l;induction l with
  | nil=>intro g e h f;rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩<;>rfl
  | cons w tl i =>
   intro g e h f;dsimp only;rw[BL];have m:(!l7 c w)=!((beq (land c w.s0) 0)||(beq (land c w.a0) 0)):=rfl;rw[m];cases hs:beq (land c w.s0) 0
   . cases ha:beq (land c w.a0) 0
     . simp only[an,ai,↓reduceIte];rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩
       . exact i [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i9,↓reduceIte] using this
       . simp only[cd,Nat.beq,i9];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Dv;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Mi (d:ℕ) (ws:e9)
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
lemma Lr (d:ℕ) (m:e9) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Mi d m j i h g=Dv d (m5 m) j i h g:=by
 have o:∀ (l:e9) (c e:ℕ),
   e9.rec (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ _ _ _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    l c e =
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    (m5 l) c e:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl f=>intro c e;dsimp only[m5];rw[f c (succ w.tt),f (succ w.tt) 0,f c e];rfl
 exact o m 0 0
def H0 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma oU (z:ℕ) (c:W J):H0 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (H0 z d) AC (beq z x.tt)=_;rw[i9,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w5 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (H0 z ws)) AB (beq z d)) AB (beq z 0)
def n8 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (H0 z ws)) AB (beq z 0)
def n9 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (H0 z ws)) AB (beq z d)
lemma Lw {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w5 c z d=AC:=by
 unfold w5;simp only[i9,oU]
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
lemma jS {c z:ℕ} {d:W J} (h:w5 c z d=AC):n8 z d=AC:=by unfold w5 at h;unfold n8;simp only[i9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
lemma kB {c z:ℕ} {d:W J} (h:w5 c z d=AC):n9 c z d=AC:=by unfold w5 at h;unfold n9;simp only[i9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
def Fb (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Mv (d:W J):∀ c k,Fb d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Fb d (x::c) k=_;rw[e];simp
def Ef (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Mr (d c:W J):∀ k,Ef d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Ef e c (fun r=>k (x::r))=_;rw[f];rfl
def Dq (l:j9) (d:W J) (k:W J->aa):aa :=
 j9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Dr (l:g2) (d:W J) (k:W J->aa):aa :=
 g2.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Dl (l:e9) (d:W J) (k:W J->aa):aa :=
 e9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Me (l:j9):∀ c k,Dq l c k=k ((P4 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Dq d (w::c) k=_;rw[e];simp[P4]
lemma Mf (l:g2):∀ c k,Dr l c k=k ((m7 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Dr d (w::c) k=_;rw[e];simp[m7]
lemma Md (l:e9):∀ c k,Dl l c k=k ((m5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Dl d (w::c) k=_;rw[e];simp[m5]
def t1:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t1 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Cr (c:W J) (h:J):t1 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t1 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def m3 (f e d:W J):W J :=
 match t1 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma mT (c:W J) (h:J) (e d:W J):m3 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[m3,Cr]
lemma B5 (f e c:W J):AV (m3 f e c) (f4 f e c):=by
 unfold m3 f4;cases f with
 | nil=>simp only[t1,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Cr,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def O0 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Ef e initP fun m=>k hasH h m)
lemma Co (f g:W J) (k:aa->J->W J->aa):O0 f g k=match t1 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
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
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t1 i).trans (Cr _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t1,r])
 unfold O0;rw[v];cases t1 f with
 | none=>simp[Mr]
 | some p=>simp[Mr]
def Y3 (e f:W J) (d:j9) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dq d m fun r0=>AA (k r0) (k (h::r0)) hasH
def A3 (e f:W J) (d:g2) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dr d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z9 (e f:W J) (d:e9) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dl d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma nH (d e:W J) (c:j9) (k:W J->aa):Y3 d e c k=k (m3 d e (P4 c)):=by
 unfold Y3 m3;rw[Co];cases t1 d with
 | none=>simp[Me]
 | some p=>simp[Me]
lemma t0 (d e:W J) (c:g2) (k:W J->aa):A3 d e c k=k (m3 d e (m7 c)):=by
 unfold A3 m3;rw[Co];cases t1 d with
 | none=>simp[Mf]
 | some p=>simp[Mf]
lemma z7 (d e:W J) (c:e9) (k:W J->aa):z9 d e c k=k (m3 d e (m5 c)):=by
 unfold z9 m3;rw[Co];cases t1 d with
 | none=>simp[Md]
 | some p=>simp[Md]
lemma nR {f e:W J} (h:AV f e):f1 f=f1 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f1,g]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma nQ {f e:W J} (h:AV f e):e0 f=e0 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=nR ‹_›;simp[e0,i,g]
 | swap x y l=>simp only[e0,f1];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (e0 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma mL (c:ℕ) {g f:W J} (h:AV g f):m8 c g=m8 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[m8,i]
 | swap x y l=>simp[m8,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Lu (c:ℕ) {e d:W J} (h:AV e d):l4 c e=l4 c d:=by
 rw[F8,F8,nQ h,mL _ h]
 have f:e.all (l7 (c^^^e0 d))=d.all (l7 (c^^^e0 d)):=by
  cases i:e.all (l7 (c^^^e0 d))<;>cases g:d.all (l7 (c^^^e0 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma D0 (f:ℕ) (g:J) (d e c:W J):l4 f (g::m3 d e c)=l4 f (g::f4 d e c) :=
 Lu f (List.Perm.cons g (B5 d e c))
lemma U4 (g:ℕ) (h c:J) (e f d:W J):l4 g (h::c::m3 e f d)=l4 g (h::c::f4 e f d) :=
 Lu g (List.Perm.cons h (List.Perm.cons c (B5 e f d)))
lemma J4 (d:aa) {g f:W J} (h:AV g f):b9 d g=b9 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[o6,i]
 | swap x y l=>simp[o6,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w6 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Mj (c:ℕ) (d:W J):w6 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w6];rfl
  | cons _ _=>simp[w6]
def w7 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def C2 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y7 (c:W J):h8 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h8 _+1=_+1;rw[d]
def j6 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j8 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Dw (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c7 l) (c7 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Fb l j fun r =>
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
     (w5 k tt ws))
    (beq (land f d) d))
  (G6 ls a.tt tt)
def u0 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Dw k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev r9:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g2->ℕ->aa
abbrev u8:=J->aa->J->aa->ℕ->ℕ->W J->W J->e9->ℕ->aa
abbrev M4:=J->J->W J->W J->j9->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def B0 (j m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def M8 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def M7 (ls:ℕ) (g m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def E0 (ls:ℕ) (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D8 (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def D9 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D8 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def E1 (f i:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (B0 f i a h g [] e d))
  l2 d p1 p0
def K6 (ls:ℕ) (e h:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (M7 ls e h a i g [] f d) (M8 ls e h a i g [] f d) (ble a.tt ls))
     (B0 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def E2 (ls:ℕ) (i g:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (D9 ls i g a2 h e [] f d) (E0 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def p3 (ls:ℕ) (d e:r9) (l2:g2):aa :=
 AA
  (g2.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (K6 ls d e l2 [] 0 0)
     (AA (E2 ls d e f [a] a.s1 a.s0) AC (B0 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (E1 d e l2 [] 0 0)
  (beq ls 0)
def V5 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j9) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j6 d tt k l h g m a b fun nw =>
     Y3 n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n8 tt ws))
  (beq (land f e) e)
def W1 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j9) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j8 d tt l m h g n a b fun nw =>
     Y3 o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n9 k tt ws))
  (beq (land f e) e)
def F6 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j9) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (V5 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def B6 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j9) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (W1 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Bj (m:ℕ) (dA dO:M4) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Em (n ls:ℕ) (dO:M4) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
def Dy (n:ℕ) (dO:M4) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def El (m ls:ℕ) (dA dO:M4) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
    (AA (Dy m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Eo (g ls:ℕ) (dA dO:M4) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (El g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Em g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def En (g:ℕ) (dA dO:M4) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Bj g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F7 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j9):aa :=
 let dA:=V5 e d pz f ws
 let dO:=W1 k e d pz f ws
 AA
  (j9.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (Q2 ws fun _ l2 =>
      p3 ls
       (fun a b _ _ m g l n h tt=>F6 i e d pz f ws a b m g l n (j7 (m7 h)) tt)
       (fun a b _ _ m g l n h tt=>B6 k i e d pz f ws a b m g l n (j7 (m7 h)) tt)
       l2)
     (AA (Eo i ls dA dO j [a] a.s0) AC (Bj i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (En i dA dO o [] 0)
  (beq ls 0)
def Y1 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g2) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j6 e tt n u m l x a b fun nw=>A3 v z s fun r=>k nw r)
     (j8 e tt n u m l x a b fun nw=>A3 v z s fun r=>k nw r)
     t)
   (AA (n8 tt ws) (n9 z0 tt ws) t)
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
def O8 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 p3 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (Y1 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (Y1 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def T3 (h j:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Jg (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Jf (ls:ℕ) (f j:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Es (ls:ℕ) (h:u8) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Ea (h:u8) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Er (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Ea h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Et (e i:u8) (l1:e9) (g:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (T3 e i a ka h f [] d))
  l1 g p1
def Eu (ls:ℕ) (d g:u8) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Jf ls d g a ka h f [] e) (Jg ls d g a ka h f [] e) (ble a.tt ls))
     (T3 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Ev (ls:ℕ) (h f:u8) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Er ls h f a2 ka2 g d [] e) (Es ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def y4 (ls:ℕ) (d e:u8) (l1:e9):aa :=
 AA
  (e9.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (Eu ls d e l1 [] 0)
     (AA (Ev ls d e f [a] a.s1) AC (T3 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Et d e l1 [] 0)
  (beq ls 0)
def O9 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j6 d tt f i h e l a b fun nw=>z9 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 tt ws)
def P2 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j8 d tt f i h e m a b fun nw=>z9 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n9 l tt ws)
def G0 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j6 e tt m s h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n8 tt ws)) (I0 q h g l d n p k)) (A6 q j h l d.s0 d.a0)) (beq (land i f) f)
def G2 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j8 e tt m t h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n9 s tt ws)) (I0 q h g l d n p k)) (A6 q j h l d.s0 d.a0)) (beq (land i f) f)
def Db (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:e9) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j6 e tt i n h g o a b fun nw=>z9 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n8 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Df (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:e9) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j8 e tt i o h g p a b fun nw=>z9 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n9 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def I5 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (O9 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def I8 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (P2 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def V9 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e9) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (G0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (O9 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def W2 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (G2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (P2 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Db j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (G0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (G0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (O9 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p7 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:e9) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Df j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (G2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (G2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (P2 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def P7 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (I5 l e d pz h ws a b j f i k g tt)
       (V9 l e d pz h ws a b b j f i k g tt) kb)
  (AA (V9 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def Q1 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (I8 i m e d pz h ws a b k f j l g tt)
       (W2 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (W2 i m e d pz h ws a b a k f j l g tt)
       (p7 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Cv (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:e9):aa :=
 y4 ls (fun a _ b _=>I5 g e d pz f ws a b)
        (fun a _ b _=>I8 h g e d pz f ws a b) l1
def Ds (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Eb pz e ws fun _ i =>
  y4 ls (P7 g e d pz f ws) (Q1 h g e d pz f ws) i
def Dt (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I5 l e d pz k ws
 let drO:=I8 m l e d pz k ws
 let doA:=P7 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y4 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Du (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I5 l e d pz k ws
 let drO:=I8 m l e d pz k ws
 let doA:=P7 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y4 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def K4 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9):aa :=
 AA
  (Mi (xor i dup) l1d
   (AA (u0 g i e h ls pz AC j ws ws []) AC (Ds g i e d ls pz f ws))
   (fun v1=>AA (u0 g i e h ls pz AC j ws ws []) AC (Dt g i e d ls pz f ws l1d v1))
   (Du g i e d ls pz f ws l1d)
   (Cv g i e d ls pz f ws l1d))
  (AA (u0 g i e h ls pz AC j ws ws []) AC
   (Eb pz e ws fun _ k =>
    y4 ls (p5 i e d pz AC f ws) (p7 g i e d pz AC f ws) k))
  (beq h i)
def Cs (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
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
       (j6 e tt l n h f m a b fun nw =>
        z9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n8 tt ws))
      (U7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Cw (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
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
       (j8 e tt l n h f m a b fun nw =>
        z9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n9 t tt ws))
      (U7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Do (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j6 g tt w z0 j i p a b fun nw=>A3 n o f fun r=>k nw r)
     (j8 g tt w z0 j i p a b fun nw=>A3 n o f fun r=>k nw r)
     z)
    (AA (n8 tt ws) (n9 zb tt ws) z)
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
       (Ct q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p3 ls z2 za l2
def Q5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:e9):aa :=
 AA
  (y4 ls (fun a _ b _=>Cs h e d pz f ws a b)
          (fun a _ b _=>Cw i h e d pz f ws a b) j)
  (Q2 ws fun _ l2=>Do i h e d ls pz f ws l2)
  (beq g h)
def Q6 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g2) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j6 g tt h l w p z a b fun nw=>A3 m o f fun r=>k nw r)
      (j8 g tt h l w p z a b fun nw=>A3 m o f fun r=>k nw r)
      v)
    (AA (n8 tt ws) (n9 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (l4 u c)) y)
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
 p3 ls x z2 l2
def X6 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let d:=succ nk
 AA (AA AB
  (AA
   (Q2 ws fun f l2=>AA AB (O8 k j h e d sz ls pz g ws l2) (beq f j))
   (Ed ws fun f l0=>AA AB (F7 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (w6 i ws)
def Y0 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (Q2 ws fun d l2=>AA (u0 h k g d ls pz AC i ws ws []) AC (Q6 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Lx ws fun d dup l1d=>K4 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Ml ws fun d m=>AA (u0 h k g d ls pz AB i ws ws []) AC (Q5 h k g f d ls pz j ws m)) (beq sz e))
  (Ed ws fun d l0=>AA AB (F7 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (w6 l ws)
def y3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w6 d ws,fun _ _ ws=>w6 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w7 AB d f ws,fun _ _ ws=>w7 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>C2 AB h d f ws,fun _ _ ws=>C2 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(X6 h d i g e (succ (succ k2)) ih0,Y0 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l8 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (y3 g d e h f k).2 ls pz ws else (y3 g d e h f k).1 ls pz ws
lemma V7 (e d f g c k:ℕ):y3 e d f g c (k+3)=(X6 e d g c (shiftRight c 5) (k+2) (y3 e d f g c (k+2)).1,Y0 e d g c (shiftRight c 5) (k+2) (y3 e d f g c (k+2)).1 (y3 e d f g c (k+2)).2):=by rfl
def v5 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (b9 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def t5 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n9 v tt ws else n8 tt ws) then [] else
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
 let other:=lor pmCut (b9 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n a.s0 a.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n b.s0 b.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def D5 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=f4 j k g
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  D5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k9 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  D5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7 :=
 let tt:=xor h a.tt
 if !G6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (b9 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  J6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t6 (f g e nk:ℕ) (p:aa×g7):W (aa×g7) :=
 let sz:=h8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (b9 AB p.2.ws) g then
   (k9 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k9 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma n6 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma n7 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g7->aa):(v5 d e g i h c).any f=if e then (beq (b9 AB c) d&&f ⟨i,h,c⟩) else if g then (l4 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold v5;cases e<;>cases g<;>cases beq (b9 AB c) d<;>cases l4 d c<;>simp
lemma kE (f a b:J) (d e c:W J):b9 AB (f::a::b::f4 d e c)=lor (c7 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f4,g8,o6,B4,z5,e6,i1];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b9 AB d).testBit r<;>cases (b9 AB e).testBit r<;>cases (b9 AB c).testBit r<;>rfl
lemma kK (f a:J) (d e c:W J):b9 AB (f::a::f4 d e c)=lor (lor (lor (lor (c7 d) (c7 e)) (c7 c)) f.s0) a.s0:=by
 simp only[f4,g8,o6,B4,z5,e6,i1];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b9 AB d).testBit r<;>cases (b9 AB e).testBit r<;>cases (b9 AB c).testBit r<;>rfl
def l9 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n9 w tt ws else n8 tt ws) then [] else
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
 let r:=m3 v z p
 let other:=lor pmCut (b9 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n a.s0 a.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n b.s0 b.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma jF (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g7->aa):(l9 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b9 d []) (b9 d e)) [] e c h).any P=(t5 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b9 d []) (b9 d c)) (f4 [] c e) e h).any P:=by
 have l:lor (lor (b9 d []) (b9 d e)) (b9 d c)=lor (lor (b9 d []) (b9 d c)) (b9 d e):=by
  simp only[y5,i1,Nat.zero_or];exact bh _ _
 have r:m3 [] e c=f4 [] c e:=by simp[m3,f4,t1]
 unfold l9 t5;simp only[l,r,List.isEmpty_nil]
lemma P8 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma jB (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g7->aa):(l9 l s i d j sz m p ws a b (e6 d a) (e6 d b) (lor (b9 d (e++[h])) (b9 d g)) (e++[h]) g f c).any P=(t5 l s i d j sz m p ws b a (e6 d b) (e6 d a) (lor (b9 d (f++[h])) (b9 d g.reverse)) (f4 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (b9 d (e++[h])) (b9 d g)) (b9 d f) =
   lor (lor (b9 d (f++[h])) (b9 d g.reverse)) (b9 d e):=by
  simp only[B4,o6,y5,z5,i1,co];apply au;intro r;simp only[ar];cases (b9 d e).testBit r<;>cases (e6 d h).testBit r<;>cases (b9 d g).testBit r<;>cases (b9 d f).testBit r<;>rfl
 have hr:m3 (e++[h]) g f=f4 (f++[h]) g.reverse e:=by simp[mT,f4]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j3 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[P8 c a.tt b.tt];cases h1:j3 m a.tt b.tt _<;>cases h2:j3 m b.tt a.tt _
  . rfl
  . exfalso;rw[D6] at h2;rw[(D6 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[D6] at h1;rw[(D6 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l9 t5;dsimp only;rw[v]
 simp only[y,hr,a1,P8 c a.tt b.tt,t,a0,P8 c a.b b.b,
  P8 c a.lo b.lo,P8 c a.hi b.hi,q]
 cases j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then n9 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else n8 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma F5 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BT d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BT d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma u9 {c a b z:ℕ} (h:j3 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (D6 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma J9 {c a b z:ℕ} (h:c < z):j3 c a b z=AC:=(D6 ..).mpr (inr (inr (inr h)))
lemma Mp {c a b z:ℕ} (h:b=c):j3 c a b z=AC:=(D6 ..).mpr (inr (inr (inl h)))
lemma jE (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g7->aa):∀ j g,(D5 q v i d e sz ls pz ws a (e6 d a) l j g (lor (b9 d l) (b9 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(t5 q v i d e sz ls pz ws a b (e6 d a) (e6 d b) (lor (b9 d l) (b9 d (o++g))) (f4 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (b9 d p) (b9 d m)) (e6 d b)=lor (b9 d p) (b9 d (b::m)):=fun p m b=>by
  change (b9 d p|||b9 d m)|||e6 d b=b9 d p|||(e6 d b|||b9 d m);rw[bg,bh (b9 d m) (e6 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[D5,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[D5,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases F5 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma jG (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g7->aa):∀ l f,(k9 p r j d i sz ls pz ws l f (b9 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(t5 p r j d i sz ls pz ws a b (e6 d a) (e6 d b) (lor (b9 d (m++f)) (b9 d g)) (f4 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (b9 d v) (e6 d x)=b9 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,b9 d f=lor (b9 d f) (b9 d []):=fun f=>by change b9 d f=b9 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k9,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[k9,ap,ae,q,ih (a::f)];rw[h0 f,jE];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases F5 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Kg (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g7->aa):(k9 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f2 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) g e c s).any P=AC:=by
 have o:=jG j m i d f y ls z p P p [];simp only[y5,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then t5 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) (f4 g e c) c s
   else l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases F5 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jF] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jB,AO] using r
 cases p with
 | nil=>simp only[f2];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f2];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma Y6 (x:J) (c:W J):lor (e7 c) x.s1=e7 (x::c):=bh _ _
lemma G9 (x:J) (c:W J):lor (c7 c) x.s0=c7 (x::c):=bh _ _
lemma A4 (p m:W J) (x:J):lor (lor (e7 p) (e7 m)) x.s1=lor (e7 p) (e7 (x::m)):=by change (e7 p|||e7 m)|||x.s1=e7 p|||(x.s1|||e7 m);rw[bg,bh (e7 m) x.s1]
lemma q0 (p m:W J) (x:J):lor (lor (c7 p) (c7 m)) x.s0=lor (c7 p) (c7 (x::m)):=by change (c7 p|||c7 m)|||x.s0=c7 p|||(x.s0|||c7 m);rw[bg,bh (c7 m) x.s0]
lemma Y5 (p:W J):e7 p=lor (e7 p) (e7 []):=by change e7 p=e7 p|||0;simp
lemma G8 (p:W J):c7 p=lor (c7 p) (c7 []):=by change c7 p=c7 p|||0;simp
lemma pU (a:J):a.s1=e7 [a]:=by change a.s1=a.s1|||0;simp
lemma Pu (a:J):a.s0=c7 [a]:=by change a.s0=a.s0|||0;simp
lemma G4 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma C0 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma z8 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma J7 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Kr (o:ℕ) (k2:W J) (y v:r9):let S1 p m:=lor (e7 p) (e7 m)
  let S0 p m:=lor (c7 p) (c7 m)
  let Hit a b e c d :=
   (j3 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e7 d) (S0 e c) (c7 d) e c (e5 d) (land a.tt b.tt)=AC) \/
   (j3 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e7 d) (S0 e c) (c7 d) e c (e5 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p3 o y v (e5 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p3 o y v (e5 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (B0 y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[B0,e5,d2]
  | cons b d ih =>
   intro c o0;unfold B0 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) o0];have hp:∀ t,j3 o a.tt b.tt t=AC:=fun t=>(D6 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (M8 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M8,e5,d2]
  | cons b d ih =>
   intro c g l e1;unfold M8 at ih ⊢;dsimp only[e5];rw[g0,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) g l e1];apply or_congr_left;simp only[i9,P6,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Mp (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,J9 (G4 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (M7 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M7,e5,d2]
  | cons b d ih =>
   intro c g l e3;unfold M7 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j3 o a.tt b.tt (lor a.tt b.tt)=AC:=J9 (lt_of_lt_of_le e3 (W5 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i9];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Mp (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,J9 (G4 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (Cl a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (E0 o v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->E0 o v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold E0;simp only[e5];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (j0 d))) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i9] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨J9 (G4 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[A4,q0] at h2;exact inr (ih1 h2)
     . simp only[c3,i9,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (I3 a.tt c2.tt) e1))
      . exact u9 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (j0 d))) o=AB:=C0 (lt_of_lt_of_le m0 (lH (ws:=b::d) b2));simp only[c3,g0,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i9];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (u9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . simp only[C0 (u9 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[A4,q0];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (D8 v a e (e5 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e7 d) (S0 e (m1++c)) (c7 d) e (m1++c) (e5 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[D8,e5,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold D8 at ih ⊢;dsimp only[e5];rw[g0,ae];dsimp only[S1,S0];rw[A4,q0,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (D9 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->D9 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j3 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>J9 (lt_of_lt_of_le e3 (W5 a.tt x.tt));unfold D9;simp only[e5];constructor
   . intro h;cases c3:ble (lor b.tt (j0 d)) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i9] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨J9 (G4 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[A4,q0] at h3;exact inr (ih1 h3)
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[A4,q0] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (j0 d)) o
     . simp only[g0,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i9];have s1:=u9 i g l (b1 b (by simp));simp only[C0 (lt_of_lt_of_le s1 (Cl a.tt b.tt)),C0 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[A4,q0];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Lp (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e7 j) (S0 e (m1++c)) (c7 j) e (m1++c) (e5 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cl a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g0,ae];rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[A4,q0];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(E1 y v (e5 f) r (e7 r) (c7 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[E1,e5,d1]
  | cons a a1 ih=>intro r o0;unfold E1 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,Y6,G9,ih (a::r) o0,Y5 r,G8 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(K6 o y v (e5 f) r (e7 r) (c7 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[K6,e5,d1]
  | cons a a1 ih =>
   intro r g;unfold K6 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,Y6,G9,ih (a::r) g,Y5 r,G8 r,i9];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (G4 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (E2 o y v (e5 f) r (e7 r) (c7 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->E2 o y v (e5 f) r (e7 r) (c7 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold E2;simp only[e5];constructor
   . intro h;cases c3:ble (lor a2.tt (j0 a0)) o
     . simp only[c3,g0,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Y5 r,G8 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (G4 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[Y6,G9] at h2;exact inr (ih1 h2)
     . simp only[c3,i9,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (j0 a0)) o=AB:=by
      apply C0;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (I3 r1.tt c2.tt) (Lp (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (lI (ws:=a2::a0) k0 k3)
     simp only[c3,g0,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g9 | s0
     . left;rw[Y5 r,G8 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (G4 q)).2 (fun z hz=>b1 z (by simp[hz])) g9
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g9
     . right;rw[Y6,G9];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p3;rw[i9];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e5];rw[i9];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[g0,ae,<- r0,b0,pU,Pu];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma lA (p:J->aa) (r:ℕ) (h j:u8) (l o:r9) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e7 g) c e (f3 p g) tt=l a b f (e7 g) (lor (c7 c) (c7 e)) (c7 g) c e (e5 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e7 g) c e (f3 p g) tt=o a b f (e7 g) (lor (c7 c) (c7 e)) (c7 g) c e (e5 g) tt) (ws:W J):y4 r h j (f3 p ws)=p3 r l o (e5 ws):=by
 have t:∀ a c d e f,T3 h j a (p a) c (f3 p d) e f=B0 l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[T3,B0,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Jg r h j a (p a) c (f3 p d) e f=M8 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Jg,M8,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Jf r h j a (p a) c (f3 p d) e f=M7 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Jf,M7,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Es r j a (p a) c (f3 p d) e f=E0 r o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Es,E0,f3,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Ea j a (p a) c (f3 p d) e f=D8 o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ea,D8,f3,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Er r h j a (p a) c (f3 p d) e f=D9 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Er,D9,f3,e5] at m ⊢;rw[hA,hO,q0,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Et h j (f3 p d) c i=E1 l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Et,E1,f3,e5] at m ⊢;rw[G9,m,G8 c,t]
 have y:∀ d c i,Eu r h j (f3 p d) c i=K6 r l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Eu,K6,f3,e5] at m ⊢;rw[G9,m,G8 c,b1,b0,t]
 have v:∀ d c i,Ev r h j (f3 p d) c i=E2 r l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Ev,E2,f3,e5] at m ⊢;rw[G9,m,G8 c,a1,a0]
 unfold y4 p3;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f3,e5] at hg ⊢;rw[Pu a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Kf (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):F7 r m i d t pz k s (j7 (f2 s))=p3 t (fun a b _ _ f o c g h tt=>F6 m i d pz k s a b f o c g (j7 (m7 h)) tt) (fun a b _ _ f o c g h tt=>B6 r m i d pz k s a b f o c g (j7 (m7 h)) tt) (e5 (f2 s)):=by
 let dA:=V5 i d pz k s;let z:=W1 r i d pz k s;let fA:r9:=fun a b _ _ f o c g h tt=>F6 m i d pz k s a b f o c g (j7 (m7 h)) tt;let v:r9:=fun a b _ _ f o c g h tt=>B6 r m i d pz k s a b f o c g (j7 (m7 h)) tt
 have hF:∀ a c e g j f,Bj m dA z a a.tt a.lo a.hi c (j7 e) g f=B0 fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Bj,B0,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,F6,B6];rw[k4]
 have c2:∀ a c e g j f,Em m t z a a.tt a.lo a.hi c (j7 e) g f=E0 t v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Em,E0,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B6];rw[k4]
 have a0:∀ a c e g j f,Dy m z a a.tt a.lo a.hi c (j7 e) g f=D8 v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Dy,D8,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B6];rw[k4]
 have c3:∀ a c e g j f,El m t dA z a a.tt a.lo a.hi c (j7 e) g f=D9 t fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[El,D9,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,F6,B6];rw[k4]
 have c1:∀ e c p l,En m dA z (j7 e) c l=E1 fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[En,E1,j7,e5] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Eo m t dA z (j7 e) c l=E2 t fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Eo,E2,j7,e5] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change F7 r m i d t pz k s (j7 (f2 s))=p3 t fA v (e5 (f2 s));unfold F7;cases h0:beq t 0
 . cases b1:f2 s with
   | nil=>unfold p3;simp only[h0,j7,e5]
   | cons a y =>
    dsimp only[j7];cases b2:beq a.tt t
    . rw[G3,b1]
    . unfold p3;simp only[h0,e5,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p3;simp only[h0];exact c1 (f2 s) [] 0 0
lemma I2 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:r9) (v:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (land a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (lor a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):p3 q j l (e5 (f2 o))=AC->(k9 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Kr q (f2 o) j l).1 h;rw[Kg];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma H9 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:r9) (v:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (lor a.tt b.tt)=AC):(k9 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->p3 r i m (e5 (f2 p))=AC:=by
 intro l;rw[Kg] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Kr r (f2 p) i m).2 (((J1 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma V8 (g:J->aa) (o:ℕ) (c f:u8) (l:W J):y4 o c f (f3 g l)=p3 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f3 g (m7 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f3 g (m7 e)) m) (e5 l) :=
 lA g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[k4]) (fun _ _ _ _ _ _ _=>by simp only[k4]) l
lemma V6 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then B6 l h d (shiftRight d 5) q k p a b g (c7 e) m o (j7 e) (lor a.tt b.tt) else F6 h d (shiftRight d 5) q k p a b g (c7 e) m o (j7 e) (land a.tt b.tt)) (j3 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l9 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=C0 (by omega);have i:ble (succ (succ c)) c=AB:=C0 (by omega)
 cases f<;>(
  unfold F6 V5 B6 W1 j6 j8 l9;simp only[i9,nH,lG,g8,ak,ad,↓reduceIte];first
  | (cases j3 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b9 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases n8 (land a.tt b.tt) p<;>simp[j,i,n7])
  | (cases j3 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b9 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases n9 l (lor a.tt b.tt) p<;>simp[j,i,n7]))
lemma Lj (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):F7 e f d (shiftRight d 5) r q k o (j7 (f2 o))=AC->(k9 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Kf] at h;refine I2 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[k4] at p
 all_goals first
  | (have g:=V6 e f d c r q k o AB a b (lor (c7 i) (c7 j)) i j l;simp only[ad,↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m p)
  | (have g:=V6 e f d c r q k o AC a b (lor (c7 i) (c7 j)) i j l;simp only[↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m p)
lemma Ks (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(k9 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->F7 e f d (shiftRight d 5) q p k j (j7 (f2 j))=AC:=by
 intro m;rw[Kf];refine H9 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=V6 e f d c q p k j AB a b (lor (c7 h) (c7 i)) h i l;simp only[ad,↓reduceIte,e6,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g8] using v⟩)
  | (have g:=V6 e f d c q p k j AC a b (lor (c7 h) (c7 i)) h i l;simp only[↓reduceIte,e6,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g8] using v⟩)
lemma W0 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (Y1 i a0 d (shiftRight d 5) e p r k ws f a b y (c7 g) t z (e5 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j3 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l9 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=J7 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold Y1 j6 j8 l9
 simp only[i9,P6,t0,k4,g8,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j3 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n8 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j3 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n9 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,n6,n7];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma lP (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):O8 e f d (shiftRight d 5) c p r q k o (e5 (f2 o))=AC->(k9 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold O8 at h;refine I2 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=W0 e f d c p r q k o t AB a b (lor (c7 i) (c7 j)) i j l;simp only[ad,↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m v)
  | (have g:=W0 e f d c p r q k o t AC a b (lor (c7 i) (c7 j)) i j l;simp only[↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m v)
lemma jY (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(k9 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->O8 e f d (shiftRight d 5) c o r q k j (e5 (f2 j))=AC:=by
 intro m;unfold O8;refine H9 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=W0 e f d c o r q k j t AB a b (lor (c7 h) (c7 i)) h i l;simp only[ad,↓reduceIte,e6,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g8] using z⟩)
  | (have g:=W0 e f d c o r q k j t AC a b (lor (c7 h) (c7 i)) h i l;simp only[↓reduceIte,e6,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g8] using z⟩)
lemma Cz (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,u0 l o g i ls pz c f z m e=AC->(w8 l o g d y ls pz z m e (c7 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (u0 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[g0,ae] at h;simp only[w8,ap,ae];rcases h with j | h2
  . left;unfold J6;simp only[Dw,Mv,g8] at j;obtain ⟨_,j⟩:=f5 j;obtain ⟨hp,j⟩:=f5 j;obtain ⟨hg,j⟩:=f5 j;obtain ⟨hf,j⟩:=f5 j;rw[g0,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,n6,List.any_cons,any_nil,bl,q,aj,<- a2,g8,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f5 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f5 p;obtain ⟨t,p⟩:=f5 p;obtain ⟨a1,p⟩:=f5 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c7 (a::e)=lor (c7 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma F0 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:e9) (o:ℕ):I5 h d c l k m a b g e i j f o=p5 h d c l AB k m a AB b AB g e i j f o:=by
 unfold I5 p5;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i9]
lemma F1 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:e9) (p:ℕ):I8 g i d c m k o a b h e j l f p=p7 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold I8 p7;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i9]
lemma J2 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:e9) (p:ℕ):P7 j d c q k o a m b l h e g i f p=p5 j d c q AB k o a m b l h e g i f p:=by
 unfold P7;cases m<;>cases l
 . exact F0 ..
 . simp[V9,p5,i9]
 . simp[V9,p5,i9]
 . rfl
lemma J5 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:e9) (q:ℕ):Q1 g l d c r k p a o b m i e h j f q=p7 g l d c r AB k p a o b m i e h j f q:=by
 unfold Q1;cases o<;>cases m
 . exact F1 ..
 . simp[W2,p7,i9]
 . simp[W2,p7,i9]
 . rfl
lemma Ce {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:e9} {q:ℕ}:p5 l d c o m k p a AB b AB i e g j f q=AC->p5 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p5;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i9]<;>tauto
lemma Cg {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:e9} {r:ℕ}:p7 g m d c p o k q a AB b AB j e i l f r=AC->p7 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold p7;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i9]<;>tauto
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
abbrev G1 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 z3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (z3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    z3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    z3 (xor zlo zhi) fun zs1 =>
    z3 (lor (lor (lor (e7 pre) (e7 mid)) (e7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (z3 (land zlo zs1) fun zs0=>z3 (xor zs1 zs0) fun za0=>AA (j6 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A3 pre mid (e5 post) fun r=>k nw r) (j8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A3 pre mid (e5 post) fun r=>k nw r) isOr) (AA (n8 tt ws) (n9 cell tt ws) isOr)
     AA (AA (AA (z3 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (l4 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (z3 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (z3 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Ko (f a b:J) (d e c:W J):b9 AB (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)=lor (c7 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)
   (f::a::b::f4 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B5 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B5 d e c)))
 rw[J4 AB g];exact kE f a b d e c
lemma C9 (f a:J) (d e c:W J):b9 AB (f::a::m3 d e c)=lor (lor (lor (lor (c7 d) (c7 e)) (c7 c)) f.s0) a.s0:=by rw[J4 AB (List.Perm.cons f (List.Perm.cons a (B5 d e c)))];exact kK f a d e c
lemma U8 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l9 g t c d f y p o j a b (e6 d a) (e6 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j3 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then n9 g (lor a.tt b.tt) j else n8 (land a.tt b.tt) j)=AC:=by
 unfold l9 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n8 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n9 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma U2 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\G1 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(l9 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e7 b0) (e7 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=J7 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=z8 (by omega);have y:beq (succ sz) c=AB:=z8 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[G1,ad,↓reduceIte] at d h;rw[j5] at h;obtain ⟨q,h⟩:=f5 h;rw[j5,j5,j5,j5,g0,g0,g0,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,k5];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f5 h1;obtain ⟨j,h1⟩:=f5 h1;simp only[k5] at f;rw[j5,j5] at h1
      (first | unfold j6 at h1 | unfold j8 at h1);simp only[t0,k4] at h1
      simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f5 m;simp only[k5] at f;rw[j5] at m;obtain ⟨p,m⟩:=f5 m;obtain ⟨j,m⟩:=f5 m;rw[j5,j5] at m;(first | unfold j6 at m | unfold j8 at m);simp only[t0,k4] at m;simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f5 l;simp only[k5] at f;rw[j5] at l;obtain ⟨o,l⟩:=f5 l;obtain ⟨j,l⟩:=f5 l;rw[j5,j5] at l;(first | unfold j6 at l | unfold j8 at l);simp only[t0,k4] at l;simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j5] at g;obtain ⟨i,g⟩:=f5 g;obtain ⟨j,g⟩:=f5 g;rw[j5,j5] at g
      (first | unfold j6 at g | unfold j8 at g);simp only[t0,k4] at g
      simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f5 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=U8 (by simpa only[e6] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l9 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,k5,ap,n6,n7,ae] at h;refine ⟨d,?_⟩;simp only[G1,ad,↓reduceIte];rw[j5];apply g3 q;rw[j5,j5,j5,j5,g0,g0,g0,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- k5] at f;apply g3 f;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- k5] at f;apply g3 f;rw[j5];apply g3 p;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- k5] at f;apply g3 f;rw[j5];apply g3 o;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j5];apply g3 i;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g3 b2 hn)
lemma nV (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):K4 p j c (shiftRight c 5) (c7 m) (e0 m) ls pz a1 i m (f3 (fun _=>AB) (f2 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/u0 p j c (c7 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=J7 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=z8 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=z8 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f2 m=f.reverse++a::(g.reverse++b::e) ->
   j3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then p7 p j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (lor a.tt b.tt)
    else p5 j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (land a.tt b.tt))=AC ->
   (l9 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,I0 j (f0 c l a b).s0 (f0 c l a b).s1 (f0 c l a b).a0 kw f g (f3 o e)=l4 j (f0 c l a b::kw::m3 f g e):=fun kw=>by
   rw[Kn,o4,<- U4]
  have d1:b9 AB (AA (f0 c l a b::b::a::m3 f g e) (f0 c l a b::a::b::m3 f g e) f.isEmpty)=lor (c7 (f2 m)) (f0 c l a b).s0:=by
   rw[Ko,<- a2]
  cases l<;>(
   simp only[p5,p7,ad,↓reduceIte] at c3 h;simp only[f0,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f5 h;rw[g0,g0,g0,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,k5];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f5 h1;(first | unfold O9 at h1 | unfold P2 at h1);obtain ⟨hf,h1⟩:=f5 h1;simp only[k5] at q
     (first | unfold j6 at h1 | unfold j8 at h1);simp only[z7,o4] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f5 v;obtain ⟨q,v⟩:=f5 v;simp only[k5] at q;(first | unfold G0 at v | unfold G2 at v);obtain ⟨l1,v⟩:=f5 v;obtain ⟨b0,v⟩:=f5 v;simp only[k5] at b0;obtain ⟨c1,v⟩:=f5 v;obtain ⟨hf,v⟩:=f5 v
     (first | unfold j6 at v | unfold j8 at v);simp only[z7,o4] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f5 t;obtain ⟨q,t⟩:=f5 t;simp only[k5] at q;(first | unfold G0 at t | unfold G2 at t);obtain ⟨l0,t⟩:=f5 t;obtain ⟨b0,t⟩:=f5 t;simp only[k5] at b0;obtain ⟨c1,t⟩:=f5 t;obtain ⟨hf,t⟩:=f5 t
     (first | unfold j6 at t | unfold j8 at t);simp only[z7,o4] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f5 h4;have e1:c7 (f2 m)=j:=by rw[F4];exact beq_eq.mp k3
     (first | unfold Db at h4 | unfold Df at h4);obtain ⟨d2,h4⟩:=f5 h4;obtain ⟨k2,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j6 at h4 | unfold j8 at h4);simp only[z7,o4] at h4;simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:u8),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p5 j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->p7 p j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   y4 ls fA fO (f3 o (f2 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[V8] at c2
  exact I2 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AB a b f g e a2 hp (by simpa only[k4,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AC a b f g e a2 hp (by simpa only[k4,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold K4;cases r:beq (c7 m) j
 . rw[Lr,o4,Lz];cases (f2 m).filter (fun w=>!l7 (xor j (e0 m)) w) with
   | nil =>
    rw[g0,ae];rintro (q | hu)
    . left;unfold Ds at q;rw[X3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,J2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,J5];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g0,ae];rintro (q | hu)
     . left;unfold Dt at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J2] at h;exact h) | (rw[F0] at h;exact Ce h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J5] at h;exact h) | (rw[F1] at h;exact Cg h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Du at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J2] at h;exact h) | (rw[F0] at h;exact Ce h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J5] at h;exact h) | (rw[F1] at h;exact Cg h)) q
     | cons _ _=>intro q;left;unfold Cv at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[F0] at h;exact Ce h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[F1] at h;exact Cg h) q
 . rw[g0,ae];rintro (q | hu)
   . left;rw[X3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma nU (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):Q5 o i d (shiftRight d 5) (c7 ws) ls pz k ws (f3 (fun _=>AB) (f2 ws))=AC->(k9 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=J7 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=C0 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=z8 (by omega);unfold Q5;cases beq (c7 ws) i
 . intro a2;rw[V8] at a2;refine I2 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Cs,Cw] at h;simp only[k4] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨b0,h⟩:=f5 h;obtain ⟨j,h⟩:=f5 h;obtain ⟨l,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[k5] at hb j;rw[g0] at j;(first | unfold j6 at h | unfold j8 at h);simp only[z7,o4] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,n6,n7,ae,bl,e6];first
    | (have r:=U3 i (f0 d AB a b) f g (f3 (fun _=>AB) e);simp only[o4,<- D0,f0,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=U3 i (f0 d AC a b) f g (f3 (fun _=>AB) e);simp only[o4,<- D0,f0,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[G3];unfold Do;refine I2 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f5 h;rw[g0,ae] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e6];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f5 p;simp only[k5] at hb;obtain ⟨j,p⟩:=f5 p;simp only[k5] at j;obtain ⟨l,p⟩:=f5 p;obtain ⟨hf,p⟩:=f5 p
      (first | unfold j6 at p | unfold j8 at p);simp only[t0,k4] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
      | (have r:=V1 i (f0 d AB a b) f g (e5 e);simp only[k4,<- D0,f0,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=V1 i (f0 d AC a b) f g (e5 e);simp only[k4,<- D0,f0,↓reduceIte] at r;rw[r] at l)
      rw[g0] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g0,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f5 h2;obtain ⟨b2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold j6 at h2 | unfold j8 at h2);simp only[t0,k4] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
        | (have t:=(C9 (f0 d AB a b) a f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C9 (f0 d AC a b) a f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f5 h3;obtain ⟨b1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold j6 at h3 | unfold j8 at h3);simp only[t0,k4] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
        | (have t:=(C9 (f0 d AB a b) b f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C9 (f0 d AC a b) b f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma nW (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):Q6 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e5 (f2 j))=AC->(k9 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold Q6
 exact I2 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (U2 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[G1,j5,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (U2 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[G1,j5,↓reduceIte] using h⟩)
lemma nI (e i r g d f:ℕ) (p:aa×g7):l8 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(w6 i p.2.ws||(t6 e g d (succ (succ f)) p).any (fun q=>l8 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold l8 t6;simp only[z,ad,↓reduceIte,ai,al,V7];unfold X6;simp only[g0,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;cases s:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[G3,g8] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h8 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact lP e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[X9,g8] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Lj e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold l8 t6;simp only[z,↓reduceIte,ah,an,V7];unfold Y0;simp only[g0,X9,G3,Ly,Lg,g8,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;have a0:h8 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h8 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h8 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h8 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h8 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h8 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact nW e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h8 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases nV e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g8] using c) with hb | y
           . exact inl hb
           . exact inr (Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g8] using y))
       . rw[m] at c;rw[ae] at c;have a2:h8 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact nU e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g8] using hb)
         . right
           have c1:AB=ble (succ (h8 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h8 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Lj e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma jW (e c f g d m:ℕ) (o:W (aa×g7)) (j:o.all (fun p=>!w6 c p.2.ws)=AC) (i:(o.flatMap (t6 e g d (succ (succ m)))).all (fun q=>!l8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:w6 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=nI e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (t6 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma N7 (f c e g d l:ℕ) (j:W g7) (i:j.all (fun s=>!w6 c s.ws)=AC) (h:(j.flatMap (fun s=>t6 f g d (succ (succ l)) (AC,s))).all (fun q=>!l8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!l8 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=jW f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g1 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A5 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g1 l)) d) d&&beq (b9 (!beq l.length (k+1)) l) f&&(if beq l.length k then l4 f l else AC)
end FastEval
section Soundness
def P5 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d5 x l<=1/\(d5 x l=1->P l)
structure e8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t8 pairs w.tt
 hhi:w.hi=t7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:P5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:P5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma o9 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e8 M d c w):P5 w.c c.length (fun l=>h5 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ v0 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,v9];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Dp p n;refine ⟨m,fun g=>(B3 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n4 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma x8 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma mI {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma oK {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[D2,e.sub,f.sub]
 . rw[e.hlo,f.hlo,oG]
 . rw[e.hhi,f.hhi,oE]
 . refine ⟨v0 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[v9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Dp u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D2];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v7 e.hb.1,fun l g=>?_⟩;rw[x9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=X8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D2,uP (j i).1,vP (j i).2,cg]
lemma oV {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[F9,e.sub,f.sub]
 . rw[e.hlo,f.hlo,oT]
 . rw[e.hhi,f.hhi,oM]
 . refine ⟨v7 e.ha.1,fun l g=>?_⟩;rw[x9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=X8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F9,uP (j i).1,vP (j i).2];rfl
 . refine ⟨v0 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[v9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Dp u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F9];rcases j i with h | h
   . rw[uP h,bh,O3 (by rw[bi,cg])]
   . rw[vP h,O3 (by rw[bi,cg])]
lemma oL {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e8 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e8 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,oH (fun o h=>(j o h).1)]
 . rw[e.hhi,oF (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,v4,v3];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O4 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O4 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma mX {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e8 M j c a) (q:e8 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d5 r l) (a0:∀ l < c.length,d5 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e8 M j c w->∀ l < c.length,¬(d5 w.a l=1/\d5 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Ch c.length r (a.c&&&b.c) o (v7 (o9 i).1) (fun l e=>by
  rw[x9];have h0:=a0 l e;have h1:=((o9 i).2 l e).1;have h2:=((o9 q).2 l e).1;have h3:=(X8 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d5 d l<=1/\d5 d l+d5 (a.c&&&b.c) l=d5 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n1 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n1 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact kS c.length _ _ t.1 s.1 (fun l e=>by
   change d5 (r - d) l=d5 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d5 a.nc l=1^^^(d5 a.a l|||d5 a.b l)/\d5 b.nc l=1^^^(d5 b.a l|||d5 b.b l) /\
   d5 a.c l=d5 a.a l|||d5 a.b l/\d5 b.c l=d5 b.a l|||d5 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Dg,Cf _ _ e,v9],
   by rw[q.hnc,q.hc,Dg,Cf _ _ e,v9],
   by rw[i.hc,v9],by rw[q.hc,v9]⟩
 cases m<;>simp only[↓reduceIte,ad,i4,i1]
 . exact b0 _ _ (v0 (v7 i.ha.1) (v7 q.ha.1))
    (v0 (v0 i.ha.1 q.ha.1) (v7 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v9,x9,e1,e2,e3,e4] using mK (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (v0 (v7 i.hb.1) (v7 q.hb.1))
    (v0 (v7 i.ha.1) (v0 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v9,x9,e1,e2,e3,e4] using mV (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma jZ {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e8 M d c a) (g:e8 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d5 (a.c&&&b.c) l<=d5 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,x9,v9]
 . exact kR o m j i
 . exact lE o m j i
lemma oB (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma oJ (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g6 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g6,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma J8 (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma nO (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma N9 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e8 M c g w) (h:j1 (f6 M) (g6 M) e nu s (m.map J.tt).toFinset):b9 AC m=2^c.length - 1:=by
 apply au;intro r;rw[m9,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=jN (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (oB M c[r].1 c[r].2) (oJ M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n5 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e6 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[n5 (j w p)] at i;simp[l] at i
lemma Cm {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e8 M c f w) (h:j1 (f6 M) (g6 M) e 0 v (m.map J.tt).toFinset):b9 AB m=2^c.length - 1:=by
 apply au;intro r;rw[m9,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=jO (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (J8 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n4 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n4 (i w p)] at g;simp[j] at g
lemma I4 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e8 M c f w) (h:j1 (f6 M) (g6 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):b9 AB i=2^c.length - 1:=by
 have e:=p6 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[m9,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (J8 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n4 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n4 (l w s)] at g;simp[m] at g
lemma Kj {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),j1 (f6 M) (g6 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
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
      refine ⟨s,∅,cy _,BS _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J8 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (J8 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (J8 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (nO M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p6 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J8 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma La {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e8 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):l4 (2^c.length - 1) ws=AC:=by
 rw[F8,ag];set c2:=2^c.length - 1;set d:=c2^^^e0 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i4,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(e0 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n4 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[n5 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[x8 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[n5 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold l7;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[lM,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold A0;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n4 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold A0;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[x8 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(A0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold A0 at t;split_ifs at t
       . rw[n5 (f w j)] at t;simp[h] at t
       . rw[x8 (f w j)] at t;simp[h] at t
       . rw[n4 (f w j)] at t;simp[h] at t
lemma Ci {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e8 M e l w) (h:j1 (f6 M) (g6 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):l4 (2^e.length - 1) i=AC:=by
 have f:=p6 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=I4 hp m j h (Nat.le_refl _) (by omega);refine La i j (i.map J.tt).toFinset ∅ (cy _) (BS _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m9,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n4 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Kj hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact La i j R S hR hS o t
lemma Km {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e8 M c l w) (h:j1 (f6 M) (g6 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p6 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=I4 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BS _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m9,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n4 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Kj y q nu _ h (by rw[bv m,bx,z];omega)
lemma lN {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e8 M c l w) (h:j1 (f6 M) (g6 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (b9 AC r) j.s0) (2^c.length - 1)||beq (lor (b9 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Km hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e8 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (b9 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i1,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n4 d];simp[q,p,o]
      . left;rw[m9,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n5 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[x8 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m9,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n5 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(b9 AC r).testBit i=AB:=by rw[m9,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[n5 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[x8 d];simp[q]
    . rw[n4 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma lO {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e8 M e t w) (h:j1 (f6 M) (g6 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):A6 (2^e.length - 1) (b9 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Km hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e8 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (b9 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i1,i1,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n4 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n4 d];simp[p,o,m]
        . left;left;rw[m9,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n5 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[x8 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[x8 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m9,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n5 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(b9 AC r).testBit i=AB:=by rw[m9,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[n5 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[x8 c,x8 d];simp[p]
    . rw[x8 c,n4 d];simp[p]
    . rw[n4 c,x8 d];simp[p]
    . rw[n4 c,n4 d];simp[p]
 unfold A6;simp only[g0,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Cn {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j1 (f6 M) (g6 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w7 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=V0 i h;simp[w7,ha]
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
     . rcases r.1 with s | s<;>simp[w7,g0,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w7,g0,ae,beq_eq,i4];left;rw[l,j,bj,<- s]
       . simp only[w7,g0,ae,beq_eq,i1];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=V0 i hs';simp only[g6,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm
     simp[w7,g0,hx,b2]
lemma Lh {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j1 (f6 M) (g6 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):C2 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f6] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Cn u3 h h1;cases ws with
   | nil=>simp[w7] at l1
   | cons a t=>cases t with
    | nil=>simpa[C2,w7] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w7,C2,g0,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w7] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p6 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g9,a1.toNat+o.toNat<=nb.toNat /\
      t4 (f6 M) (g6 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t4 (f6 M) (g6 M) o s1 z2 g9/\g9={e}:=by
     rcases h with ⟨s1,⟨d1,⟨g9,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨g9,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,g9,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,g9,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,g9,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,g9,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,g9,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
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
       simp only[C2,g0,ae,beq_eq,i4,i1];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[C2,g0,ae,beq_eq,i4,i1,w9];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[C2,g0,ae,beq_eq,i4,i1,w9];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[C2,g0,ae,beq_eq,i4,i1];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def i3 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d5 w.c l).sum
lemma kH {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e8 M d c w) {l:ℕ} (y:l < c.length):i3 h l<=((h.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i3]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e8 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(o9 f).2 l y;simp only[i3,bu,cu,BW,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:h5 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i3 at i;omega
  . have q:d5 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p4 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n3 (f6 e) (g6 e) u un (f e) av /\
   (∀ w ∈ ws,j4 e av (w.tt&&&e)) /\
   d5 pz l+lb_l+i3 ws l=32+u+k
lemma kV {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p4 c d k e o m) (hle:f<=e):p4 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma I6 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e8 M j c w) (i:p4 avM_fn c k nu pz v) (b0:j1 (f6 M) (g6 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g4 c.length=g4 c.length:=by
 rw[v8 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j4 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Kl e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Lm r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (O5 f (by omega) a2)
 have hfc:=kH b2 a1 hl;omega
lemma kC {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g7),(c ∈ t5 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b9 d p)) (f4 m (p.reverse++j) f) f AB\/c ∈ t5 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b9 d p)) (f4 m (p.reverse++j) f) f AC)->c ∈ D5 l o i d g s v t r a (e6 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,D5,bk,BM,y5,i1,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,D5,bk];right;apply z (y::j) (lor e (e6 d y)) f c;simpa[ba,aN,o6,i1,bg] using q
lemma kD {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g7),(c ∈ t5 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b9 d o)) (b9 d l)) (f4 (o.reverse++i) l.reverse f) f AB\/c ∈ t5 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b9 d o)) (b9 d l)) (f4 (o.reverse++i) l.reverse f) f AC)->c ∈ k9 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,k9,bk,BM,y5,i1,co] at p ⊢;left;exact kC l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,k9,bk];right;apply v (y::i) (lor e (e6 d y)) l f c;simpa[ba,aN,o6,i1,bg] using p
lemma lT {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g7),c ∈ J6 i j g f p r q o a (lor d (b9 AB l)) ((l.reverse++h).reverse++e) e->c ∈ w8 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,w8,bk,BM,y5,i1,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,w8,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,o6,e6,i1,bg] using m
lemma Ma {d c:W J} (e:d.Perm c) (l:ℕ):i3 d l=i3 c l :=
 (e.map _).sum_eq
lemma jM {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e8 M k1 c a) (m:e8 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f6 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p4 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d5 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p4 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d5 b1 l<=62/\d5 b1 l+d5 nw.c l=d5 pz l+d5 (a.c&&&b.c) l):=by
 have f:=o9 i;have g:=o9 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact v0 (v0 i.ha.1 m.ha.1) (v7 i.hb.1)
  . exact v0 (v7 i.ha.1) (v0 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d5 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,x9,v9]
  . exact mB (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact mJ (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d5 (a.c&&&b.c) l<=1:=fun l e=>by rw[x9];exact (X8 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Ch c.length pz (a.c&&&b.c) e2.1 (v7 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n1 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=jZ i m t
 have d:∀ l < c.length,d5 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d5 ((pz+(a.c&&&b.c)) - nw.c) l+d5 nw.c l=d5 pz l+d5 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d5 (a.c&&&b.c) l<=d5 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n3 (f6 za) (g6 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j4 za q (w.tt&&&za))/\d5 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i3 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i3 ws l=d5 a.c l+d5 b.c l+i3 r l:=by rw[Ma y l];simp only[i3,bu,cu];omega
  have s0:i3 (nw::r) l=d5 nw.c l+i3 r l:=by simp only[i3,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j4 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d5 a.c l=0/\d5 b.c l=0
  . have z1:d5 (a.c&&&b.c) l=0:=by rw[x9,h0.1,h0.2];rfl
    rcases Ld av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Kz c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Lb c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Dd (j w hw)),by omega⟩
  . have o1:d5 a.c l=1\/d5 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>V2 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>V2 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(mA u2 t3).2 o1;rw[x9] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d5 x.c l<=1)->(x=a\/x=b) ->
   p4 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g9:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g9.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g9.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i3 (nw::x::r) l=d5 x.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n1 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i3 (nw::a::b::r) l=d5 a.c l+d5 b.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma jT {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e8 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g6 M a.tt) (y:ws.Perm (a::r)) (q:p4 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d5 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p4 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d5 a1 l<=62/\d5 a1 l=d5 pz l - d5 a.c l):=by
 have e:=o9 d3;have d:=n1 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n3 (f6 n) (g6 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j4 n j (w.tt&&&n))/\d5 (pz - a.c) l+h4+i3 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i3 ws l=d5 a.c l+i3 r l:=by rw[Ma y l];simp only[i3,bu,cu]
  have h3:i3 (nw::r) l=d5 a.c l+i3 r l:=by simp only[i3,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j4 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d5 a.c l=0
  . rcases Le (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Kz v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Lc v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Dd (i w hw)),by omega⟩
  . have t:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,O4 (z _ c3)];rcases (B3 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n1 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i3 (nw::a::r) l=d5 a.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Cj {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e8 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(w8 M (2^c.length - 1) g e sz ls pz o p f (c7 f)).any (fun s=>l s.ls s.pz s.ws)=AC->u0 M (2^c.length - 1) g (c7 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[w8,ap,ae] at h;change AA (motive:=fun _=>aa) (u0 M (2^c.length - 1) g (c7 o) ls pz d l o m (a::f)) AC _=AC;rw[g0,ae];rcases h with v | h2
  . left;unfold J6 at v;dsimp only at v;cases t:G6 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w5 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,n6,List.any_cons,any_nil,bl,b2,aj,<- e1,g8,ae] at v;simp only[Dw,i9,P6,Mv,g8]
    have y:beq (lor (b9 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (b9 AB f) (b9 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (b9 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i1,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i1,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:b9 AB o|||a.s1=((b9 AB f|||b9 AB m)|||a.a0)|||a.s0:=by
         rw[b0,B4,z5,o6,<- mI q];apply au;intro j;simp only[ar,e6];cases (b9 AB f).testBit j<;>cases (b9 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,m9,n5 q];have h0:o.any (fun w=>(e6 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n4 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c7 (a::f)=lor (c7 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma U5 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d5 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d5 δ l<=1) (o:c < 64^L) (p:∀ l < L,d5 c l<=1) (s:beq (land (sub pz δ) (g4 L)) (g4 L)=AC) (r:beq (land (sub (sub pz δ) c) (g4 L)) (g4 L)=AC):beq (land (sub pz c) (g4 L)) (g4 L)=AC:=by
 have d:=n1 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d5 (pz - δ) l :=
  (v8 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using s)
 have g:=n1 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d5 (pz - δ - c) l :=
  (v8 L (pz - δ - c) g.1).mp (by simpa[i4,beq_eq] using r)
 have f:=n1 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((v8 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Lf {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d5 g l<=1) (i:e < 64^L/\∀ l < L,d5 e l<=1) (j:f < 64^L/\∀ l < L,d5 f l<=1) (h:d < 64^L/\∀ l < L,d5 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d5 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i1,i4,v9,x9];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma X7 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e8 M d c w):w.nc < 64^c.length/\∀ l < c.length,d5 w.nc l<=1:=by
 have h:=o9 f;have i:o5 c.length < 64^c.length:=lJ c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Dg,Cf c.length l g];have hcl:=(h.2 l g).1
 interval_cases d5 w.c l<;>decide
lemma Kw {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e8 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c7 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c7 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i1,i4,w9,ar,aq,ax] at f;rw[<- f];cases c:(c7 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c7 i).testBit r=AC:=by
     rw[g8,m9,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c7 i).testBit r=AC:=by
     rw[g8,m9,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i4,i1,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma lY {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i4,i1,w9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma lZ {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i4,i1,w9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma W4 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f4 d e c):w ∈ g:=by rw[f];unfold f4 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma U9 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e8 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:b9 AB (f0 guard isOr a b::k::f4 h i g)=2^c.length - 1):c7 q=2^c.length - 1:=by
 rw[g8];have ha:e8 M c e a:=j a (f ▸ by simp)
 have hb:e8 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,m9];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(b9 AB (f0 guard isOr a b::k::f4 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[m9,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases lY ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,W4 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n4 (j w y)];simp[p]
lemma jH (m:W J) (r:ℕ):(e0 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[e0,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[e0,ar,aq,ae,ag,De,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Ke {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e8 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f4 j l c) (y:l7 ((2^d.length - 1)^^^e0 ws) w=AB):l4 (2^d.length - 1) (f0 o q a b::g::f4 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e8 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e8 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=W4 a1 v;have t:e8 M d s w:=e2 w c3
 have i:(a::b::f4 j l c).map J.tt |>.Nodup:=by
  have hp:AV (a::b::f4 j l c) ws:=by
   rw[a1];unfold f4;have h1:AV (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BN
   have h2:AV (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- aN];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(bb.mp i).1 (h0 ▸ ay.mpr ⟨w,cc _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(bb.mp (bb.mp i).2).1 (h0 ▸ ay.mpr ⟨w,v,rfl⟩);have b0:(f4 j l c).map J.tt |>.Nodup:=(bb.mp (bb.mp i).2).2;set f:=f0 o q a b::g::f4 j l c
 have b2:∀ r,w.s1.testBit r=AC->(e0 ws).testBit r=AB->(e0 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(e0 f).testBit r=AC:=by cases h:(e0 f).testBit r<;>simp_all
  rw[jH] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>I1 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f0 o q a b).s1.testBit r=AB:=by
   cases h:(f0 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases lZ ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f0 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (W4 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (W4 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l7 (p^^^e0 f) w=AB:=by
  unfold l7 at y ⊢;simp only[BO] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^e0 ws) e) 0=AB->beq (land (p^^^e0 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^e0 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^e0 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^e0 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i4,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n5 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^e0 f)&&&e).testBit r=AB:=by rw[<- i4,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(e0 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[F8]
 have d3:f.all (l7 (p^^^e0 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma I7 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f4 d e c:=by
 rw[f] at j;unfold f4;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Kp {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma kU {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f4 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I7 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,I7 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BX] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Kp f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Kp f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma kT {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f4 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,I7 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I7 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,I7 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Mm {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];have f:¬ r < c.length:=by omega
 simp[f]
lemma jA {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e8 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:l7 ((2^c.length - 1)^^^e0 d) u1=AB) (d2:l7 ((2^c.length - 1)^^^e0 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->u0 d1 (2^c.length - 1) a2 (c7 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,l7 (e^^^e0 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c7 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l7 at hv;simp only[BO] at hv
  have h4:∃ r,(land (e^^^e0 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^e0 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^e0 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i4,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Mm j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(e0 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(e0 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (I1 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g8,m9];cases h:d.any (fun w=>(e6 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e6,g.2])
    . have b1:=b2 a ha;rw[e6,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c7 d) a.s1) e=AB:=fun a ha=>z8 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i1,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i1,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (u0 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c7 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma mG {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e8 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d5 pz l) (z2:succ sz=i):((k9 M (2^a2.length - 1) (g4 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/u0 M (2^a2.length - 1) (g4 o.length) (c7 p) ls pz AC d1 p p []=AC)->K4 M (2^a2.length - 1) (g4 o.length) (shiftRight (g4 o.length) 5) (c7 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC:=by
 let d:=g4 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f2 p).map J.tt).Nodup:=((J1 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f2 p,e8 M a2 o w:=fun w hw=>x1 w ((J1 p).subset hw);have t2:ble (sub sz 1) i=AC:=J7 (by omega);have g9:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=z8 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=z8 (by omega)
 have v:∀ {j a b f g e w},f2 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f4 f g e->l7 (m^^^e0 (f2 p)) w=AB ->
   ¬ (l4 m (f0 d j a b::a::f4 f g e)=AC\/l4 m (f0 d j a b::b::f4 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Ke hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Ke hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f2 p=f.reverse++a::(g.reverse++b::e) ->
   ((l4 m (f0 d j a b::a::f4 f g e)=AC \/
    l4 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (l9 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j3 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then p7 M m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (lor a.tt b.tt)
    else p5 m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f2 p:=r ▸ by simp
  have h0:b ∈ f2 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d5 a.c l<=1:=⟨(o9 a0).1,fun l hl=>((o9 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d5 b.c l<=1:=⟨(o9 z).1,fun l hl=>((o9 z).2 l hl).1⟩;have hδ_and:=Lf ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (X7 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (X7 a0);have hδ_or:=Lf ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (X7 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (X7 a0)
  have s0:∀ kw:J,I0 m (f0 d j a b).s0 (f0 d j a b).s1 (f0 d j a b).a0 kw f g (f3 b0 e)=l4 m (f0 d j a b::kw::m3 f g e):=fun kw=>by
   rw[Kn,o4,<- U4]
  have r0:b9 AB (AA (f0 d j a b::b::a::m3 f g e) (f0 d j a b::a::b::m3 f g e) f.isEmpty)=lor (c7 (f2 p)) (f0 d j a b).s0:=by
   rw[Ko,<- r]
  obtain ⟨m1,e3,hf⟩:=U8 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f0,ad,↓reduceIte] at s0 r0;unfold l9 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g9,s1,v2,v1,t3,ah,ai,aj,al,an,ao,k5,ap,n6,n7,ae] at h;refine ⟨m1,?_⟩;simp only[p5,p7,ad,↓reduceIte];apply g3 e3;rw[g0,g0,g0,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- k5] at hb;apply g3 hb;(first | unfold O9 | unfold P2);apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- U4];simpa[f0] using e4));have n:ck a=AC:=by first | exact U5 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact U5 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g3 (by simp[w0,n]);simp only[<- k5] at hb;apply g3 hb;(first | unfold G0 | unfold G2);apply g3 m0;simp only[<- k5] at l0;apply g3 l0;rw[<- s0 a] at e4;apply g3 e4;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- U4];simpa[f0] using e4));have k:ck b=AC:=by first | exact U5 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact U5 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g3 (by simp[w0,k]);simp only[<- k5] at hb;apply g3 hb;(first | unfold G0 | unfold G2);apply g3 l2;simp only[<- k5] at l0;apply g3 l0;rw[<- s0 b] at e4;apply g3 e4;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Kw AB hwf' k0 h0 (beq_eq.mp k1);rw[F4] at y;apply g3 (beq_eq.mpr y);unfold Db;apply g3 l3;rw[F4,y] at k1;apply g3 k1)
     | (have y:=Kw AC hwf' k0 h0 (beq_eq.mp k1);rw[F4] at y;apply g3 (beq_eq.mpr y);unfold Df;apply g3 l3;rw[F4,y] at k1;apply g3 k1)
     apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:u8),
   (∀ j a b f g e,f2 p=f.reverse++a::(g.reverse++b::e) ->
    (l4 m (f0 d j a b::a::f4 f g e)=AC\/l4 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p5 m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,p7 M m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->y4 ls fA fO (f3 b0 (f2 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[V8]
  exact H9 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change K4 M m d (shiftRight d 5) (c7 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC;unfold K4;cases c2:beq (c7 p) m
 . rw[Lr,o4,Lz,show xor m (e0 p)=m^^^e0 (f2 p) from by rw[Dc];rfl]
   cases hf:(f2 p).filter (fun w=>!l7 (m^^^e0 (f2 p)) w) with
   | nil =>
    rw[g0,ae];rcases d3 with t | hu
    . left;unfold Ds;rw[X3];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J5];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g0,ae];rcases d3 with t | hu
     . left;unfold Dt
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (I7 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J2,F0];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J5,F1];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:u0 M m d (c7 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact jA x1 ((J1 p).subset z0.1) ((J1 p).subset y2.1) o0
       (by rw[<- Dc];simpa using z0.2) (by rw[<- Dc];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Du
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=kU hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J2,F0];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J5,F1];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Cv
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=kT hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,F0];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,F1];exact id) t
 . rw[g0,ae];rcases d3 with t | hu
   . left;rw[X3];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma mF {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e8 M i t w):(k9 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q5 M (2^i.length - 1) guard (shiftRight guard 5) (c7 r) ls pz k r (f3 (fun _=>AB) (f2 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f2 r,e8 M i t w:=fun w hw=>d3 w ((J1 r).subset hw);have a2:ble (sub c 1) c=AC:=J7 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=C0 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=z8 (by omega);intro v;unfold Q5;cases c1:beq (c7 r) l
 . rw[V8];refine H9 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=U8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n6,n7,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Cs | unfold Cw);simp only[k4];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g0] at o;apply g3 hb;apply g3 p;apply g3 o;first
      | (have z:=U3 l (f0 guard AB a b) e f (f3 (fun _=>AB) d);simp only[o4,<- D0,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=U3 l (f0 guard AC a b) e f (f3 (fun _=>AB) d);simp only[o4,<- D0,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c7 (f2 r)=l:=by
       first
       | exact U9 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons a (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact U9 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons a (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[F4] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c7 (f2 r)=l:=by
       first
       | exact U9 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons b (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact U9 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons b (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[F4] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[G3];unfold Do;refine H9 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=U8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n6,n7,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g3 p;rw[g0,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g0] at o;apply g3 hb;apply g3 o;first
      | (have z:=V1 l (f0 guard AB a b) e f (e5 d);simp only[k4,<- D0,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=V1 l (f0 guard AC a b) e f (e5 d);simp only[k4,<- D0,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;rw[g0,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C9 (f0 guard AB a b) a e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C9 (f0 guard AC a b) a e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 d1;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;rw[g0,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C9 (f0 guard AB a b) b e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C9 (f0 guard AC a b) b e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 c3;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn)
lemma mH (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(k9 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q6 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e5 (f2 i))=AC:=by
 unfold Q6
 exact H9 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(U2 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[G1,j5,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(U2 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[G1,j5,↓reduceIte] using hd⟩)
lemma lX {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g7) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e8 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d5 c.pz l) (a1:c.ws.length<=k+4):(w6 target c.ws||(t6 M (2^pairs.length - 1) (g4 lanes.length) (k+2) (nb,c)).any (fun q=>l8 M target g (2^pairs.length - 1) (g4 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->l8 M target g (2^pairs.length - 1) (g4 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (h8 c.ws) (succ (succ (k+2)))=AC:=by rw[y7];exact ble_eq.mpr a1
 cases nb
 . unfold l8 t6;simp only[ad,↓reduceIte,ai,al,V7];unfold X6;simp only[i9,P6,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (b9 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h8 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,G3,g8,v]
         have b2:h8 c.ws<=succ (k+2):=by
          rw[y7] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact jY M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,X9,g8,v];rw[beq_eq.mp o] at d;exact Ks M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold l8 t6;simp only[↓reduceIte,ah,an,V7];unfold Y0;simp only[i9,P6,X9,G3,Ly,Lg,g8,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h8 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h8 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[y7] at a0;cases m:beq (h8 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[y7,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h8 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[y7,beq_eq.mpr t] at j;cases j
           have b1:succ (h8 c.ws) < succ (k+2):=by rw[y7];omega
           rcases d with y | z
           . left;exact mH M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g8];exact Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[y7];omega) (ble_eq.mpr (by rw[y7];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h8 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g8];apply mG (succ (k+2)) (h8 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[y7];omega) (ble_eq.mpr (by rw[y7];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h8 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g8];exact mF (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (h8 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h8 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g8];exact Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (b9 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Ks M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma nA {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e8 M q f w) (z2:p4 m0 f (k+3) nb.toNat pz t) (xd:n0 (f6 M) (g6 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g7) (nb':aa),(if !nb||beq t.length (k+4) then b9 AB t=2^q.length - 1/\nb'=AB/\c ∈ k9 M (2^q.length - 1) (g4 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ k9 M (2^q.length - 1) (g4 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ w8 M (2^q.length - 1) (g4 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w)/\p4 m0 f (k+2) nb'.toNat c.pz c.ws/\n0 (f6 M) (g6 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o3 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=V0 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g4 f.length;have x4:∀ l < f.length,32<=d5 pz l:=(v8 f.length pz z2.1).mp (I6 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:j1 (f6 M) (g6 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ v5 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold v5;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Ci hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[I4 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),b9 d (nw::x::r)=y->beq (lor (e6 d nw|||b9 d r) (e6 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i1,<- hc,o6,o6];apply au;intro i;simp only[ar];cases (e6 d nw).testBit i<;>cases (b9 d r).testBit i<;>cases (e6 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o3 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n0 (f6 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b9 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\n0 (f6 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o3 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w5 M z t=AC:=Lw b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j3 ls a.tt b.tt z=AC:=oI ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=f0 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e8 M q f nw:=by
      have yh:shiftRight gd 5=o5 f.length:=kW f.length;cases e<;>(simp only[nw,f0,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact oK d2 p0 | exact oV d2 p0)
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
     have zj:=jM (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (kV z2 xr) x4 s k1;have a2:p4 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=I6 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[v8 f.length d1 e2];intro l hl;have zr:=(v8 f.length b0 a2.1).mp c1 l hl;have e4:=o9 d2;have w0:=o9 p0
      have xw:∀ j < f.length,31<=d5 d1 j:=fun j hj=>by
       have hq:d5 d1 j+d5 nw.c j=d5 pz j+d5 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((o9 e3).2 j hj).1;omega
      have hsub_le:d5 b0 l<=d5 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n1 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n1 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:b9 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (b9 d l0)) (b9 d l1)) (b9 d a1)=b9 d r:=by simp[r,B4,bg]
     have xz:⟨z,b0,g⟩ ∈ t5 M y gd d (k+3) t.length ls pz t a b (e6 d a) (e6 d b) (lor (lor 0 (b9 d l0)) (b9 d l1)) r a1 e:=by
      unfold t5;have hpor':j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i4,i1,<- o0] using xp
      have hfr':(if e then n9 M z t else n8 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact jS xt;exact kB xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=mX (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f0] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (b9 d l0)) (b9 d l1)) (b9 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e6 d nw|||b9 d r:=by
       rw[k2,i1,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e6 d nw|||b9 d r) (e6 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||A6 y (b9 d r) nw.s0 nw.a0 x.s0 x.a0) then v5 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have g9:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||A6 y (b9 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact lO hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g9,yf,Bool.or_true,CB,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g9:beq (e6 d nw|||b9 d r) y=AC:=by simpa[beq_eq,o6] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (b9 d r) nw.s0) y||beq (lor (b9 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact lN hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,g9,yg,CB,↓reduceIte]
        exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      . exact inl (inr (zp b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (zp a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,CB,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
     have zt:⟨z,b0,g⟩ ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ k9 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply kD l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f4 (l0.reverse++[]) l1.reverse a1=r from by simp[f4,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n0 (f6 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b9 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\n0 (f6 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=nX xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (nP M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:b9 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Cm hp zf ya;simp at hnb0
       . exact I4 hp zi zf ya yc (beq_eq.mp zb)
      have h4:n0 (f6 M) (g6 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact jV k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Cm hp a0 (e1 ▸ o3 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>N9 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:n0 (f6 M) (g6 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o3 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w5 M z t=AC:=Lw b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:G6 ls a.tt z=AC:=nT ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e8 M q f nw:=by subst z1;exact oL (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=jT (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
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
     have c1:b0&&&gd=gd:=I6 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[v8 f.length (pz - a.c) e2];intro l hl;have zr:=(v8 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=o9 d2;have xa:=n1 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:b9 AB g=y:=Cm hp a0 (e1 ▸ x1);have k2:lor (lor 0 (b9 AB l0)) (b9 AB a1)=b9 AB r:=by simp[r,B4]
     have yk:⟨z,b0,g⟩ ∈ J6 M y gd (k+3) t.length ls pz t a (lor 0 (b9 AB l0)) r a1:=by
      unfold J6
      simp only[show G6 ls a.tt (xor M a.tt)=AC from by simpa[w9,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w5 M (xor M a.tt) t=AC from by simpa[w9,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (b9 AB l0)) (b9 AB a1)) a.a0=e6 AB nw|||b9 AB r from by rw[k2,i1,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e6 AB nw|||b9 AB r) y=AC from by simpa[beq_eq,o6] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have g9:beq (lor (e6 AB nw|||b9 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,g9,CB,↓reduceIte,BX];rfl
     have xg:⟨z,b0,g⟩ ∈ w8 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ w8 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=lT l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=z8 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Ll {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e8 M pairs lanes w)->p4 avM_fn lanes k r.toNat pz i->n0 (f6 M) (g6 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->l8 M target (M^^^target) (2^pairs.length - 1) (g4 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=V0 e d;cases r<;>simp[l8,y3,Mj,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold l8 y3;simp only[ad,↓reduceIte];exact Cn e (o3 d) f
   . unfold l8 y3;simp only[↓reduceIte];exact Cn e (o3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold l8 y3;simp only[ad,↓reduceIte];exact Lh e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
    . unfold l8 y3;simp only[↓reduceIte];exact Lh e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p6 (o3 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d5 pz l :=
     (v8 lanes.length pz m.1).mp (I6 a0 e o m (o3 d) f)
    apply lX (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Mj,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=nA hp a0 e o m d f hg;unfold t6;simp only[y7];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (b9 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def B8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B8 tt rest
def B9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B9 tt rest
lemma kL (e:ℕ) (c:W (ℕ×ℕ)):P5 (B8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[B8],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B8;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*B8 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*B8 e d)/64 =
       B8 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma kM (e:ℕ) (c:W (ℕ×ℕ)):P5 (B9 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[B9],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B9;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*B9 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*B9 e d)/64 =
       B9 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma P1 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e8 M f c w) (h:g.length<=63):g1 g < 64^c.length/\∀ l < c.length,d5 (g1 g) l=i3 g l/\i3 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g1,i3,X2],by simp[i3]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e8 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=o9 m
  have j:=Ch c.length w.c (g1 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d5 (w.c+g1 d) l=d5 w.c l+i3 d l /\
   d5 w.c l+i3 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j2:ℕ:=36
def c9:ℕ:=68719476735
def i0:ℕ:=19023446394
lemma nS:c9=2^j2 - 1:=by decide +kernel
lemma D3 (r:ℕ):c9.testBit r=decide (r < j2):=by rw[nS,aw]
def Mq:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def pM (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def C3:W (W aa):=Mq.map pM
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def M5 (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ l6 (f6 M) (g6 M) (i0&&&M) k 1 (M5 M)
def K1 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t8 e w.tt)&&beq w.hi (t7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B8 w.tt d)&&beq w.b (B9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def M6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t8 e w
 let hi:=t7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B8 w d
 let b:=B9 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w3 xs d else w3 xs (x::d)
lemma X1 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:K1 M d c w=AC):e8 M d c w:=by
 unfold K1 at h;simp only[ag,ce,beq_eq,i4,i1,w9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact kL w.tt c
 . rw[p];exact kM w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h7 (J:W (W aa)) (i:ℕ):ℕ:=y8 (J.map fun w=>w.getD i AB)
lemma mO (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BZ];cases J[r]?<;>simp
lemma y0 (J:W (W aa)) (i r:ℕ):(h7 J i).testBit r=(J.getD r []).getD i AB:=by rw[h7,Dh,mO]
lemma Dn {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Dm {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma mQ {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma mP {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Mg (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BZ];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Dx {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h7 (J.map (fun w=>step w g)) i=h7 J i:=by
 apply au;intro r;rw[y0,y0,Mg];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[mQ (by rw[c _ (Dn h)];exact d)]
 . simp only[h,↓reduceIte];rw[Dm (cs h)]
lemma nC {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h7 J i=0:=by
 apply au;intro r;rw[y0,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Dn h)];exact d)
 . rw[Dm (cs h)];rfl
lemma oA {J:W (W aa)} (hN:J.length=j2) (i r:ℕ) (hr:j2<=r):(h7 J i).testBit r=AB:=by rw[y0,Dm (by omega)];rfl
lemma Mo {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x&&&c9=x:=by apply au;intro r;rw[aq,D3];by_cases h:r < j2<;>simp[h];exact c r (cs h)
lemma Ms {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x|||c9=c9:=by apply au;intro r;rw[ar,D3];by_cases h:r < j2<;>simp[h];exact c r (cs h)
def Dz (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma C1 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j2) (g:Gate) (z:ℕ) (c:∀ r,(r < j2->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j2<=r->z.testBit r=AB)):h7 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[y0,Mg];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=mP (w:=J.getD r []) (g:=g);rw[d _ (Dn h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Mu:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def y6 (gs:W Gate):ℕ:=(gs.filter fun g=>Mu g.op).length
lemma jK (C:Circuit):y6 C.gates=PEqualNP.NotBracket.notCount C:=by unfold y6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma nE {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j2) (av:ac ℕ) (c:∀ i,j4 c9 av (h7 J i)) (g:Gate) (hg:Dz g):∃ z,(j4 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f6 c9 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g6 c9 a))/\h7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=oA o;have s:∀ r,j2<=r->c9.testBit r=AB:=fun r f=>by rw[D3];simp;omega
 have hmk':∀ r,r < j2->c9.testBit r=AC:=fun r f=>by rw[D3];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),C1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),C1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i,inl (c i),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],m i r⟩
  . refine ⟨h7 J i,inl (c i),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],m i r⟩
  . refine ⟨c9^^^h7 J i,?_,C1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i&&&h7 J j,?_,C1 t o _ _ ?_⟩
    . by_cases e:h7 J i&&&h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i&&&h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Mo (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Mo (m i)];exact c i
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h7 J i|||h7 J j,?_,C1 t o _ _ ?_⟩
    . by_cases e:h7 J i|||h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i|||h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Ms (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Ms (m i)] at d;exact absurd rfl d
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c9^^^h7 J i,?_,C1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def Q0 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma nJ (c:W Gate):∀ J,Q0 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[Q0]
 | cons g c d=>intro J;show Q0 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma nK (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Dz g)
  (m:tgt≠0) (l:tgt≠c9) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=j2 ->
   (∀ i,j4 c9 av (h7 J i))->∀ o,h7 (Q0 gs J) o=tgt ->
   l6 (f6 c9) (g6 c9) tgt gs.length (y6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=nE hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j2:=by simp[hN]
  have e:y6 gs<=y6 (g::gs):=by
   unfold y6;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j4 c9 av (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Dx hl g hi];exact d i
    exact inl (F3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j4 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     F3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j4 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:y6 (g::gs)=y6 gs+1:=by
     unfold y6;rw[BL,ite_eq_left (by simp[Mu,j])];simp
    have h:y6 (g::gs) - 1=y6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma oW:C3.length=j2:=by decide +kernel
lemma Mt:∀ w ∈ C3,w.length=12:=by decide +kernel
lemma Lo:i0≠0/\i0≠c9/\i0&&&c9=i0:=by decide +kernel
lemma oD:(AH 12).all (fun i=>let x:=h7 C3 i
 beq x 0||beq x c9||(a5.map (fun u=>land u c9)).contains x)=AC:=by decide +kernel
def W8 (i j w:Nat):Nat:=U0 (CD 2 i) fun pi=>U0 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q8P (i j w:Nat):W8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold W8;rw[Ee,Ee,Y7,Y7];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma lB (i j w k:Nat):(W8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q8P];by_cases e:i=j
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
def m6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>W8 i j (m6 xs w)
def Cy:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Cy xs)
lemma N8 (c:W (Nat×Nat)) (w k:Nat):(m6 c w).testBit k=w.testBit (Cy c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (lB i j _ k).trans (e _)
lemma kY (c:W (Nat×Nat)):Function.Injective (m6 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Cy c).surjective k;simpa only[N8] using congrArg (fun z:Nat=>z.testBit j) d
lemma kX (c:W (Nat×Nat)) (a b:Nat):m6 c (a&&&b)=m6 c a&&&m6 c b:=by apply au;intro j;simp only[N8,aq]
lemma lK (c:W (Nat×Nat)) (a b:Nat):m6 c (a|||b)=m6 c a|||m6 c b:=by apply au;intro j;simp only[N8,ar]
lemma kZ (c:W (Nat×Nat)) (a b:Nat):m6 c (a^^^b)=m6 c a^^^m6 c b:=by apply au;intro j;simp only[N8,ax]
lemma kN (c:W (Nat×Nat)):m6 c 0=0:=by apply au;intro j;simp[N8]
lemma Ku (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):l6 (f6 m) (g6 m) g k nu s->l6 (f6 (m6 i m)) (g6 (m6 i m)) (m6 i g) k nu (s.image (m6 i)):=by
 let f:=m6 i;have t:Function.Injective f:=kY i;have z0:f 0=0:=kN i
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
      . exact bd.mpr (inl (kX i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (lK i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (kZ i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def m4 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (f6 M) (g6 M) (i0&&&M) k 1 (m4 M A)
def D7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D7 xs (am/2) else D7 xs (am/2)
def B (am:ℕ):W ℕ:=D7 a5 am
lemma kQ {M k:ℕ} (h:d0 M k):U M a5 k:=h
lemma Li {M k:ℕ} (h:U M a5 k):d0 M k:=h
lemma nM {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):m4 M A ⊆ m4 M d:=by intro x c;simp only[m4,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Kv {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (I9 d (nM h))
lemma kF {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Kv (fun a d=>bp.mp (bo.mp h a d)) e
lemma W7 (L:W ℕ):∀ (d a:ℕ),a ∈ D7 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[D7] at c
 | cons x xs e =>
  intro d a c;simp only[D7] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma jL (c:ℕ) {M k:ℕ} (h:d0 M k):U M (B c) k :=
 Kv (fun a d=>W7 a5 c a d) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ m4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n0 (f6 M) (g6 M) (i0&&&M) 1 0 zs S
lemma Cb {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=lF g;exact h e S d i (fun _ f=>nomatch f) c
lemma lW (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a4 M s K e) (z:a4 M A K (w::e)):a4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[m4,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def Q4 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v6 M d (AH j2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w3 raw []).map (M6 e f)
def B7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g4 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (K1 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g4 e.length) &&
 beq i (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i5 (M d f g:ℕ):aa :=
 let e:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a9 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g4 d.length) &&
 beq f (m2 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:i5 M c d j=AC) (i:a9 M f g K e=AC):d8 M c d j f g K e=AC:=by unfold d8;unfold i5 at h;unfold a9 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma lQ (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):B7 M c f i g h K e d A=(d8 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (K1 M (v6 M c (AH j2)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Mc:∀ (d c:W ℕ) (y:ℕ),y ∈ w3 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[w3]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[w3,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[w3,ite_eq_right e,f,aF,aF];tauto
lemma lR:∀ (d c:W ℕ),c.Nodup->(w3 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[w3];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[w3,ite_eq_left e];exact f c h
  . rw[w3,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma pK (c d:W (ℕ×ℕ)) (w:ℕ):(M6 c d w).tt=w:=rfl
lemma nF (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (M6 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,pK]
lemma Mk (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(l5 M c d A).map J.tt=w3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 nF _ _ _
lemma nD {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):K1 M c d (M6 c d y)=AC:=by unfold K1 M6;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Mh {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ l5 M c d A):∃ x ∈ A,w=M6 (v6 M c (AH j2)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l5,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Mc _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Cx {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:d8 M c e i f g K d=AC):B7 M c e i f g K d (l5 M c d A) A=AC:=by
 rw[lQ,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Mk];exact lR _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Mh l;exact nD (by rw[i4,i4,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((l5 M c d A).map J.tt).contains (land x M))=AC
   rw[Mk];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Mc _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Mh l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma H {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=nN d c
lemma jQ {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e :=
 fun f=>h (O5 f c (le_refl 1))
lemma kP {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma jC {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a4 M A K d:=by intro zs S e f _ c;exact h (I9 (O5 (Kq (o3 c)) e (le_refl 1)) f)
lemma Mb {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:B7 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>Q4 M k0 l&&A5 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset):a4 M A K k0:=by
 unfold B7 at h2
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v6 M c (AH j2)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Da M c (AH j2)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i0&&&p.1:=by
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
  X1 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[m4,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o3 hpor'
 have h3:l.length<=K+1:=by
  have:=p6 htr';rw[bv b0,bx] at this;omega
 have t2:=V3 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=P1 i (by omega)
 have b1:=n1 d.length (m2 K d) (g1 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p4 (fun M'=>m4 M' A) d K 1 (o - g1 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,m4 (d.getD f (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bw.mp hw).1;obtain ⟨u,b2,p2⟩:=ay.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bi,bj M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have g9:(o - g1 l)&&&m=m:=by
  rw[l2];exact I6 (avM_fn:=fun M'=>m4 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=N9 v i htr';rw[hl,y5] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < j2
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D3] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     have w0:∃ b < j2,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply au;intro b;by_cases h4:b < j2
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D3] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Cq,P0,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:A5 k1 m o K l=AC:=by
  unfold A5;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨h3,g9⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact N9 v i htr'
    . simp only[ah];exact I4 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ci v b0 i htr' t h
    . rfl
 have k2:Q4 M k0 l=AC:=by
  simp only[Q4,bo,i4,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>Q4 M k0 l&&A5 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma jX {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:B7 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:A5 e1 m g K e=AC->!l8 M c b1 e1 m K AC 0 (sub g (g1 e)) e=AC):a4 M A K A:=by
 unfold B7 at h4
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g9:c≠M:=fun he=>by simp[he] at m1
 let r:=v6 M c (AH j2)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Da M c (AH j2)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i0&&&p.1:=by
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
 have j:∀ w ∈ e,e8 M r d w:=fun w hw=>X1 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[m4,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n0 (f6 M) (g6 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o3 hpor'
 have k0:e.length<=K+1:=by
  have:=p6 htr';rw[bv k,bx] at this;omega
 have r1:=V3 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=P1 j (by omega)
 have b0:=n1 d.length (m2 K d) (g1 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p4 (fun v2=>m4 v2 A) d K 1 (g - g1 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,m4 (d.getD i (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bi,bj M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g1 e)&&&m=m:=by
  rw[d1];exact I6 (avM_fn:=fun v2=>m4 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=N9 o j htr';rw[hl,y5] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D3] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < j2,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply g9;apply au;intro b;by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D3] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Cq,P0,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:A5 e1 m g K e=AC:=by
  unfold A5;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact N9 o j htr'
    . simp only[ah];exact I4 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Ci o k j htr' y h
    . rfl
 have h1:=Ll (avM_fn:=fun v2=>m4 v2 A) t2 g9 o t K AC 0
  (g - g1 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !l8 M c b1 e1 m K AC 0 (g - g1 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma z4 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g1 (l5 M c d A)),l5 M c d A⟩]:W g7).all (fun s=>!l8 M c e i f K AC s.ls s.pz s.ws)=AC):a4 M A K A :=
 jX (Cx j) l (fun _=>by simpa using h)
lemma kA {K m:ℕ} (d:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (h:a4 c9 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n0 (f6 c9) (g6 c9) i0 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have f:=bo.mp d x (W7 a5 m x e);simpa[ag,i4,and_assoc] using f
 have j:i0&&&c9=i0:=Lo.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma c5 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=kF h d
lemma a8 (c:ℕ) {M k:ℕ} (h:d0 M k):U M (B c) k:=jL c h
lemma Kc {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e:=jQ c h
lemma b7 {M k:ℕ} (h:d0 M k):U M a5 k:=h
lemma d6 {M k:ℕ} (h:U M a5 k):d0 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a4 M d K c) (f:a4 M A K (w::c)):a4 M A K c:=lW w e g f
lemma c0 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d:=kP e h
lemma o8 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a4 M A K c:=jC c h
lemma i6 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=Cb h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def Y4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Kk {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Y4 M A<->x ∈ m4 M A:=by
 simp only[Y4,m4,bw,ay,be,az,
  ag,ce,i4]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m6 xs M) M'&&beq (m6 xs (land i0 M)) (land i0 M')&&(Y4 M A).all (fun x=>(Y4 M' A').contains (m6 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=AC) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,i4,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Ku e M (i0&&&M) k 1 (m4 M A) l;rw[o,m] at hb';apply h;apply I9 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Kk.mp (d x (Kk.mpr j))
lemma Cu:∀ (c:W ℕ) (m:ℕ),c.Nodup->(D7 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold D7
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (W7 c (m/2) x d),Cu c (m/2) e.2⟩
  . exact Cu c (m/2) e.2
def h9 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c9) M_sub&&!beq (land i0 M_sub) 0&&!beq (land i0 M_sub) M_sub&&ble K ((A.filter (fun u=>h5 M_sub u)).length+K_sub)
lemma i7 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (c3:a5.Nodup) (c:h9 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):a4 c9 (B m) K (B m):=by
 unfold h9 at c;simp only[ag,ce,beq_eq,ble_eq,i4] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i0&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i0&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i0&&&c9=i0:=Lo.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bo.mp s x (W7 a5 m x hx);simpa[ag,i4,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[m4,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o3 l
 have g:∀ t ∈ (B m).toFinset,j4 M_sub (m4 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Kl j c2 c1 zs 1 (B m).toFinset (m4 M_sub (B m)) b2 g;have v:(B m).Nodup:=Cu a5 m c3
 have f:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)) =
   ((B m).filter (fun w=>h5 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)).card =
   ((B m).filter (fun w=>h5 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (O5 d1 d (le_refl 1))
def J3 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g7) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (l4 e l) (beq len K))
       (beq (b9 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g7)
       (AA (motive:=fun _=>W g7) []
        (J3 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g7) []
       (U0 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g7) []
         (U0 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g7) []
           (J3 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=J3 h e K g M d (K2 AC d) 0 f 0 []
lemma nB (d c:W J):g1 (d++c)=g1 d+g1 c:=by
 induction d with
 | nil=>simp[g1]
 | cons w e ih=>change w.c+g1 (e++c)=(w.c+g1 e)+g1 c;omega
lemma Cc {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e8 M c e w) (r:ℕ) (j:c.length<=r):(b9 d g).testBit r=AB:=by
 rw[m9];simp only[BG];intro w h;have i:=Mm (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Kt {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e8 M c e w) (h:b9 AB g=2^c.length - 1):b9 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m9,bt] at o;obtain ⟨w,j,d⟩:=o;rw[m9,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Cc f r i,aw];simp[l]
lemma Kh {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e8 M c d w) (g:∀ w ∈ f,e8 M c d w) (e:b9 AC (l++p)=2^c.length - 1):lor (b9 AC l) (b9 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((b9 AC l)|||(b9 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,B4,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[m9,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(b9 AC f).testBit r=AC:=by
      rw[m9,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Cc h r j,Cc g r j,aw];simp[q]
lemma kJ {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e8 M l c w) (s:∀ w ∈ q,e8 M l c w) (v:(p++q).length<=K+1) (hg:(m2 K c - g1 (p++q))&&&g4 c.length=g4 c.length):(m2 K c - g1 p)&&&g4 c.length=g4 c.length:=by
 have y:=V3 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e8 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=P1 o (by omega);have i:=P1 m (by simp at v;omega)
 have h:=n1 c.length (m2 K c) (g1 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n1 c.length (m2 K c) (g1 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[v8 c.length _ h.1] at hg;rw[v8 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i3 p e<=i3 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i3]
  | cons w ws ih=>simp only[cd,i3];exact Nat.add_le_add_left ih _
 omega
lemma Ki {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e8 M d lanes w)->Q4 M c3 (c.reverse++l2)=AC->A5 (2^d.length - 1) (g4 lanes.length) (m2 K lanes) K (c.reverse++l2)=AC->(⟨0,m2 K lanes - g1 (c.reverse++l2),c.reverse++l2⟩:g7) ∈ J3 (2^d.length - 1) (g4 lanes.length) K c3 M s (K2 AC s) c.length (m2 K lanes - g1 c.reverse) (b9 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold A5 at v;simp only[ag,ce,ble_eq,beq_eq,i4] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:b9 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kt t l
  unfold J3
  have h0:(!c.isEmpty&&beq (b9 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (b9 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[i9];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m2 K lanes - g1 c.reverse,c.reverse⟩:g7) ∈
   AA (motive:=fun _=>W g7) [] [⟨0,m2 K lanes - g1 c.reverse,c.reverse⟩]
    (AA
     (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (b9 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e8 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e8 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e8 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e8 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold A5 at h;simp only[ag,ce,ble_eq,beq_eq,i4] at h
  have m:b9 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kt k1 l
  rw[mZ AC (w::s)];unfold J3;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (b9 AC c.reverse) (b9 AC s)=2^d.length - 1 :=
    Kh hsub' g i m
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
   have y:ble (succ c.length) (K+1)=AC:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,bc] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:g1 (w::c).reverse=g1 c.reverse+w.c:=by
    rw[ba,nB];change g1 c.reverse+(w.c+0)=_;omega
   have e2:sub (m2 K lanes - g1 c.reverse) w.c =
     m2 K lanes - g1 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e8 M d lanes x:=fun x hx=>by
    rw[ba,bk,BX] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e8 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m2 K lanes - g1 (w::c).reverse)&&&g4 lanes.length =
     g4 lanes.length:=by
    apply kJ o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (b9 AC c.reverse) w.s1=b9 AC (w::c).reverse:=by
    rw[ba,B4];change (b9 AC c.reverse)|||w.s1=(b9 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (b9 AC (w::c).reverse) (b9 AC s)=2^d.length - 1:=by
    apply Kh hsub' o i;rw[q];exact m
   simp only[y,i9,↓reduceIte,Ee,e2,i4,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e8 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma lL {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:B7 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(u4 c2 j f K k2 M m).all (fun s=>!l8 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a4 M A K k2:=by
 have m1:=b2;unfold B7 at b2
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v6 M d (AH j2)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Da M d (AH j2)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i0&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e8 M a1 c w:=fun w hw=>X1 (x w hw);apply Mb m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g1 l,l⟩:g7) ∈ u4 c2 j f K k2 M m:=by
  unfold u4;rw[d3,r,t]
  have h1:=Ki p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g1,b9] using h1
 have c3:∀ w ∈ l,e8 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o3 d2
 have p1:l.length<=K+1:=by
  have:=p6 htr';rw[bv e1,bx] at this;omega
 have o0:=V3 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=P1 c3 (by omega)
 have z:=n1 c.length (m2 K c) (g1 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p4 (fun t2=>m4 t2 A) c K 1 (f - g1 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g9:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,m4 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g9.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ll (avM_fn:=fun t2=>m4 t2 A) s0 r2 h3 o K AC 0
  (f - g1 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g1 l,l⟩ c1;change !l8 M d a2 c2 j K AC 0 (f - g1 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b6 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:d8 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u4 i e g K j M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):a4 M A K j :=
 lL (Cx l) m h
lemma d9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u4 i e g K [] M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 Cb (b6 j l h)
lemma n2 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:d8 M c f i e g K d=AC) (m:∀ p ∈ d,d0 p.1 (p.2 - 1)) (h:(u4 i e g K [] M (l5 M c d a5)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):d0 M K :=
 Li (d9 j (fun p l=>kQ (m p l)) h)
abbrev u5 (cell target ngoal m60 guard k:ℕ) (s:g7):aa :=
 !l8 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev P9 (cell target ngoal m60 guard k:ℕ) (q:aa×g7):aa :=
 !l8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (u4 M60 GD BI K req M (l5 M T L A)).all (u5 M T NG M60 GD K)
lemma mW {K v t:ℕ} {g:W ℕ} (b0:d8 c9 i0 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (a2:(u4 v 0 0 K [] c9 (l5 c9 i0 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a4 c9 (B m) K (B m)):d0 c9 K:=by
 have c:=Cx (A:=a5) b0;have a0:=c;unfold B7 at c
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v6 c9 i0 (AH j2)
 have i:∀ w ∈ l5 c9 i0 [] a5,e8 c9 r [] w :=
  fun w hw=>X1 (k w hw)
 apply Li;apply Cb;apply Mb a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (l5 c9 i0 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g1 l,l⟩:g7) ∈
   u4 v 0 0 K [] c9 (l5 c9 i0 [] a5):=by
  unfold u4
  have h1:=Ki (lanes:=[]) b1 (fun _ h=>by cases h)
   (l5 c9 i0 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g4,m2] using z)
  rw[q];simpa[g1,b9,g4,m2] using h1
 have h:=bo.mp a2 ⟨0,0 - g1 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact kA y (a1 m hm) zs hz hp


-- Extension-Lifting (vtM/vgVpM/vgVm/vgVn) bridge adapted for OPT7-slim
-- Adapted from V_meta_124776__k15.lean (PR #180024, Apache-2.0)

def vgVQ (Q M : ℕ) (A : W ℕ) (k : ℕ) : Prop :=
  ¬ l6 (f6 M) (g6 M) (Q &&& M) k 1 (m4 M A)

def vgUQ (Q M : ℕ) (A : W ℕ) (K : ℕ) (d : W ℕ) : Prop :=
  ∀ (zs : W ℕ) (S : ac ℕ), zs.length <= K -> S ⊆ m4 M A -> (∀ r ∈ d, r &&& M ∈ S) ->
    ¬ n0 (f6 M) (g6 M) (Q &&& M) 1 0 zs S

lemma vgDq {Q M K : ℕ} {A : W ℕ} (h : vgUQ Q M A K []) : vgVQ Q M A K := by
  intro hb; obtain ⟨zs, e, S, hS, d⟩ := lF hb; exact h zs S e hS (fun _ hr => nomatch hr) d

def vgXQ (Q M d h k i j K : ℕ) (e : W (ℕ × ℕ)) (f : W J) (A : W ℕ) : aa :=
  let g := v6 M d (AH j2)
  beq (land M c9) M &&
  beq d (land Q M) && !beq d 0 && !beq d M &&
  beq h (xor M d) &&
  beq k (2^g.length - 1) &&
  beq i (g4 e.length) &&
  beq j (m2 K e) &&
  ble K 15 &&
  e.all (fun p => beq (land p.1 M) p.1 &&
    !beq (land Q p.1) 0 && !beq (land Q p.1) p.1 &&
    ble 1 p.2 && ble p.2 (16 + K)) &&
  decide (f.map J.tt).Nodup &&
  f.all (K1 M g e) &&
  A.all (fun x => let y := land x M; beq y 0 || beq y M || (f.map J.tt).contains y) &&
  f.all (fun w => (A.map (fun x => land x M)).contains w.tt)

def vgVax (Q M d g j h i K : ℕ) (e : W (ℕ × ℕ)) : aa :=
  let f := v6 M d (AH j2)
  beq (land M c9) M &&
  beq d (land Q M) && !beq d 0 && !beq d M &&
  beq g (xor M d) &&
  beq j (2^f.length - 1) &&
  beq h (g4 e.length) &&
  beq i (m2 K e) &&
  ble K 15 &&
  e.all (fun p => beq (land p.1 M) p.1 &&
    !beq (land Q p.1) 0 && !beq (land Q p.1) p.1 &&
    ble 1 p.2 && ble p.2 (16 + K))

lemma vgCombineQ {Q : ℕ} (M d g j h i K : ℕ) (f : W (ℕ × ℕ)) (e : W J) (A : W ℕ) :
    vgXQ Q M d g j h i K f e A =
      (vgVax Q M d g j h i K f &&
       decide (e.map J.tt).Nodup &&
       e.all (K1 M (v6 M d (AH j2)) f) &&
       A.all (fun x => let y := land x M; beq y 0 || beq y M || (e.map J.tt).contains y) &&
       e.all (fun w => (A.map (fun x => land x M)).contains w.tt)) := rfl

lemma vgVbi {Q M d f j g i K : ℕ} {e : W (ℕ × ℕ)} {A : W ℕ}
    (h : vgVax Q M d f j g i K e = AC) :
    vgXQ Q M d f j g i K e (l5 M d e A) A = AC := by
  rw [vgCombineQ, h, aj]; simp only [ag, decide_eq_true_eq, bo]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  . rw [Mk]; exact lR _ _ List.nodup_nil
  . intro w hw; obtain ⟨x, _, rfl, h0, h1⟩ := Mh hw; exact nD (by rw [i4, i4, bi, cg]) h0 h1
  . intro x hx
    show (beq (land x M) 0 || beq (land x M) M ||
      ((l5 M d e A).map J.tt).contains (land x M)) = AC
    rw [Mk]; cases h0 : beq (land x M) 0
    . cases h1 : beq (land x M) M
      . simp only [an]; apply bp.mpr; apply (Mc _ _ _).mpr; left
        simp only [bw, ay, ag, ce]; exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      . simp
    . simp
  . intro w hw; obtain ⟨x, hx, rfl, _, _⟩ := Mh hw; exact bp.mpr (ay.mpr ⟨x, hx, rfl⟩)

lemma vgFilterQ {Q M c p0 k1 m o K : ℕ} {d : W (ℕ × ℕ)} {z : W J} {A k0 : W ℕ}
    (h2 : vgXQ Q M c p0 k1 m o K d z A = AC)
    (hL : ∀ p ∈ d, vgVQ Q p.1 A (p.2 - 1))
    (m1 : ∀ l ∈ z.sublists.filter (fun l => Q4 M k0 l && A5 k1 m o K l),
      ∀ zs : W ℕ, zs.length <= K -> ¬ n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset) :
    vgUQ Q M A K k0 := by
  unfold vgXQ at h2
  simp only [ag, ce, beq_eq, ble_eq, i4, w9, decide_eq_true_eq, bo, ae, bp] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3, j⟩, r1⟩, r0⟩, x1⟩, o1⟩, l2⟩, l3⟩, hK15⟩, d1⟩,
    zc⟩, zb⟩, c1⟩, za⟩ := h2
  have z1 : c ≠ 0 := fun he => by simp [he] at r1
  have z0 : c ≠ M := fun he => by simp [he] at r0
  let g := v6 M c (AH j2)
  have v : ∀ pq ∈ g, M.testBit pq.1 = AC /\ c.testBit pq.1 = AC /\
      M.testBit pq.2 = AC /\ c.testBit pq.2 = AB := Da M c (AH j2)
  have a1 : ∀ p ∈ d, p.1 &&& M = p.1 /\ c &&& p.1 ≠ 0 /\ c &&& p.1 ≠ p.1 /\
      1 <= p.2 /\ ¬ l6 (f6 p.1) (g6 p.1) (c &&& p.1) (p.2 - 1) 1 (m4 p.1 A) := by
    intro p hp; obtain ⟨⟨⟨⟨c2, u2⟩, u1⟩, s0⟩, _⟩ := d1 p hp
    have a2 : c &&& p.1 = Q &&& p.1 := by rw [j, bi, bj M p.1, c2]
    refine ⟨c2, ?_, ?_, s0, ?_⟩
    . rw [a2]; intro he; simp [he] at u2
    . rw [a2]; intro he; simp [he] at u1
    . rw [a2]; exact hL p hp
  have y : ∀ p ∈ d, 1 <= p.2 /\ p.2 <= 16 + K := fun p hp => ⟨(d1 p hp).1.2, (d1 p hp).2⟩
  intro zs S t m0 u3 o0; rw [<- j] at o0
  let l := z.filter (fun w => decide (w.tt ∈ S))
  have l0 : l ∈ z.sublists := List.mem_sublists.mpr List.filter_sublist
  have b0 : (l.map J.tt).Nodup := zc.sublist (List.Sublist.map J.tt List.filter_sublist)
  have i : ∀ w ∈ l, e8 M g d w := fun w hw => X1 (zb w (bw.mp hw).1)
  have e4 : (l.map J.tt).toFinset = S := by
    ext x; simp only [l, az, ay, bw, decide_eq_true_eq]; constructor
    . rintro ⟨w, ⟨_, y1⟩, rfl⟩; exact y1
    . intro t3; have d2 := m0 t3; simp only [m4, be, az, ay] at d2
      rcases d2 with ⟨⟨u, b2, rfl⟩, x3, x2⟩; rcases c1 u b2 with (h0 | h1) | s
      . exact absurd h0 x3
      . exact absurd h1 x2
      . obtain ⟨w, p1, d3⟩ := ay.mp s; exact ⟨w, ⟨p1, d3.symm ▸ t3⟩, d3⟩
  have hpor' : n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset := e4 ▸ o0
  have htr' := o3 hpor'
  have h3 : l.length <= K + 1 := by have := p6 htr'; rw [bv b0, bx] at this; omega
  have t2 := V3 K d (by omega) (fun p hp => ⟨(y p hp).1, by have := (y p hp).2; omega⟩)
  have e2 := P1 i (by omega)
  have b1 := n1 d.length (m2 K d) (g1 l) t2.1 e2.1 (fun f e => by
    have s : d.getD f (0, 0) ∈ d := by rw [cq, cr e]; exact bz e
    have := y _ s; rw [t2.2 f e, (e2.2 f e).1]; have := (e2.2 f e).2; omega)
  have l1 : p4 (fun M' => m4 M' A) d K 1 (o - g1 l) l := by
    rw [l3]; refine ⟨b1.1, fun f e => ?_⟩
    have s : d.getD f (0, 0) ∈ d := by rw [cq, cr e]; exact bz e
    have zj := a1 _ s; have hlb := y _ s; rw [b1.2 f e, t2.2 f e, (e2.2 f e).1]
    have hsl := (e2.2 f e).2
    refine ⟨by omega, 0, 0, m4 (d.getD f (0, 0)).1 A, by omega, cy _, ?_, by omega⟩
    intro w hw; have e1 : w ∈ z := (bw.mp hw).1; obtain ⟨u, b2, p2⟩ := ay.mp (za w e1)
    have x4 : w.tt &&& (d.getD f (0, 0)).1 = u &&& (d.getD f (0, 0)).1 := by
      rw [<- p2, bi, bj M _, zj.1]
    rw [x4]; by_cases h0 : u &&& (d.getD f (0, 0)).1 = 0
    . exact inl h0
    . by_cases h1 : u &&& (d.getD f (0, 0)).1 = (d.getD f (0, 0)).1
      . exact inr (inl h1)
      . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u, b2, rfl⟩), h0, h1⟩))
  have g9 : (o - g1 l) &&& m = m := by
    rw [l2]; exact I6 (avM_fn := fun M' => m4 M' A) a1 b0 i l1 htr' t
  have zi : l.isEmpty = AB := by
    cases hl : l
    . exfalso; have h1 := N9 v i htr'; rw [hl, y5] at h1
      have k3 : 0 < g.length := by
        have v2 : ∃ b < j2, M.testBit b = AC /\ c.testBit b = AC := by
          by_contra k; push Not at k; apply z1; apply au; intro b; rw [cj]; by_cases h4 : b < j2
          . by_cases a0 : M.testBit b = AC
            . exact cz.mpr (k b h4 a0)
            . have s1 : M.testBit b = AB := cz.mpr a0; rw [j, aq, s1, bm]
          . have a0 : M.testBit b = AB := by
              have := congrArg (fun n => n.testBit b) c3; rw [aq, D3] at this; simp [h4] at this; exact this
            rw [j, aq, a0, bm]
        have w0 : ∃ b < j2, M.testBit b = AC /\ c.testBit b = AB := by
          by_contra k; push Not at k; apply z0; apply au; intro b; by_cases h4 : b < j2
          . by_cases a0 : M.testBit b = AC
            . have y2 : c.testBit b = AC := by
                cases h : c.testBit b
                . exact absurd h (k b h4 a0)
                . rfl
              rw [y2, a0]
            . have s1 : M.testBit b = AB := cz.mpr a0; rw [j, aq, s1, bm]
          . have a0 : M.testBit b = AB := by
              have := congrArg (fun n => n.testBit b) c3; rw [aq, D3] at this; simp [h4] at this; exact this
            rw [j, aq, a0, bm]
        obtain ⟨p, s0, zg, zf⟩ := v2; obtain ⟨q, ze, zd, z2⟩ := w0
        have s : (p, q) ∈ g := by
          simp only [g, Cq, P0, BK, ay, bw, List.mem_range, ag, ce]
          exact ⟨p, ⟨s0, zg, zf⟩, q, ⟨ze, zd, z2⟩, rfl⟩
        exact List.length_pos_of_mem s
      have hpow : 1 < 2^g.length := Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide); omega
    . rfl
  have zh : A5 k1 m o K l = AC := by
    unfold A5; simp only [zi, ai, aj, ag, ble_eq, beq_eq, i4]; refine ⟨⟨⟨h3, g9⟩, ?_⟩, ?_⟩
    . rw [o1]; cases w1 : beq l.length (K + 1)
      . simp only [ai]; exact N9 v i htr'
      . simp only [ah]; exact I4 v b0 i htr' t (beq_eq.mp w1)
    . split_ifs with h
      . rw [o1]; exact Ci v b0 i htr' t h
      . rfl
  have k2 : Q4 M k0 l = AC := by
    simp only [Q4, bo, i4, bp]; intro r hr; have v1 := u3 r hr; rw [<- e4] at v1; exact az.mp v1
  exact m1 l (bw.mpr ⟨l0, by simp [k2, zh]⟩) zs t hpor'

lemma vgNormalizeQ {Q M d a2 c2 j f K : ℕ} {c : W (ℕ × ℕ)} {m : W J} {A k2 : W ℕ}
    (b2 : vgXQ Q M d a2 c2 j f K c m A = AC)
    (hL : ∀ p ∈ c, vgVQ Q p.1 A (p.2 - 1))
    (k1 : (u4 c2 j f K k2 M m).all (fun s => !l8 M d a2 c2 j K AC s.ls s.pz s.ws) = AC) :
    vgUQ Q M A K k2 := by
  have m1 := b2; unfold vgXQ at b2
  simp only [ag, ce, beq_eq, ble_eq, i4, w9, decide_eq_true_eq, bo, ae, bp] at b2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0, l1⟩, l3⟩, l2⟩, h4⟩, d3⟩, r⟩, t⟩, p2⟩, v⟩,
    k⟩, x⟩, hcov_inpw⟩, n⟩ := b2
  have s0 : d ≠ 0 := fun he => by simp [he] at l3
  have r2 : d ≠ M := fun he => by simp [he] at l2
  let a1 := v6 M d (AH j2)
  have h3 : ∀ pq ∈ a1, M.testBit pq.1 = AC /\ d.testBit pq.1 = AC /\
      M.testBit pq.2 = AC /\ d.testBit pq.2 = AB := Da M d (AH j2)
  have o : ∀ p ∈ c, p.1 &&& M = p.1 /\ d &&& p.1 ≠ 0 /\ d &&& p.1 ≠ p.1 /\
      1 <= p.2 /\ ¬ l6 (f6 p.1) (g6 p.1) (d &&& p.1) (p.2 - 1) 1 (m4 p.1 A) := by
    intro p hp; obtain ⟨⟨⟨⟨b0, p0⟩, o1⟩, s1⟩, _⟩ := v p hp
    have q : d &&& p.1 = Q &&& p.1 := by rw [l1, bi, bj M p.1, b0]
    refine ⟨b0, ?_, ?_, s1, ?_⟩
    . rw [q]; intro he; simp [he] at p0
    . rw [q]; intro he; simp [he] at o1
    . rw [q]; exact hL p hp
  have h : ∀ p ∈ c, 1 <= p.2 /\ p.2 <= 16 + K := fun p hp => ⟨(v p hp).1.2, (v p hp).2⟩
  have y : ∀ w ∈ m, e8 M a1 c w := fun w hw => X1 (x w hw)
  apply vgFilterQ m1 hL; intro l hl zs e3 d2
  obtain ⟨a0, e2⟩ := bw.mp hl; have i : l.Sublist m := List.mem_sublists.mp a0
  obtain ⟨e4, m0⟩ := ag _ _ ▸ e2
  have c1 : (⟨0, f - g1 l, l⟩ : g7) ∈ u4 c2 j f K k2 M m := by
    unfold u4; rw [d3, r, t]
    have h1 := Ki p2 h m [] l i (by simpa using k) (by simpa using y)
      (by simpa using e4) (by simpa [d3, r, t] using m0)
    simpa [g1, b9] using h1
  have c3 : ∀ w ∈ l, e8 M a1 c w := fun w hw => y w (i.subset hw)
  have e1 : (l.map J.tt).Nodup := k.sublist (i.map J.tt)
  have htr' := o3 d2
  have p1 : l.length <= K + 1 := by have := p6 htr'; rw [bv e1, bx] at this; omega
  have o0 := V3 K c (by omega) (fun p hp => ⟨(h p hp).1, by have := (h p hp).2; omega⟩)
  have d1 := P1 c3 (by omega)
  have z := n1 c.length (m2 K c) (g1 l) o0.1 d1.1 (fun g e => by
    have b1 : c.getD g (0, 0) ∈ c := by rw [cq, cr e]; exact bz e
    have := h _ b1; rw [o0.2 g e, (d1.2 g e).1]; have := (d1.2 g e).2; omega)
  have k0 : p4 (fun t2 => m4 t2 A) c K 1 (f - g1 l) l := by
    rw [t]; refine ⟨z.1, fun g e => ?_⟩
    have b1 : c.getD g (0, 0) ∈ c := by rw [cq, cr e]; exact bz e
    have g9 := o _ b1; have hlb := h _ b1; rw [z.2 g e, o0.2 g e, (d1.2 g e).1]
    have hsl := (d1.2 g e).2
    refine ⟨by omega, 0, 0, m4 (c.getD g (0, 0)).1 A, by omega, cy _, ?_, by omega⟩
    intro w hw; obtain ⟨u, k3, l0⟩ := ay.mp (n w (i.subset hw))
    have r1 : w.tt &&& (c.getD g (0, 0)).1 = u &&& (c.getD g (0, 0)).1 := by
      rw [<- l0, bi, bj M _, g9.1]
    rw [r1]; by_cases h0 : u &&& (c.getD g (0, 0)).1 = 0
    . exact inl h0
    . by_cases h1 : u &&& (c.getD g (0, 0)).1 = (c.getD g (0, 0)).1
      . exact inr (inl h1)
      . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u, k3, rfl⟩), h0, h1⟩))
  have h1 := Ll (avM_fn := fun t2 => m4 t2 A) s0 r2 h3 o K AC 0 (f - g1 l) zs l e1 c3 k0 d2 e3
  rw [<- h4, <- d3, <- r] at h1
  have h2 := bo.mp k1 ⟨0, f - g1 l, l⟩ c1
  change !l8 M d a2 c2 j K AC 0 (f - g1 l) l = AC at h2
  rw [h1] at h2; exact Bool.noConfusion h2

abbrev vgBj (M T : ℕ) := 2^(v6 M T (AH j2)).length - 1

theorem vgVn {M T K : ℕ} {A : W ℕ} (lanes : W (ℕ × ℕ))
    (data : vgVax T M T (M ^^^ T) (vgBj M T) (g4 lanes.length) (m2 K lanes) K lanes = AC)
    (deps : ∀ p ∈ lanes, vgVQ T p.1 A (p.2 - 1))
    (check : (u4 (vgBj M T) (g4 lanes.length) (m2 K lanes) K [] M (l5 M T lanes A)).all
      (fun s => !l8 M T (M ^^^ T) (vgBj M T) (g4 lanes.length) K AC s.ls s.pz s.ws) = AC) :
    vgVQ T M A K :=
  vgDq (vgNormalizeQ (vgVbi data) deps check)

def vgVb0 : ℕ → ℕ → W (ℕ × ℕ)
| 0, _ => []
| n + 1, p =>
  let d := p % 4096
  if d == 0 then [] else ((d - 1) / 64, (d - 1) % 64) :: vgVb0 n (p / 4096)

def vgVdr (code M M' T T' : ℕ) (A A' : W ℕ) : aa :=
  let f := m6 (vgVb0 64 code)
  f M == M' && f (T &&& M) == (T' &&& M') &&
    (Y4 M A).all (fun w => (Y4 M' A').contains (f w))

lemma vgVm (code : ℕ) {M M' T T' k : ℕ} {A A' : W ℕ}
    (h : vgVQ T' M' A' k) (ok : vgVdr code M M' T T' A A' = AC) :
    vgVQ T M A k := by
  unfold vgVdr at ok; dsimp only at ok
  simp only [ag, beq_iff_eq, bo, bp] at ok
  obtain ⟨⟨hm, ht⟩, cov⟩ := ok
  intro b
  have on := Ku (vgVb0 64 code) M (T &&& M) k 1 (m4 M A) b
  rw [hm, ht] at on
  apply h; apply I9 on
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Kk.mp (cov x (Kk.mpr hx))

lemma vgGateLift {M E z : ℕ} {A : ac ℕ}
    (sub : M &&& E = M) (b : aa)
    (h : Mw (f6 M) (g6 M) b A z) (f : ℕ → ℕ)
    (agree : ∀ x ∈ A, f x &&& M = x) :
    ∃ w, w &&& M = z ∧ Mw (f6 E) (g6 E) b (A.image f) w := by
  have nonflat (w : ℕ) (hw : w &&& M = z) (hz : z ≠ 0 ∧ z ≠ M) : w ≠ 0 ∧ w ≠ E := by
    constructor
    · rintro rfl; simp at hw; exact hz.1 hw.symm
    · rintro rfl; rw [Nat.and_comm, sub] at hw; exact hz.2 hw.symm
  cases b with
  | false =>
    obtain ⟨x, y, hne, rfl, hxy⟩ := h
    have hfx := agree x (by simp)
    have hfy := agree y (by simp)
    have ne : f x ≠ f y := by intro eq; rw [eq, hfy] at hfx; exact hne hfx.symm
    have hp := Finset.mem_filter.mp hxy
    rcases Finset.mem_insert.mp hp.1 with h0 | h1
    · have eq : (f x &&& f y) &&& M = z := by rw [D2, hfx, hfy, h0]
      exact ⟨_, eq, f x, f y, ne, by simp, Finset.mem_filter.mpr ⟨by simp, nonflat _ eq hp.2⟩⟩
    · have eq : (f x ||| f y) &&& M = z := by rw [F9, hfx, hfy, Finset.mem_singleton.mp h1]
      exact ⟨_, eq, f x, f y, ne, by simp, Finset.mem_filter.mpr ⟨by simp, nonflat _ eq hp.2⟩⟩
  | true =>
    obtain ⟨x, rfl, hx⟩ := h
    have hz := Finset.mem_filter.mp hx
    have eq : (E ^^^ f x) &&& M = z := by rw [O4 sub, agree x (by simp), Finset.mem_singleton.mp hz.1]
    exact ⟨_, eq, f x, by simp, Finset.mem_filter.mpr ⟨by simp, nonflat _ eq hz.2⟩⟩

lemma vgVbr {M E z : ℕ} {S S' : ac ℕ} {b : aa}
    (sub : M &&& E = M) (h : t4 (f6 M) (g6 M) b S z S')
    (f : ℕ → ℕ) (agree : ∀ x ∈ S, f x &&& M = x) :
    ∃ (w : ℕ) (g : ℕ → ℕ), (∀ x ∈ S', g x &&& M = x) ∧
      t4 (f6 E) (g6 E) b (S.image f) w (S'.image g) := by
  obtain ⟨a, r, hg, fresh, eq, rfl⟩ := h
  have ra : r ⊆ S := by rw [eq]; exact Finset.subset_union_right
  obtain ⟨w, split, hw⟩ := vgGateLift sub b hg f (fun x hx => agree x (eq ▸ Finset.mem_union_left _ hx))
  have hn : w ∉ S.image f := by
    intro h; obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have old := agree x hx; rw [he, split] at old; exact fresh (old.symm ▸ hx)
  let g := fun x => if x = z then w else f x
  have gz : g z = w := by simp [g]
  have gr : ∀ x ∈ r, g x = f x := fun x hx => by
    have ne : x ≠ z := fun h => fresh (h ▸ ra hx); simp [g, ne]
  refine ⟨w, g, ?_, a.image f, r.image f, hw, hn, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · rw [gz, split]
    · rw [gr _ old, agree _ (ra old)]
  · rw [eq, Finset.image_union]
  · rw [Finset.image_insert, gz, Finset.image_congr gr]

lemma vgLiftTrace {M E target : ℕ} (sub : M &&& E = M) (zs : W ℕ) :
    ∀ nu (S : ac ℕ) (f : ℕ → ℕ),
      j1 (f6 M) (g6 M) target nu zs S →
      (∀ x ∈ S, f x &&& M = x) →
      ∃ y vs, y &&& M = target ∧ vs.length = zs.length ∧ j1 (f6 E) (g6 E) y nu vs (S.image f) := by
  induction zs with
  | nil =>
    intro nu S f tr ok; change S = {target} at tr; subst S
    exact ⟨f target, [], ok target (by simp), rfl, by simp [j1]⟩
  | cons z zs ih =>
    intro nu S f tr ok
    obtain ⟨S', hb | ⟨hn, hu, rest⟩⟩ := tr
    · obtain ⟨w, g, agree, step⟩ := vgVbr sub hb.1 f ok
      obtain ⟨y, vs, hy, hlen, out⟩ := ih nu S' g hb.2 agree
      exact ⟨y, w :: vs, hy, by simp [hlen], S'.image g, Or.inl ⟨step, out⟩⟩
    · obtain ⟨w, g, agree, step⟩ := vgVbr sub hu f ok
      obtain ⟨y, vs, hy, hlen, out⟩ := ih (nu - 1) S' g rest agree
      exact ⟨y, w :: vs, hy, by simp [hlen], S'.image g, Or.inr ⟨hn, step, out⟩⟩

def vbwM (M d : ℕ) : ℕ := M ||| ((2^d - 1) <<< 36)
def vgYM (M j : ℕ) : ℕ := (i0 &&& M) + 68719476736 * j

lemma vgSubExtM (M d : ℕ) : M &&& vbwM M d = M := by
  unfold vbwM; apply au; intro b; simp only [aq, ar]
  cases M.testBit b <;> simp

lemma vgExtRangeM (M d y : ℕ) (hM : M &&& c9 = M) (hy : y &&& M = i0 &&& M) :
    ∃ j < 2^d, y &&& vbwM M d = vgYM M j := by
  have hMlt : M < 2^36 := by
    rw [← hM]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hTlt : i0 &&& M < 2^36 := Nat.lt_of_le_of_lt Nat.and_le_right hMlt
  refine ⟨(y / 2^36) % 2^d, Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  apply au; intro b; unfold vbwM vgYM
  simp only [aq, ar]
  have hpow : (68719476736 : ℕ) = 2^36 := by decide
  rw [hpow]
  by_cases hb : b < 36
  · have hhi : ((2^d - 1) <<< 36).testBit b = false := by
      rw [Nat.testBit_shiftLeft]; simp [Nat.not_le.mpr hb]
    have hlhs : (y.testBit b && (M.testBit b || ((2^d - 1) <<< 36).testBit b)) = (i0 &&& M).testBit b := by
      rw [hhi, Bool.or_false, ← Nat.testBit_and, hy]
    rw [hlhs]
    have hrhs : ((i0 &&& M) + 2^36 * ((y / 2^36) % 2^d)).testBit b = (i0 &&& M).testBit b := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2^b ∣ 2^36 := Nat.pow_dvd_pow 2 (by omega)
      have h36 : 2^36 = 2^b * 2^(36 - b) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ∣ 2^(36 - b) := Nat.dvd_trans (by decide : 2 ∣ 2^1) (Nat.pow_dvd_pow 2 (by omega))
      obtain ⟨q, hq⟩ := h2
      rw [h36, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
          hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact hrhs.symm
  · have hge : 36 ≤ b := by omega
    have hM0 : M.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hMlt (Nat.pow_le_pow_right (by decide) hge))
    rw [hM0, Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and,
        Nat.testBit_two_pow_sub_one]
    have hrhs : ((i0 &&& M) + 2^36 * ((y / 2^36) % 2^d)).testBit b =
        ((y / 2^36) % 2^d).testBit (b - 36) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((i0 &&& M) + 2^36 * ((y / 2^36) % 2^d)) / 2^b =
          ((y / 2^36) % 2^d) / 2^(b - 36) := by
        have hpb : 2^b = 2^36 * 2^(b - 36) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpb, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt hTlt, Nat.zero_add]
      rw [hdiv]
    rw [hrhs, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel hge, Bool.and_comm]

def vgVbvM (M d j K : ℕ) (U' : W ℕ) : Prop :=
  ∀ y zs, y &&& vbwM M d = vgYM M j → zs.length ≤ K →
    ¬ j1 (f6 (vbwM M d)) (g6 (vbwM M d)) y 1 zs U'.toFinset

def vgVbdM (M d j K m k : ℕ) (U' : W ℕ) : aa :=
  (m &&& vbwM M d == m) && (vgYM M j &&& m != 0) && (vgYM M j &&& m != m) &&
  decide (K ≤ k + (U'.toFinset.filter (fun w => h5 m w = AC)).card)

lemma vgProjectedCutM {M d j K m k : ℕ} {U' : W ℕ}
    (ok : vgVbdM M d j K m k U' = AC) (h : vgVQ (vgYM M j) m U' k) :
    vgVbvM M d j K U' := by
  simp only [vgVbdM, ag, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sub, hn⟩, hf⟩, cost⟩ := ok
  intro y zs hy hl tr
  have hp : y &&& m = vgYM M j &&& m := by rw [← hy, Nat.and_assoc, Nat.and_comm (vbwM M d), sub]
  have inv : ∀ x ∈ U'.toFinset, j4 m (m4 m U') (x &&& m) := by
    intro x hx
    by_cases h0 : x &&& m = 0
    · exact Or.inl h0
    by_cases h1 : x &&& m = m
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩), h0, h1⟩))
  obtain ⟨n, len, proof⟩ := Kl sub (by rw [hp]; exact hn) (by rw [hp]; exact hf) zs 1 _ _ tr inv
  rw [hp] at proof
  exact h (O5 proof (by omega) (le_refl 1))

abbrev vgVbk := ℕ × ℕ × ℕ

def vgOneCubeOKM (M d K : ℕ) (U' : W ℕ) (b : vgVbk) : aa :=
  (b.1 &&& vbwM M d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
  decide (K ≤ b.2.2 + (U'.toFinset.filter (fun w => h5 b.1 w = AC)).card)

def vgVbpM (M d K : ℕ) (U' : W ℕ) (L : W vgVbk) : aa :=
  L.all (vgOneCubeOKM M d K U') &&
    (List.range (2^d)).all (fun j => L.any (fun b => vgYM M j &&& b.1 == b.2.1))

lemma vgVpM {M d K : ℕ} {U' : W ℕ} {L : W vgVbk}
    (ok : vgVbpM M d K U' L = AC)
    (proofs : ∀ b ∈ L, vgVQ b.2.1 b.1 U' b.2.2) :
    ∀ j ∈ List.range (2^d), vgVbvM M d j K U' := by
  simp only [vgVbpM, ag, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  intro j hj
  obtain ⟨b, hb, eq⟩ := ok.2 j hj
  apply vgProjectedCutM (m := b.1) (k := b.2.2)
  · unfold vgVbdM; rw [eq]; exact ok.1 b hb
  · have masked : b.2.1 &&& b.1 = vgYM M j &&& b.1 := by rw [← eq, Nat.and_assoc, Nat.and_self]
    simpa only [vgVQ, masked] using proofs b hb

lemma vgVtM (M a d K : ℕ) (req U' : W ℕ) (f : ℕ → ℕ)
    (hM : M &&& c9 = M)
    (ok : (B a).all (fun w => f (w &&& M) &&& M == w &&& M) = AC)
    (hreq : (Y4 M (B a)).all (fun x => req.any (fun r => r &&& M == x)) = AC)
    (eq : (m4 M (B a)).image f = U'.toFinset)
    (all : ∀ j ∈ List.range (2^d), vgVbvM M d j K U') : a4 M (B a) K req := by
  intro zs S hl hs preq tr
  have es : S = m4 M (B a) := by
    apply Finset.Subset.antisymm hs
    intro x hx
    have hxy := Kk.mpr hx
    have h1 := List.all_eq_true.mp hreq x hxy
    obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp h1
    rw [← beq_iff_eq.mp hrx]
    exact preq r hr
  have agree : ∀ x ∈ S, f x &&& M = x := by
    intro x hx
    have vv := hs hx
    simp only [m4, Finset.mem_filter, List.mem_toFinset, List.mem_map] at vv
    obtain ⟨⟨w, hw, rfl⟩, _, _⟩ := vv
    exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
  have h := o3 tr
  obtain ⟨y, vs, hy, hv, tr'⟩ := vgLiftTrace (vgSubExtM M d) zs 1 S f h agree
  obtain ⟨j, hj, out⟩ := vgExtRangeM M d y hM hy
  rw [es, eq] at tr'
  exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'

section Cert
abbrev SF (M a K:ℕ):=U M (B a) K
abbrev RF (M a K:ℕ) (r:W ℕ):=a4 M (B a) K r
abbrev q1 (a:W ℕ) (w:ℕ) (b:W ℕ):aa:=a.all (fun x=>x==w||b.contains x)
abbrev q2 (a b:W ℕ):aa:=a.all (fun x=>b.contains x)
abbrev q3 (z:ℕ):=V (Z z)
lemma q5 {M K a w a':ℕ} (hA:q1 (B a) w (B a')=AC) (h1:U M (B a') K) (h2:a4 M (B a) K [w]):U M (B a) K:=i6 (c4 w hA (o8 [] h1) h2)
lemma q6 {M K a w a':ℕ} {r:W ℕ} (hA:q1 (B a) w (B a')=AC) (h1:U M (B a') K) (h2:a4 M (B a) K (w::r)):a4 M (B a) K r:=c4 w hA (o8 r h1) h2
set_option maxHeartbeats 0 in
lemma pS {M a K t n m g b:ℕ} {ln:W (ℕ×ℕ)} (hi:i5 M t n m=AC) (ha:a9 M g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K [] M (l5 M t ln (B a))).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC:=by decide +kernel):U M (B a) K:=d9 (b4 hi ha) hl hr
set_option maxHeartbeats 0 in
lemma pR {M a K t n m g b:ℕ} {req:W ℕ} {ln:W (ℕ×ℕ)} (hi:i5 M t n m=AC) (ha:a9 M g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K req M (l5 M t ln (B a))).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC:=by decide +kernel):a4 M (B a) K req:=b6 (b4 hi ha) hl hr
lemma pSL {M t n m g b K:ℕ} {ln:W (ℕ×ℕ)} {a:ℕ} {inpw:W J} (hI:inpw=l5 M t ln (B a)) (hc:d8 M t n m g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K [] M inpw).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC):U M (B a) K:=i6 (lL (hI ▸ Cx hc) hl hr)
lemma pRL {M t n m g b K:ℕ} {ln:W (ℕ×ℕ)} {a:ℕ} {req:W ℕ} {inpw:W J} (hI:inpw=l5 M t ln (B a)) (hc:d8 M t n m g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K req M inpw).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC):a4 M (B a) K req:=lL (hI ▸ Cx hc) hl hr
lemma P4x {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c b1 e1 m g K d=AC) (l:∀ p∈d,U p.1 A (p.2-1)) (h:A5 e1 m g K (l5 M c d A)=AB):a4 M A K A:=jX (Cx j) l (fun h1=>by simp[h] at h1)
lemma Wv {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {e:W J} (hI:e=l5 M c d A) (j:d8 M c b1 e1 m g K d=AC) (l:∀ p∈d,U p.1 A (p.2-1)) (h:([⟨0,sub g (g1 e),e⟩]:W g7).all (fun s=>!l8 M c b1 e1 m K AC s.ls s.pz s.ws)=AC):a4 M A K A:=jX (hI ▸ Cx j) l (fun _=>by simpa using h)
lemma sW {M a a' k1 k2:ℕ} (hA:q2 (B a) (B a')=AC) (hk:Nat.ble k1 k2=AC) (h:U M (B a') k2):U M (B a) k1:=Kc (Nat.ble_eq.mp hk) (c5 hA h)
lemma bB {b c d u v w z:aa} (h:((((((u&&v)&&w)&&z)&&b)&&c)&&d)=AC):u=AC:=G (G h)
lemma bC {a c d u v w z:aa} (h:(((a&&(((u&&v)&&w)&&z))&&c)&&d)=AC):u=AC:=G (E h)
lemma bD {a b d u v w z:aa} (h:(((a&&b)&&(((u&&v)&&w)&&z))&&d)=AC):u=AC:=G (I h)
lemma bE {a b c u v w z:aa} (h:(((a&&b)&&c)&&(((u&&v)&&w)&&z))=AC):u=AC:=G (F h)
lemma bF {b c d u v w z:aa} (h:((((((u&&v)&&w)&&z)&&b)&&c)&&d)=AC):v=AC:=E (G h)
lemma bG {a c d u v w z:aa} (h:(((a&&(((u&&v)&&w)&&z))&&c)&&d)=AC):v=AC:=E (E h)
lemma bH {a b d u v w z:aa} (h:(((a&&b)&&(((u&&v)&&w)&&z))&&d)=AC):v=AC:=E (I h)
lemma bI {a b c u v w z:aa} (h:(((a&&b)&&c)&&(((u&&v)&&w)&&z))=AC):v=AC:=E (F h)
lemma bJ {b c d u v w z:aa} (h:((((((u&&v)&&w)&&z)&&b)&&c)&&d)=AC):w=AC:=I (G h)
lemma bK {a c d u v w z:aa} (h:(((a&&(((u&&v)&&w)&&z))&&c)&&d)=AC):w=AC:=I (E h)
lemma bM {a b d u v w z:aa} (h:(((a&&b)&&(((u&&v)&&w)&&z))&&d)=AC):w=AC:=I (I h)
lemma bN {a b c u v w z:aa} (h:(((a&&b)&&c)&&(((u&&v)&&w)&&z))=AC):w=AC:=I (F h)
lemma bO {b c d u v w z:aa} (h:((((((u&&v)&&w)&&z)&&b)&&c)&&d)=AC):z=AC:=F (G h)
lemma bP {a c d u v w z:aa} (h:(((a&&(((u&&v)&&w)&&z))&&c)&&d)=AC):z=AC:=F (E h)
lemma bQ {a b d u v w z:aa} (h:(((a&&b)&&(((u&&v)&&w)&&z))&&d)=AC):z=AC:=F (I h)
lemma bS {a b c u v w z:aa} (h:(((a&&b)&&c)&&(((u&&v)&&w)&&z))=AC):z=AC:=F (F h)
lemma bT {b c d u v:aa} (h:((((u&&v)&&b)&&c)&&d)=AC):u=AC:=O (G h)
lemma bU {a c d u v:aa} (h:(((a&&(u&&v))&&c)&&d)=AC):u=AC:=O (E h)
lemma bV {a b d u v:aa} (h:(((a&&b)&&(u&&v))&&d)=AC):u=AC:=O (I h)
lemma bW {a b c u v:aa} (h:(((a&&b)&&c)&&(u&&v))=AC):u=AC:=O (F h)
lemma bX {b c d u v:aa} (h:((((u&&v)&&b)&&c)&&d)=AC):v=AC:=N (G h)
lemma bY {a c d u v:aa} (h:(((a&&(u&&v))&&c)&&d)=AC):v=AC:=N (E h)
lemma bZ {a b d u v:aa} (h:(((a&&b)&&(u&&v))&&d)=AC):v=AC:=N (I h)
lemma b3 {a b c u v:aa} (h:(((a&&b)&&c)&&(u&&v))=AC):v=AC:=N (F h)
abbrev nq:=51539804160
abbrev nr:=4095
abbrev ns:=2047
abbrev nt:=52613550129
abbrev nv:=39728449893
abbrev nx:=59993193975
abbrev ny:=56908533813
abbrev nz:=59993190455
abbrev nG:=56922430784
abbrev nY:=39738149184
abbrev oa:=13048896
abbrev ob:=16515072
abbrev oc:=2181570690
abbrev od:=1056964608
abbrev oe:=1090785345
abbrev og:=35433480225
abbrev oh:=55834787892
abbrev oi:=4032
abbrev oj:=4363141380
abbrev ol:=56908537205
abbrev oo:=258048
abbrev oq:=1048575
abbrev os:=0xfffffffffffffffffffffffff
abbrev ot:=59993190400
abbrev ou:=42530245095
abbrev ov:=3967
abbrev ow:=38168166435
abbrev ox:=34359738367
abbrev oy:=59992965120
abbrev oz:=59978547200
abbrev oC:=59070443575
abbrev oN:=68719476735
abbrev oO:=8652864
abbrev oP:=59070447095
abbrev oQ:=52613553216
abbrev oR:=59070447040
abbrev oS:=2046
abbrev oX:=587202595
abbrev oY:=57996435456
abbrev oZ:=0x20820
abbrev o2:=0x20820820
abbrev pa:=55629840435
abbrev pb:=2015
abbrev pc:=57996435510
abbrev pd:=52344913920
abbrev pe:=17452565520
abbrev pf:=869010675
abbrev pg:=153957
abbrev ph:=0x7fffffffffffffff
abbrev pk:=24582
abbrev pl:=59056025655
abbrev pm:=4091
abbrev pn:=55616471091
abbrev po:=0xffffffffffffffff
abbrev pp:=637536678
abbrev pr:=9177315
abbrev ps:=41876090919
abbrev pt:=53448478720
abbrev pu:=903303168
abbrev pv:=10385856
abbrev pw:=162279
abbrev px:=37590138915
abbrev py:=34905131040
abbrev pA:=59992965175
abbrev pB:=654471207
abbrev pC:=65535
abbrev pD:=664697319
abbrev pE:=55834791220
abbrev pF:=37581107235
abbrev pG:=4079
abbrev pH:=59992968695
abbrev pI:=32767
abbrev pJ:=937393600
abbrev pL:=937393655
abbrev pO:=59993193920
abbrev pP:=149796
abbrev pQ:=53448281152
abbrev pV:=922746880
abbrev pW:=4981971
abbrev pX:=834931776
abbrev pY:=5857302
abbrev pZ:=67645734912
abbrev qa:=664694784
abbrev qb:=903306560
abbrev qc:=869010624
abbrev qd:=56922430837
abbrev qe:=587204835
abbrev qf:=35433615360
abbrev qg:=9853248
abbrev qh:=9439488
abbrev qi:=57811402752
abbrev qj:=59070443520
abbrev qk:=14417975
abbrev ql:=2045
abbrev qm:=14380470
abbrev qn:=922972160
abbrev qo:=58902183990
abbrev qp:=54774411315
abbrev qq:=57811406144
abbrev qr:=24696156183
abbrev qs:=14646775
abbrev qt:=869007411
abbrev qu:=57811623232
abbrev qv:=56706990132
abbrev qw:=72057594037927935
abbrev qx:=664537536
abbrev qy:=0x7ffffffffffffffffffffffff
abbrev qz:=225280
abbrev qA:=855638016
abbrev qB:=55629843699
abbrev qC:=920128950
abbrev qD:=59978547255
abbrev qE:=54774205683
abbrev qF:=42530404839
abbrev qG:=55848422656
abbrev qH:=7633633287
abbrev qI:=3221225475
abbrev qJ:=55848209664
abbrev qK:=23622410262
abbrev qL:=50331651
abbrev qM:=117469191
abbrev qN:=3968
abbrev qO:=59070218295
abbrev qP:=59992968640
abbrev qQ:=2043
abbrev qR:=3959
abbrev qS:=59978772535
abbrev qT:=0xfffffffffffffffffffffffffffffffffffffff
abbrev qU:=3575
abbrev qV:=10119590
abbrev qW:=56922213696
abbrev qX:=54761045235
abbrev qY:=53435436096
abbrev qZ:=56908320117
abbrev q7:=57797512512
abbrev q8:=25087967255
abbrev q9:=10119552
abbrev rb:=137280
abbrev rc:=0x820820
abbrev rd:=323747859
abbrev re:=59055800320
abbrev rf:=4094
abbrev rg:=4087
abbrev rh:=57797509173
abbrev ri:=654313959
abbrev rj:=654473664
abbrev rk:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev rl:=40812306470
abbrev rm:=59070218240
abbrev rn:=40358906176
abbrev ro:=14643200
abbrev rp:=937390135
abbrev rq:=59056029120
abbrev rr:=41886316992
abbrev rs:=0xffffffffffffffffffffffff
abbrev rt:=56720624896
abbrev ru:=10385895
abbrev rv:=57982283190
abbrev rx:=57811619840
abbrev ry:=25088061463
abbrev rz:=14377014
abbrev rA:=13847808
abbrev rB:=14114112
abbrev rC:=220533
abbrev rD:=52626395136
abbrev rE:=7516193223
abbrev rF:=41876093376
abbrev rG:=0x20820820820820820820
abbrev rH:=81940
abbrev rI:=5592384
abbrev rJ:=285212689
abbrev rK:=100663302
abbrev rL:=14380416
abbrev rM:=29127
abbrev rN:=0x20820820820820820
abbrev rO:=42530242599
abbrev rP:=42530402343
abbrev rQ:=33554431
abbrev rR:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev rS:=162240
abbrev rT:=587348160
abbrev rU:=664535040
abbrev rV:=59055803840
abbrev rW:=18266341696
abbrev rX:=59978772480
abbrev rY:=53448481856
abbrev rZ:=42540466215
abbrev r3:=56720621568
abbrev r4:=6125015
abbrev r5:=55848419328
abbrev r6:=0x20820820820820820820820820
abbrev r7:=920125494
abbrev r8:=262143
abbrev sc:=18887098418
abbrev sd:=18887098738
abbrev se:=620759397
abbrev sf:=629293410
abbrev sg:=654471168
abbrev sh:=10383360
abbrev si:=225335
abbrev sj:=18266341746
abbrev sk:=54761041971
abbrev sn:=40802347430
abbrev so:=41876093415
abbrev sp:=41886157287
abbrev sq:=869007360
abbrev sr:=54760836288
abbrev ss:=18266341744
abbrev st:=56706993408
abbrev su:=922750400
abbrev sv:=7516221447
abbrev sw:=24702185495
abbrev sx:=55629840384
abbrev sy:=55630049331
abbrev sA:=59056029175
abbrev sB:=14646720
abbrev sC:=155686
abbrev sD:=158118
abbrev sE:=886050048
abbrev sF:=39728599077
abbrev sG:=35442130944
abbrev sH:=5368729600
abbrev sI:=22554169344
abbrev sJ:=357912576
abbrev sK:=54774205632
abbrev sL:=23991418902
abbrev sM:=25081937943
abbrev sN:=39728601408
abbrev sO:=22906490880
abbrev sP:=21474837760
abbrev sQ:=52613553265
abbrev sR:=20719861779
abbrev sS:=0x4805025845c5
abbrev sT:=0x20820820820820820820820820820
abbrev sU:=0x820820820820820820820820820
abbrev sV:=0x20820820820820820820820820820820820
abbrev sX:=53435433009
abbrev sY:=41106092037
abbrev sZ:=59055803895
abbrev s3:=59978550775
abbrev s4:=41106095237
abbrev s5:=35403909
abbrev s6:=637692288
abbrev s7:=664697280
abbrev s8:=647651328
abbrev s9:=937390080
abbrev ta:=59978550720
abbrev tb:=40804105349
abbrev tc:=1152921504606846975
abbrev td:=57996217782
abbrev te:=52613352512
abbrev tf:=57797729600
abbrev tg:=10223655
abbrev th:=38656089093
abbrev ti:=889195840
abbrev tj:=40804105344
abbrev tk:=58902187446
abbrev tm:=53448278016
abbrev tn:=654473703
abbrev tp:=42530242560
abbrev tq:=7633661959
abbrev ts:=0x820820820820
abbrev tu:=0x20820820820820
abbrev tv:=620910912
abbrev tw:=10226112
abbrev tx:=647498112
abbrev ty:=654313920
abbrev tz:=630607872
abbrev tA:=596520960
abbrev tB:=937164800
abbrev tC:=16777215
abbrev tD:=41886314535
abbrev tE:=57996438966
abbrev tF:=630610240
abbrev tG:=4294967295
abbrev tH:=39738149221
abbrev tI:=55616474304
abbrev tJ:=14376960
abbrev tK:=42540468711
abbrev tL:=40349206848
abbrev tM:=57811623285
abbrev tN:=25082032151
abbrev tO:=59056025600
abbrev tP:=937168375
abbrev tQ:=889409589
abbrev tR:=0x20820820820
abbrev tS:=57982279734
abbrev tT:=9586944
abbrev tU:=0x21862
abbrev tV:=886046720
abbrev tW:=637534246
abbrev tX:=39738298368
abbrev tY:=0x820820820
abbrev tZ:=53435633664
abbrev ua:=553785408
abbrev ub:=52344913968
abbrev uc:=596379875
abbrev ud:=24696157632
abbrev ue:=24702092736
abbrev uf:=5324800
abbrev ug:=5244160
abbrev uh:=289669120
abbrev ui:=22906404864
abbrev uj:=374865942
abbrev uk:=335544340
abbrev ul:=54774202419
abbrev um:=53435633713
abbrev uo:=22900985856
abbrev up:=22554170688
abbrev uq:=55834578228
abbrev ur:=24696157655
abbrev ut:=55834791168
abbrev uu:=22548579669
abbrev uv:=21474918400
abbrev uw:=39728601445
abbrev ux:=22548665685
abbrev uy:=56908537152
abbrev uz:=352407573
abbrev uA:=391999511
abbrev uB:=5768598
abbrev uC:=0x1031441c52062472882c9
abbrev uD:=664537575
abbrev uE:=620757312
abbrev uF:=52344916992
abbrev uG:=35987130432
abbrev uH:=851968000
abbrev uI:=55629843648
abbrev uJ:=18014398509481983
abbrev uK:=41886154791
abbrev uL:=56922213749
abbrev uM:=41886157248
abbrev uN:=42540468672
abbrev uO:=654311424
abbrev uQ:=55616679987
abbrev uR:=620910949
abbrev uS:=41439723520
abbrev uT:=40349204480
abbrev uU:=42530402304
abbrev uV:=937164855
abbrev uW:=0x820820820820820
abbrev uX:=385875968
abbrev uY:=905969664
abbrev uZ:=855641280
abbrev u6:=0x4805025c5
abbrev u7:=0x64d68e710751
abbrev va:=0x1c7248289
abbrev vb:=0x820820820820820820
abbrev vc:=0x30040238444578688880a8cb20a
abbrev vd:=0x3003814020444457868078888cb08d18d1cd20d2cd
abbrev ve:=0x2002822c450578030200458288e1118c54421575c2
abbrev vf:=0x4805015845c570064160474568189e81f
abbrev vg:=0x5025845c568e710751
abbrev vh:=0x404408c208430778800b21041989a11d
abbrev vi:=0x3805045855cc4408d014040488010c81e31e780
abbrev vj:=0x8014480c7cd30e8d08915125d639e
abbrev vk:=0x64060170268474500c04d08e110151352313414396457
abbrev vl:=0x5864c75c850b40c44e18c20b2cc89e8e0
abbrev vm:=0x4003024443858867888ca80b2821852c0204012094116157
abbrev vn:=0x5004825c45852062ca80c78e8d0891002105
abbrev vo:=0x1442ca5d67987d989c8dd75c
abbrev vp:=0x8c04412c21440844864c750a58460c64d6907017c63471ca04478c30a19000488a2a0120
abbrev vq:=0x8c044114404460c65070478c31000489041f11f
abbrev vr:=0x28a28a258e38e3924
abbrev vt:=0x28a288e39249249249618a28e3
abbrev vu:=0x411021432041c5246
abbrev vw:=0x1851c62472882c930a34b38c
abbrev vx:=0xc31041451861c7208249
abbrev vy:=0x279e79e79e3924924861
abbrev vz:=0x249259259649649248e38e38e38e3
abbrev vA:=0x9a69a8a28a238e38e5961861863
abbrev vB:=0x249259659659659659659658618628a28e3
abbrev mq:=[(oy,11)]
abbrev mr:=[(pA,12)]
abbrev ms:=[(1727,8)]
abbrev mt:=[(nz,14)]
abbrev mu:=[(pl,14)]
abbrev mv:=[(ot,14)]
abbrev mw:=[(qu,13)]
abbrev mx:=[(nY,7)]
abbrev my:=[(pf,10)]
abbrev mz:=[(pa,10)]
abbrev mR:=[(r7,8)]
abbrev mS:=[(qi,10)]
abbrev mU:=[(qj,12)]
abbrev nd:=[(ou,11)]
abbrev nf:=[(oz,11)]
abbrev ng:=[(qk,12)]
abbrev nh:=[(qO,12)]
abbrev ni:=[(nG,11)]
abbrev nj:=[(qP,13)]
abbrev nl:=[(oR,12)]
abbrev nm:=[(ot,13)]
abbrev nn:=[(oC,12)]
abbrev np:=[(re,12)]
abbrev kg:=B ns
abbrev kh:=B nr
abbrev ki:=B oS
abbrev kj:=B ov
abbrev kk:=B ql
abbrev kl:=B pb
abbrev km:=B qQ
abbrev kn:=B rf
abbrev ko:=B pm
abbrev kp:=B pG
abbrev kq:=B 3071
abbrev kr:=B 3965
abbrev ks:=B 4093
abbrev kt:=B rg
abbrev ku:=B 4031
abbrev kv:=B 2031
abbrev kx:=B 4063
abbrev ky:=B 2039
abbrev kz:=B 1919
abbrev k6:=B qR
abbrev k7:=B 3839
abbrev k8:=B 1023
abbrev la:=B 3807
abbrev lc:=B 3070
abbrev ld:=B 2013
abbrev lf:=B 4075
abbrev lg:=B 3966
abbrev lh:=B 3838
abbrev li:=B 3069
abbrev lj:=B 3963
abbrev lk:=B 3835
abbrev ll:=B 2044
abbrev lm:=B 4086
abbrev ln:=B 4027
abbrev lp:=B 4077
abbrev lq:=B 4030
abbrev lr:=B 2038
abbrev lu:=B 3067
abbrev lv:=B 1791
abbrev lw:=B 2041
abbrev lx:=B 2027
abbrev ly:=B 3068
abbrev lz:=B 3949
abbrev ma:=B 3711
abbrev mb:=B 1964
abbrev md:=B 3831
abbrev me:=B 3799
abbrev mf:=B 3955
abbrev mg:=B 3855
abbrev mh:=B 2042
abbrev mi:=B 3958
abbrev mj:=B 2943
abbrev mk:=B 3063
abbrev ml:=B 2029
abbrev mm:=B 1915
abbrev mn:=B 1911
abbrev mo:=B 3951
set_option maxHeartbeats 0 in
lemma b5:(((((((i5 sX 18807259184 34628173825 r8&&i5 qv 17783849008 38923141124 oq)&&(i5 og 1073741856 34359738369 15&&i5 rh 18874368048 38923141125 ox))&&(i5 oX 553648162 33554433 255&&i5 pn 18807259186 36809211905 ox))&&(i5 pB 620904482 33566725 ox&&i5 ow 1627389986 36540776449 oq))&&((((i5 rO 1694498850 40835743749 oN&&i5 rP 1694646306 40835756037 po)&&(i5 ny 18253758512 38654775301 oN&&i5 qS 18874515506 41104257029 os))&&(i5 qk 12582962 1835013 rQ&&i5 qO 18266193970 40804024325 qw))&&(i5 pA 18886950962 41106014213 os&&i5 nz sc sY qT)))&&((((i5 qU 370 3205 rQ&&i5 sZ 18253611378 40802192517 qw)&&(i5 s3 18874368370 41104182405 os&&i5 pH 18886951282 41106017413 qT))&&(i5 nx sd s4 rR&&i5 2535 354 2181 pC))&&(i5 pp 603980066 33556612 oq&&i5 se 620757344 2053 r8)))&&((((i5 ri 620757346 33556613 ox&&i5 uD 629145954 35391621 po)&&(i5 pD sf s5 os&&i5 rS 147776 14464 pC))&&(i5 s6 604127488 33564800 oq&&i5 tv 620904768 6144 16383))&&(i5 rT 553779264 33568896 oq&&i5 rj 620904768 33568896 ox)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma b8:(((((((i5 s7 629293376 35403904 po&&i5 tw 8388928 1837184 pI)&&(i5 tx 612368640 35129472 oq&&i5 qx 629145920 35391616 oN))&&(i5 ty uE 33556608 pI&&i5 rU 629145600 35389440 pC))&&(i5 sg 620904448 33566720 pI&&i5 sh 8536064 1847296 pI))&&((((i5 tz 629293056 1314816 r8&&i5 tA 562167808 34353152 oq)&&(i5 qa 629293056 35401728 oN&&i5 s8 612515840 35135488 oq))&&(i5 pg 147808 6149 oq&&i5 qV 8536354 1583236 oN))&&(i5 pr 8388706 788609 oq&&i5 oO 8388672 264192 15)))&&((((i5 tB 633339904 303824896 rQ&&i5 s9 633487360 303902720 qw)&&(i5 pJ 633487680 303905920 qy&&i5 pL 633487730 303905925 qT))&&(i5 rV 18253611328 40802192512 tC&&i5 ta 18874368320 41104182400 qw))&&(i5 qP 18886951232 41106017408 qy&&i5 pO 18887098688 41106095232 rk)))&&((((i5 si 147506 77829 rQ&&i5 pl 18253758514 40802267141 qw)&&(i5 oC 18266341426 40804102149 qy&&i5 oP sj tb rk))&&(i5 sk 18253742130 36507299841 oN&&i5 nt 18253742128 34359808001 oq))&&(i5 ps 1073889314 40802201605 ox&&i5 qm 12730674 1649796 po)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cA:(((((((i5 oQ 18253742144 34359811072 oq&&i5 nG rW 38656089088 po)&&(i5 qn 620904448 302067712 rQ&&i5 rX 18874515456 41104257024 qw))&&(i5 ot 18887098368 41106092032 qy&&i5 qu 18887098688 38924524544 qy))&&(i5 oz 18874368000 41104179200 rQ&&i5 oy 18886950912 41106014208 qw))&&((((i5 qo 17796431922 41105752068 po&&i5 rl 8536098 40803770372 ox)&&(i5 tD 1082277922 40804036613 tc&&i5 qW 18266194240 38656019456 oN))&&(i5 qp 18266325042 36508086273 po&&i5 pc 17192599602 40803835908 po))&&(i5 sn 147746 40802199684 ox&&i5 td 17192452402 40803765380 ph)))&&((((i5 tE 17192599858 40803839108 qy&&i5 nY 1082130752 38656018432 oq)&&(i5 rm 18266193920 40804024320 tC&&i5 qz 147456 77824 63))&&(i5 nq 17180000256 34359803904 15&&i5 nv 1073742176 38654707717 oq))&&(i5 so 1073889634 40802203781 ph&&i5 ol 18253758832 38654778373 po)))&&((((i5 qX 18253742194 36507303041 ph&&i5 pE 17180016944 38654774276 oN)&&(i5 pP 147744 2052 255&&i5 pt 18819973120 34628505600 ox))&&(i5 te 18253611072 34359741440 511&&i5 uF 17716740096 34628176896 255))&&(i5 uG 1627390016 34359740416 255&&i5 qY 18807259200 34628176896 oq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cB:(((((((i5 pQ 18819842112 34628439040 ox&&i5 rY 18819973184 34628508672 qw)&&(i5 tf 18874515776 38923213824 ph&&i5 tF 629293376 1316864 tG))&&(i5 pu 633487360 269815808 ox&&i5 qb 633487680 269818880 ph))&&(i5 qq 18886951232 38924454912 ph&&i5 rn 1702887744 38656018432 ox))&&((((i5 pa 18819842098 36809998337 ph&&i5 tH 1082130784 38656018437 ox)&&(i5 sp 1082130786 40804026501 tc&&i5 qA 553648128 301989888 15))&&(i5 uH 549453824 302514176 511&&i5 sq 566231040 302776320 pC))&&(i5 qc 566231104 302779520 ox&&i5 pf 566231154 302779521 po)))&&((((i5 sr 18253611072 36507225216 pI&&i5 tI 18807259200 36809215104 ox)&&(i5 uI 18819842112 36810001536 ph&&i5 qB 18819842162 36810001537 os))&&(i5 qC 616562994 303565956 po&&i5 rZ 1702887458 40837578757 ph))&&(i5 tJ 12730368 1646592 pC&&i5 ro 12730368 1912832 tC)))&&((((i5 qj 18266341376 40804102144 uJ&&i5 rp 633487410 303902725 os)&&(i5 ou 1694499170 40835745925 po&&i5 tg 8388642 1835013 pI))&&(i5 uK 1082130466 40804024325 tG&&i5 tK 1702887778 40837580933 qy))&&(i5 qD 18874368050 41104179205 qw&&i5 3510 306 3204 pC)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cC:(((((((i5 qZ 18253611376 38654708741 oN&&i5 uL 18266194288 38656019461 po)&&(i5 qd ss th os&&i5 ti uE 268438528 pI))&&(i5 st 17783849216 38923144192 oq&&i5 tL 1694499136 38654707712 r8))&&(i5 q7 18874368320 38923144192 ox&&i5 tM 18887098736 38924524549 0x7fffffffffffffffffffffffffffffffffff))&&((((i5 rq 18253758784 40802270336 uJ&&i5 pv 8536384 1849472 ox)&&(i5 rr 1082278208 40804038784 tc&&i5 uM 1082130752 40804026496 tG))&&(i5 oR rW tj rs&&i5 su uE 301993088 rQ))&&(i5 sv 1073758210 6442463237 r8&&i5 sw 18257821714 6444363781 tc)))&&((((i5 qr 18253627410 6442528773 ox&&i5 oY 17192599552 40803835904 ox)&&(i5 r3 17796431872 38924189696 oq&&i5 rt 17796432128 38924192768 oN))&&(i5 sx 18819842048 36809998336 oN&&i5 uN 1702887744 40837580928 ph))&&(i5 uO 620756992 33554432 7&&i5 pV 620756992 301989888 63)))&&((((i5 q8 18341691410 6746275845 ph&&i5 uQ 18807390258 36809289729 po)&&(i5 sy 18819973170 36810076161 os&&i5 tN 18337513490 6744518661 ph))&&(i5 pw 147810 14469 oN&&i5 ru 8536418 1849477 ph))&&(i5 r4 4211026 1913989 tc&&i5 pW 4194386 787585 oq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cD:(((((((i5 qs 12730738 1916037 qy&&i5 oa 12714048 334848 oq)&&(i5 q9 8536320 1583232 oq&&i5 rv 17180016946 40802266244 ph))&&i5 tk 17796432178 41105755268 qy)&&i5 tO 18253758464 40802267136 tC)&&((((i5 sA 18253758834 40802270341 qy&&i5 oh 17180016688 38654771204 oq)&&(i5 qE 18266194034 36508011649 po&&i5 tm 18819842048 34628435968 r8))&&i5 tn 620904802 33568901 ph)&&i5 uR 620904800 6149 tG))&&((((i5 qF 1694646626 40835758213 os&&i5 uS 603979776 40835743744 255)&&(i5 uT 1694498816 38654705664 255&&i5 tp 1694498816 40835743744 pC))&&i5 uU 1694646272 40835756032 oN)&&i5 rx 18887098368 38924521472 ph))&&((((i5 ry 18341707794 6746353669 rs&&i5 tq 1157644290 6476017669 ox)&&(i5 sB 12730688 1916032 uJ&&i5 uV 633339954 303824901 qw))&&i5 tP 633340274 303828101 os)&&i5 oN 19023446394 49696030341 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cE:(((((((((a9 sX 0 0 7 []&&a9 qv 0 0 6 [])&&a9 og 0 0 3 [])&&a9 rh oZ 0x258a1 9 [(sX,8),(qv,7),(og,4)])&&(((a9 oX 0 0 4 []&&a9 pn oZ 0x24961 9 [(sX,8),(og,4),(oX,5)])&&a9 pB 0x20 0x23 8 [(oX,5)])&&a9 ow 0 0 6 []))&&(((a9 rO 0x820 0x8e1 8 [(ow,7),(oX,5)]&&a9 rP o2 0x259a3861 10 [(pB,9),(rO,9),(ow,7),(og,4),(sC,5)])&&a9 ny 0x20 0x21 8 [(nt,7)])&&a9 qS vb 0x9e79e89659638e18a2 12 [(rh,10),(pn,10),(rP,11),(tQ,9),(ny,9),(qv,7),(nt,7),(oh,7),(og,4),(oX,5),(213044,5),(sC,5)]))&&(((a9 qk 0 0 13 []&&a9 qO 0x20 0x1f 13 [(qk,14)])&&a9 pA 0x20 0x1f 13 [(qO,14)])&&a9 nz 0x20 0x1f 13 [(pA,14)]))&&((((((a9 nz 0x20 0x20 13 [(qS,13)]&&a9 qU 0 0 14 [])&&a9 sZ 0x20 0x1f 14 [(qU,15)])&&a9 s3 0x20 0x1f 14 [(sZ,15)])&&(((a9 pH 0x20 0x1f 14 [(s3,15)]&&a9 nx 0x20 0x1f 14 [(pH,15)])&&a9 nx 0x20 0x20 14 mt)&&a9 2535 0 0 11 []))&&(((a9 pp 0 0 11 []&&a9 se 0 0 11 [])&&a9 ri 0 0 12 [])&&a9 ri 0x20 0x20 12 [(qe,12)]))&&(((a9 ri 0x20 0x20 12 [(se,12)]&&a9 ri 0x20 0x20 12 [(pp,12)])&&a9 ri 0x20 0x20 12 [(2535,12)])&&a9 uD 0x20 0x1f 12 [(ri,13)])))&&((((((a9 pD 0x20 0x1f 12 [(uD,13)]&&a9 rS 0 0 11 [])&&a9 s6 0 0 11 [])&&a9 tv 0 0 11 [])&&(((a9 rT 0 0 11 []&&a9 rj 0 0 12 [])&&a9 rj 0x20 0x20 12 [(rT,12)])&&a9 rj 0x20 0x20 12 [(tv,12)]))&&(((a9 rj 0x20 0x20 12 [(s6,12)]&&a9 rj 0x20 0x20 12 [(rS,12)])&&a9 s7 0x20 0x1f 12 [(rj,13)])&&a9 pD 0x20 0x1f 12 [(s7,13)]))&&(((a9 tw 0 0 11 []&&a9 tx 0 0 11 [])&&a9 qx 0 0 12 [])&&a9 qx 0x20 0x20 12 [(596379840,12)])))&&((((((a9 qx 0x20 0x20 12 [(630458688,12)]&&a9 qx 0x20 0x20 12 [(tx,12)])&&a9 qx 0x20 0x20 12 [(tw,12)])&&a9 s7 0x20 0x1f 12 [(qx,13)])&&(((a9 ty 0 0 11 []&&a9 qx 0x20 0x20 12 [(ty,12)])&&a9 rU 0 0 11 [])&&a9 sg 0 0 11 []))&&(((a9 sh 0 0 11 []&&a9 tz 0 0 11 [])&&a9 tA 0 0 11 [])&&a9 qa 0 0 12 []))&&(((a9 qa 0x20 0x20 12 [(tA,12)]&&a9 qa 0x20 0x20 12 [(tz,12)])&&a9 qa 0x20 0x20 12 [(sh,12)])&&a9 qa 0x20 0x20 12 [(sg,12)])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cF:(((((((((a9 qa 0x20 0x20 12 [(rU,12)]&&a9 s7 0x20 0x1f 12 [(qa,13)])&&a9 s8 0 0 11 [])&&a9 qa 0x20 0x20 12 [(s8,12)])&&(((a9 pg 0 0 7 []&&a9 qV 0 0 8 [])&&a9 pr 0 0 6 [])&&a9 oO 0 0 3 []))&&(((a9 tB 0 0 13 []&&a9 s9 0x20 0x1f 13 [(tB,14)])&&a9 pJ 0x20 0x1f 13 [(s9,14)])&&a9 pL 0x20 0x1f 13 [(pJ,14)]))&&(((a9 pL 0x20 0x20 13 [(pD,13)]&&a9 rV 0 0 14 [])&&a9 ta 0x20 0x1f 14 [(rV,15)])&&a9 qP 0x20 0x1f 14 [(ta,15)]))&&((((((a9 pO 0x20 0x1f 14 [(qP,15)]&&a9 nx 0x20 0x1f 14 [(pO,15)])&&a9 nx 0x20 0x20 14 [(pL,14)])&&a9 si 0 0 13 [])&&(((a9 pl 0x20 0x1f 13 [(si,14)]&&a9 oC 0x20 0x1f 13 mu)&&a9 oP 0x20 0x1f 13 [(oC,14)])&&a9 sk 0 0 8 []))&&(((a9 nt 0 0 6 []&&a9 ps 0 0 7 [])&&a9 pl tR 0x269a28e3861 10 [(sk,9),(tS,9),(oh,7),(nt,7),(ps,8),(qf,4),(nq,4)])&&a9 qm tR 0x259658e38e1 10 [(rz,9),(sD,7),(216372,7),(rA,7),(sC,5),(tT,5),(213044,5)]))&&(((a9 oQ 0 0 7 []&&a9 nG oZ tU 10 [(oQ,8),(rB,9),(qG,9)])&&a9 oP uW 0x9a69a49249628a2 13 [(pl,11),(qm,11),(nG,11),(oQ,8),(sk,9),(rC,9),(pw,9),(qg,7),(nt,7),(sD,7)])&&a9 qn 0 0 14 [])))&&((((((a9 rX 0x20 0x1f 14 [(qn,15)]&&a9 ot 0x20 0x1f 14 [(rX,15)])&&a9 pO 0x20 0x1f 14 [(ot,15)])&&a9 nx 0x20 0x20 14 [(oP,14)])&&(((a9 nG oZ tU 10 [(nY,8),(56922427392,9),(qG,9)]&&a9 qu uW 0xa259658e39218a2 12 [(qi,10),(pt,10),(nG,11),(nY,8),(rt,9),(pu,9),(rA,7),(sE,7),(pX,7),(qh,4)])&&a9 oz 0 0 13 [])&&a9 oy 0x20 0x1f 13 [(oz,14)]))&&(((a9 ot 0x20 0x1f 13 [(oy,14)]&&a9 pO 0x20 0x1f 13 mv)&&a9 pO 0x20 0x20 13 mw)&&a9 nx 0x20 0x20 14 [(pO,14)]))&&(((a9 qo o2 0x259a3861 10 [(r7,9),(58888028214,9),(r3,7),(pd,4),(tV,5)]&&a9 pA ts 0x9e79e58e18a2 12 [(pn,10),(qi,10),(qo,11),(qt,9),(ow,7),(tV,5),(872415284,5),(tW,5)])&&a9 nz 0x20 0x1f 13 mv)&&a9 nz 0x20 0x20 13 [(pA,13)])))&&((((((a9 ps 0x20 0x21 8 [(sF,7)]&&a9 rl 0 0 7 [])&&a9 tD o2 0x268a38e1 10 [(ps,9),(tX,7),(px,7),(rl,8),(og,4)])&&a9 qW 0 0 8 [])&&(((a9 nG oZ tU 10 [(rD,8),(qW,9),(qG,9)]&&a9 qp o2 0x268e38a2 10 [(rD,8),(nt,8),(pF,7),(px,7),(nq,4)])&&a9 pc 0x820 0x961 9 [(rl,8),(nq,4)])&&a9 sn 0 0 7 []))&&(((a9 td 0 0 8 []&&a9 tE tY 0x9e28e18a2 11 [(qG,9),(pE,9),(pc,10),(sn,8),(td,9),(nq,4)])&&a9 nY 0 0 6 [])&&a9 oP tu 0x269a49258628a2 13 [(tD,11),(nG,11),(qp,11),(tE,12),(nt,8),(qZ,9),(ps,9),(px,7),(nY,7)]))&&(((a9 oz 0 0 14 []&&a9 oy 0x20 0x1f 14 [(oz,15)])&&a9 ot 0x20 0x1f 14 [(oy,15)])&&a9 rm 0 0 14 [])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cG:(((((((((a9 oy 0x20 0x1f 14 [(rm,15)]&&a9 qz 0 0 11 [])&&a9 nq 0 0 3 [])&&a9 pl oZ 0x25862 9 [(nt,7),(ps,8),(nq,4)])&&(((a9 nv 0 0 6 []&&a9 so o2 0x259618a2 9 [(nv,7),(pg,7),(ps,8),(og,4),(rb,4)])&&a9 ol rc 0x8a28a2 9 [(pg,7),(oQ,7),(nv,7),(nt,7)])&&a9 qX o2 0x259658a2 9 [(nt,7),(oQ,7),(2145,4),(nq,4),(qf,4)]))&&(((a9 pE 0 0 7 []&&a9 pP 0x20 0x20 4 [(2340,4)])&&a9 pt oZ 0x24861 8 [(tZ,7),(rD,7),(pd,4)])&&a9 te 0 0 8 []))&&(((a9 uF 0 0 8 []&&a9 uG 0 0 8 [])&&a9 qY 0 0 9 [])&&a9 qY 0x20 0x20 9 [(uG,9)]))&&((((((a9 qY 0x20 0x20 9 [(uF,9)]&&a9 qY 0x20 0x20 9 [(te,9)])&&a9 pQ 0x20 0x1f 9 [(qY,10)])&&a9 rY 0x20 0x1f 9 [(pQ,10)])&&(((a9 rY 0x20 0x20 9 [(835132480,9)]&&a9 rY 0x20 0x20 9 [(pt,9)])&&a9 tf o2 0x249658a2 9 [(tZ,7),(oQ,7),(pd,4),(rb,4),(ua,5)])&&a9 tF 0 0 7 []))&&(((a9 tF 0x20 0x20 7 [(qg,7)]&&a9 pu 0 0 7 [])&&a9 qb ts 0x924925961862 9 [(qg,7),(tF,8),(pu,8),(qh,4),(rb,4),(tT,5),(562300992,5),(ua,5)])&&a9 qq rc 0x965862 9 [(nY,7),(rt,8),(oO,4),(pd,4)]))&&(((a9 rn 0x20 0x20 7 mx&&a9 pa o2 0x24965961 9 [(qt,8),(og,4),(pd,4),(sG,4),(ub,5)])&&a9 tH 0x20 0x1f 7 [(nv,8)])&&a9 tH 0x20 0x20 7 mx)))&&((((((a9 sp tR 0x259659618a2 9 [(nv,7),(nY,7),(tH,8),(og,4),(2145,4),(sG,4),(qh,4)]&&a9 qA 0 0 8 [])&&a9 uH 0 0 8 [])&&a9 sq 0x20 0x20 9 [(13369344,9)])&&(((a9 sq 0x20 0x20 9 [(uH,9)]&&a9 sq 0x20 0x20 9 [(qA,9)])&&a9 qc 0x20 0x1f 9 [(sq,10)])&&a9 pf 0x20 0x1f 9 [(qc,10)]))&&(((a9 pf 0x20 0x20 9 [(uc,9)]&&a9 sr 0 0 10 [])&&a9 tI 0x20 0x1f 10 [(sr,11)])&&a9 uI 0x20 0x1f 10 [(tI,11)]))&&(((a9 qB 0x20 0x1f 10 [(uI,11)]&&a9 qB 0x20 0x20 10 my)&&a9 qB 0x20 0x20 10 mz)&&a9 qC 0x20 0x20 8 mR)))&&((((((a9 qo 0x20 0x20 8 mR&&a9 rZ 0x20 0x24 8 [(og,4)])&&a9 oy 0x20 0x20 10 mS)&&a9 tJ 0 0 11 [])&&(((a9 ro 0x20 0x1f 11 [(tJ,12)]&&a9 qj 0x20 0x1f 11 [(ro,12)])&&a9 ot 0x20 0x1f 11 mU)&&a9 ot 0x20 0x20 11 mq))&&(((a9 nz 0x20 0x20 12 [(ot,12)]&&a9 rp rc 0x8a28a2 10 [(pB,8),(rz,8),(qt,8),(pu,8)])&&a9 ou rc 0x8e38e2 10 [(pp,8),(rE,7),(nv,7),(qH,7)])&&a9 ou rc 0x8e3862 10 [(nv,8),(rO,9),(qe,7),(pp,7)]))&&(((a9 ou oZ 0x238a2 10 [(rE,8),(qH,8),(pp,7)]&&a9 ou oZ 0x238a2 10 [(ow,8),(qe,8),(nv,7)])&&a9 ou tu 0x269a68e38e38e3 10 [(qe,7),(ow,7),(qH,7),(nv,7),(rE,7),(pp,7),(195,4),(qI,4),(390,4)])&&a9 tg 0 0 11 [])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cH:(((((((((a9 uK 0x20 0x1f 11 [(tg,12)]&&a9 rZ 0x20 0x1f 11 [(uK,12)])&&a9 tK 0x20 0x1f 11 [(rZ,12)])&&a9 tK 0x20 0x20 11 nd)&&(((a9 oz 0x20 0x1f 10 [(re,11)]&&a9 qD 0x20 0x1f 10 nf)&&a9 qD 0x20 0x20 10 [(pn,10)])&&a9 qO 0x20 0x1f 11 ng))&&(((a9 pA 0x20 0x1f 11 nh&&a9 pA 0x20 0x20 11 [(qD,11)])&&a9 3510 0 0 11 [])&&a9 qU 0x20 0x20 12 [(1495,12)]))&&(((a9 qU 0x20 0x20 12 [(3315,12)]&&a9 qU 0x20 0x20 12 [(3445,12)])&&a9 qU 0x20 0x20 12 [(3510,12)])&&a9 sZ 0x20 0x1f 12 [(qU,13)]))&&((((((a9 s3 0x20 0x1f 12 [(sZ,13)]&&a9 pH 0x20 0x1f 12 [(s3,13)])&&a9 pH 0x20 0x20 12 mr)&&a9 pH 0x20 0x20 12 [(tK,12)])&&(((a9 qS 0x20 0x1f 13 mu&&a9 nz 0x20 0x1f 13 [(qS,14)])&&a9 nx 0x20 0x1f 13 mt)&&a9 nx 0x20 0x20 13 [(pH,13)]))&&(((a9 qZ 0x20 0x1f 11 [(3445,12)]&&a9 uL 0x20 0x1f 11 [(qZ,12)])&&a9 qd 0x20 0x1f 11 [(uL,12)])&&a9 qd 0x20 0x20 11 ni))&&(((a9 ti 0 0 11 []&&a9 st 0 0 11 [])&&a9 qY 0 0 11 [])&&a9 tL 0 0 11 [])))&&((((((a9 q7 0 0 12 []&&a9 q7 0x20 0x20 12 [(22900901184,12)])&&a9 q7 0x20 0x20 12 [(tL,12)])&&a9 q7 0x20 0x20 12 [(qY,12)])&&(((a9 q7 0x20 0x20 12 [(st,12)]&&a9 q7 0x20 0x20 12 [(ti,12)])&&a9 qq 0x20 0x1f 12 [(q7,13)])&&a9 qu 0x20 0x1f 12 [(qq,13)]))&&(((a9 tM 0x20 0x1f 12 mw&&a9 tM 0x20 0x20 12 [(qd,12)])&&a9 rq 0x820 0x861 9 [(rF,8),(ud,8)])&&a9 pv 0 0 7 []))&&(((a9 rr 0x820 0x861 9 [(pv,8),(rF,8)]&&a9 uM 0 0 6 [])&&a9 oR ts 0x9249238e1861 11 [(rq,10),(rr,10),(24702186944,10),(ue,8),(pv,8),(qJ,7),(oa,7),(uM,7)])&&a9 su 0x20 0x20 12 [(905973120,12)])))&&((((((a9 ta 0x20 0x1f 12 [(su,13)]&&a9 qP 0x20 0x1f 12 [(ta,13)])&&a9 pO 0x20 0x1f 12 nj)&&a9 pO 0x20 0x20 12 nl)&&(((a9 nx 0x20 0x20 13 [(pO,13)]&&a9 nx 0x20 0x20 13 [(tM,13)])&&a9 sv 0 0 7 [])&&a9 sw oZ 0x238e2 10 [(sv,8),(pY,7),(qK,7)]))&&(((a9 rm 0x20 0x1f 11 [(14417920,12)]&&a9 qj 0x20 0x1f 11 [(rm,12)])&&a9 oC 0x20 0x1f 11 mU)&&a9 oC 0x20 0x20 11 [(sw,11)]))&&(((a9 oC 0x20 0x20 11 [(pl,11)]&&a9 pl rc 0x9a38e2 10 [(sv,8),(sF,7),(pF,7),(qf,4)])&&a9 pc rc 0x8a38a2 10 [(qK,8),(pY,8),(r5,7),(rl,8)])&&a9 oC 0x20 0x20 11 [(pc,11)])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cI:(((((((((a9 qr oZ 0x24861 8 [(22548664341,7),(qK,7),(sH,4)]&&a9 pc rc 0x8a28a2 9 [(pY,7),(r5,7),(oh,7),(qK,7)])&&a9 oY 0x20 0x20 7 [(r5,7)])&&a9 qp 0 0 8 [])&&(((a9 oC rG 0x279e79e78a3924924862 11 [(qr,9),(pc,10),(pY,7),(r5,7),(sI,7),(oh,7),(oY,8),(qp,9),(rH,4),(nq,4),(sH,4),(pk,4),(uf,4)]&&a9 qn 0x20 0x20 12 [(889409536,12)])&&a9 rX 0x20 0x1f 12 [(qn,13)])&&a9 ot 0x20 0x1f 12 [(rX,13)]))&&(((a9 nz 0x20 0x1f 12 nm&&a9 nz 0x20 0x20 12 nn)&&a9 nx 0x20 0x20 13 [(nz,13)])&&a9 pQ oZ 0x24861 8 [(52626197568,7),(pX,7),(oO,4)]))&&(((a9 r3 0x20 0x1f 8 [(55848206336,9)]&&a9 rt 0x20 0x1f 8 [(r3,9)])&&a9 rt 0x20 0x20 8 [(sE,8)])&&a9 qq 0x20 0x1f 9 mS))&&((((((a9 qq 0x20 0x20 9 [(rt,9)]&&a9 qq 0x20 0x20 9 [(pQ,9)])&&a9 qb oZ 0x228a2 9 [(sJ,7),(rA,7),(pX,7)])&&a9 qu vb 0x9e79e4924921861862 11 [(pQ,9),(qq,10),(nG,10),(qb,10),(rx,10),(nY,7),(sE,7),(pX,7),(rI,7),(ug,4),(uh,4),(qh,4)])&&(((a9 sx 0 0 8 []&&a9 uN 0 0 8 [])&&a9 qP o2 0x228e3862 11 [(sx,9),(58902187392,10),(qc,8),(sK,8),(uN,9)])&&a9 qj 0x20 0x1f 12 [(ro,13)]))&&(((a9 ot 0x20 0x1f 12 [(qj,13)]&&a9 pO 0x20 0x1f 12 nm)&&a9 pO 0x20 0x20 12 [(qP,12)])&&a9 pO 0x20 0x20 12 [(qu,12)]))&&(((a9 uO 0 0 8 []&&a9 pV 0 0 9 [])&&a9 pV 0x20 0x20 9 [(uX,9)])&&a9 pV 0x20 0x20 9 [(uO,9)])))&&((((((a9 pV 0x20 0x20 9 [(uY,9)]&&a9 oz 0x20 0x1f 9 [(pV,10)])&&a9 oy 0x20 0x1f 9 [(oz,10)])&&a9 oy 0x20 0x20 9 [(sx,9)])&&(((a9 oy 0x20 0x20 9 [(qi,9)]&&a9 pa o2 0x25965862 9 [(rd,7),(qt,8),(qL,4),(rJ,4),(pd,4)])&&a9 q8 oZ 0x228a2 9 [(ui,7),(sL,7),(rd,7)])&&a9 rZ 0x20 0x24 8 [(qL,4)]))&&(((a9 pA rG 0x279e78a3924861861862 11 [(rh,9),(oy,10),(qD,10),(qo,10),(pa,10),(q8,10),(uj,7),(ui,7),(qt,8),(rZ,9),(uk,4),(rK,4),(qL,4)]&&a9 nz 0x20 0x20 12 mr)&&a9 pn 0 0 7 [])&&a9 uQ 0x820 0x862 9 [(pF,7),(pn,8)]))&&(((a9 sy rc 0x921862 11 [(sx,9),(uQ,10),(qp,10),(pF,7)]&&a9 pa o2 0x25965862 9 [(px,7),(ul,8),(pd,4),(sG,4),(og,4)])&&a9 sy uW 0x9e79e79248618a2 11 [(um,9),(pt,9),(qp,10),(pa,10),(pF,7),(rD,7),(nq,4),(qf,4),(pd,4),(og,4)])&&a9 tN oZ 0x218a2 10 [(sv,8),(uo,8),(sM,9)])))&&((((((a9 qD 0x20 0x1f 11 [(59055800375,12)]&&a9 qS 0x20 0x1f 11 [(qD,12)])&&a9 qS 0x20 0x20 11 [(tN,11)])&&a9 oy 0x20 0x1f 12 [(rm,13)])&&(((a9 ot 0x20 0x1f 12 [(oy,13)]&&a9 nz 0x20 0x20 12 [(qS,12)])&&a9 nz 0x20 0x20 12 [(sy,12)])&&a9 qu 0x20820820820820820820820 0x279e79e38e3924861861862 11 [(pQ,9),(rY,10),(nG,10),(tf,10),(rx,10),(qb,10),(sN,7),(oa,7),(up,8),(40359055360,8),(sO,8),(sH,4),(qf,4),(oO,4),(4457536,4)]))&&(((a9 pV 0 0 11 []&&a9 oz 0x20 0x20 12 [(pV,12)])&&a9 oz 0x20 0x20 12 np)&&a9 oy 0x20 0x1f 12 [(oz,13)]))&&(((a9 oR tR 0x249238e1861 11 [(qj,10),(57996438912,10),(54774414528,10),(rL,8),(sK,8),(rI,7),(nY,7)]&&a9 qO 0x20 0x1f 12 [(qk,13)])&&a9 oC 0x20 0x1f 12 [(qO,13)])&&a9 oP 0x20 0x1f 12 [(oC,13)])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cJ:(((((((((a9 oP 0x20 0x20 12 nl&&a9 qm 0 0 8 [])&&a9 rS 0x20 0x1f 7 [(159744,8)])&&a9 pw 0x20 0x1f 7 [(rS,8)])&&(((a9 pw 0x20 0x20 7 [(rM,7)]&&a9 ru 0 0 8 [])&&a9 ru 0x20 0x20 8 [(pw,8)])&&a9 r4 0x20 0x21 8 [(rM,7)]))&&(((a9 pW 0 0 5 []&&a9 qs ts 0x9249a6861863 10 [(rM,7),(qm,9),(ru,9),(r4,9),(195,4),(pk,4),(pW,6),(pY,6)])&&a9 oC 0x20 0x20 10 [(qj,10)])&&a9 oY 0 0 6 []))&&(((a9 oC o2 0x239249a6 10 [(pk,4),(qI,4),(px,6),(pY,6),(oY,7)]&&a9 oa 0 0 5 [])&&a9 q9 0 0 4 [])&&a9 rv 0x20 0x24 8 [(pk,4)]))&&((((((a9 nx 0x20 0x20 13 [(oP,13)]&&a9 qo 0x20 0x22 9 [(sL,7)])&&a9 td 0x820 0x8a2 9 [(qJ,7),(uq,7)])&&a9 tk tu 0x278e4924921861 11 [(qo,10),(td,10),(58888031670,10),(uq,7),(sL,7),(st,7),(qJ,7),(41439725990,8),(sP,4)])&&(((a9 tk 0x20 0x20 11 [(qC,11)]&&a9 pH 0x20 0x1f 12 nj)&&a9 pH 0x20 0x20 12 [(tk,12)])&&a9 tO 0x20 0x1f 11 np))&&(((a9 rq 0x20 0x1f 11 [(tO,12)]&&a9 sA 0x20 0x1f 11 [(rq,12)])&&a9 sA 0x20 0x20 11 [(ol,11)])&&a9 pl oZ 0x25862 9 [(oh,7),(qr,8),(nq,4)]))&&(((a9 sA r6 0x269a79e79e79e38e4924861861 11 [(pl,10),(ol,10),(rv,10),(ur,10),(ut,7),(uu,7),(87381,7),(qr,8),(sQ,8),(1300,4),(uv,4),(nq,4),(rH,4),(1105,4),(sP,4),(51539804208,5),(18253612113,5)]&&a9 oR 0x20 0x20 11 ni)&&a9 oP 0x20 0x20 12 [(sA,12)])&&a9 oh 0 0 5 [])))&&((((((a9 ny 0x820 0x861 7 [(oh,6),(nt,6)]&&a9 ol ts 0x861861861861 9 [(ny,8),(sQ,8),(uw,8),(ux,8),(uy,8),(rC,8),(pE,8),(qZ,8)])&&a9 pa o2 0x248e5961 9 [(pn,8),(qL,4),(qI,4),(px,6),(54539059200,5)])&&a9 qE 0x820 0x8a2 9 [(pr,7),(pW,7)])&&(((a9 tI 0x20 0x1f 10 [(uZ,11)]&&a9 qB 0x20 0x20 10 [(qE,10)])&&a9 pa o2 0x24965961 9 [(ul,8),(rJ,4),(pd,4),(uh,4),(ub,5)])&&a9 qB 0x20 0x1f 10 [(qE,11)]))&&(((a9 pf o2 0x228a28a2 8 [(pW,6),(822086769,6),(qe,6),(pX,6),(rd,6)]&&a9 tm 0 0 5 [])&&a9 pa oZ 0x228a2 8 [(rd,6),(tm,6),(px,6)])&&a9 qc 0x20 0x20 6 [(pX,6)]))&&(((a9 qB rN 0x23924924924921861 10 [(pf,9),(pa,9),(qE,9),(pX,6),(qe,6),(20401095891,6),(52613352561,6),(px,6),(rd,6),(tm,6),(qc,7)]&&a9 oR 0x20 0x20 10 [(nG,10)])&&a9 tn 0x20 0x24 8 [(qL,4)])&&a9 uR 0 0 6 [])))&&((((((a9 qF tu 0x239659a18628a2 10 [(tq,8),(40349206885,8),(40349356069,8),(ou,9),(tn,9),(rK,4),(tW,5),(oX,5),(uR,7)]&&a9 so o2 0x25961862 9 [(sN,7),(rF,8),(pw,8),(qf,4),(pk,4)])&&a9 qF 0x20 0x20 10 [(so,10)])&&a9 uS 0 0 8 [])&&(((a9 uT 0 0 8 []&&a9 tp 0x20 0x20 9 [(uT,9)])&&a9 tp 0x20 0x20 9 [(uS,9)])&&a9 uU 0x20 0x1f 9 [(tp,10)]))&&(((a9 rP 0x20 0x1f 9 [(uU,10)]&&a9 rP 0x20 0x20 9 [(ps,9)])&&a9 qF 0x20 0x20 10 [(rP,10)])&&a9 qF 0x20 0x1f 10 nd))&&(((a9 qF tu 0x249249249218a2 10 [(uw,8),(pw,8),(ou,9),(rM,6),(nv,6),(pF,6),(sN,6),(qH,6),(pp,6)]&&a9 ot 0x20 0x20 10 [(oy,10)])&&a9 ot 0x20 0x20 10 [(rx,10)])&&a9 nz 0x20 0x1f 11 mr)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cK:(((((((((a9 nz 0x20 0x20 11 [(ot,11)]&&a9 pV 0 0 10 [])&&a9 oz 0x20 0x1f 10 [(pV,11)])&&a9 oy 0x20 0x1f 10 nf)&&((a9 pA 0x20 0x1f 10 mq&&a9 pA 0x20 0x20 10 mz)&&a9 nz 0x20 0x20 11 [(pA,11)]))&&((a9 rx o2 0x259618a2 9 [(uo,7),(sI,7),(qi,8),(uv,4),(uf,4)]&&a9 ot 0x20 0x1f 10 mq)&&a9 pl oZ tU 10 [(sv,8),(ny,9),(tS,9)]))&&((a9 oC 0x20 0x1f 11 nh&&a9 nz 0x20 0x1f 11 nn)&&a9 ry tY 0x9e78e4863 11 [(uz,8),(q8,10),(sR,7),(qr,8),(rH,4),(rJ,4)]))&&(((((a9 ry tY 0x9e78e48a3 11 [(qM,8),(20724842515,9),(sR,7),(20406153235,8),(pk,4),(rK,4)]&&a9 tq 0x820 0x921 8 [(qM,7),(qI,4)])&&a9 sw 0x20 0x24 8 [(pk,4)])&&((a9 ry 0x820820820820820820820 0x9e79e79e79e2924921862 11 [(tq,9),(q8,10),(uA,10),(uz,7),(sR,7),(qM,7),(sw,9),(qI,4),(pk,4),(uk,4),(rJ,4),(rK,4),(qL,4),(rH,4)]&&a9 nz 0x20 0x1f 11 [(ry,12)])&&a9 nz rN 0x259659659628e38e3 11 [(sM,8),(22900985877,8),(ny,8),(sO,8),(pa,9),(r3,6),(pF,6),(sF,6),(qH,6),(uj,6),(qM,6)]))&&((a9 sB 0x20 0x20 8 [(rB,8)]&&a9 r4 0x20 0x21 8 [(pY,7)])&&a9 qs tY 0x9a18628a2 10 [(rC,8),(pw,8),(rz,8),(sB,9),(r4,9),(pk,4)]))&&((a9 pJ 0x20 0x1f 11 [(s9,12)]&&a9 pL 0x20 0x1f 11 [(pJ,12)])&&a9 pL 0x20 0x20 11 [(qs,11)])))&&(((((a9 pJ 0x820 0x8a2 10 [(rL,8),(qc,8)]&&a9 pJ 0x20 0x20 10 [(qb,10)])&&a9 uV 0x20 0x1f 11 ng)&&((a9 rp 0x20 0x1f 11 [(uV,12)]&&a9 pL 0x20 0x1f 11 [(rp,12)])&&a9 pL 0x20 0x20 11 [(pJ,11)]))&&((a9 rp 0x20 0x20 10 [(uA,10)]&&a9 pJ 0x20 0x1f 11 [(937168320,12)])&&a9 pL 0x20 0x20 11 [(rp,11)]))&&((a9 ro 0x20 0x1f 10 [(qz,11)]&&a9 sB 0x20 0x1f 10 [(ro,11)])&&a9 qs 0x20 0x1f 10 [(sB,11)])))&&(((((a9 qs 0x20 0x20 10 [(r4,10)]&&a9 qs 0x20 0x20 10 [(ru,10)])&&a9 tP 0x20 0x1f 9 my)&&((a9 tP 0x20 0x20 9 [(qC,9)]&&a9 qb 0x20 0x20 8 [(rB,8)])&&a9 pJ o2 0x248e28a2 9 [(rL,7),(qc,7),(pv,7),(sJ,6),(rT,5)]))&&((a9 pJ 0x20 0x20 9 [(qb,9)]&&a9 pL 0x20820820820820820820820820820820 0x259659659659659659618628a28a38e3 11 [(rB,8),(rC,8),(pw,8),(ru,9),(qm,9),(pf,9),(qC,9),(tP,10),(pJ,10),(uB,6),(pr,6),(sJ,6),(rI,6),(qg,6),(rA,6),(872418612,6),(sD,6),(145635,6),(87381,6),(pX,6),(qM,6)])&&a9 pH 0x20 0x20 11 [(qB,11)]))&&((a9 oN 0x20 0x1f 14 [(nx,15)]&&a9 oN 0x20 0x20 14 [(nx,14)])&&a9 oN 0x20 0x20 14 [(33814345695,14)])))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cL:(((((((((q3 0x8064d60e75134e sC oX ki ki&&q3 0x10140d719 tQ pB ki ki)&&q3 0x8c01017417cc650051318898 nt ow ki ki)&&q3 0x68e710751 oh qv ki ki)&&(((q3 0x8010160e650751 213044 oX ki ki&&q3 0x80206698 qe pp (B 1836) (B 2028))&&q3 u6 630458688 se (B 1957) mb)&&q3 0x48c4cd5d1 596379840 rT (B 1829) (B 1833)))&&(((q3 0x4c75085cb44e2c875a s8 s6 (B 1763) (B 2025)&&q3 u6 qg pg kk kk)&&q3 0x8020650c4cd30e5d160d64e75138d 587348195 qV kk kk)&&q3 0x64d68e751 647498150 qV kk kk))&&(((q3 0x8020648d60e65150d74d351 uc qV kk kk&&q3 0x206512 qh oO kk kk)&&q3 0x4825c5086188148 2340 oO kk kk)&&q3 0x48c5d1 rb oO kk kk))&&((((((q3 0x10068164260074508d04e01015135039089e81f tS rO km ki&&q3 0x8010164060174504e01015181e89f7de oh ow km ki)&&q3 0x300445 qf og km ki)&&q3 0x40044589e nq og km ki)&&(((q3 0x10060164268074540c00d04e08c1513133543964574d6516 rz pB km ki&&q3 0x6817020447458078888cb08d10e1511ce20d2d134e sD qv km ki)&&q3 0x70268474588880a8cb10e09015120e2902d1390 216372 qv km ki)&&q3 0x2022842c58828048c510e090151714696757396414457516 rA qv km ki))&&(((q3 0x8060164074500d04e15134e sC oX km ki&&q3 0x2002c1385600001745151654057457 tT oX km ki)&&q3 0x8010164060174504e010151 213044 oX km ki)&&q3 0x1802022842c57808828048c500c10e090151312414396457516 rB ny km ki))&&(((q3 0x2002822c450538080208458c4408d014040088c1175de31e qG ny km ki&&q3 vc rC ny km ki)&&q3 vd pw ny km ki)&&q3 0x1802012c57806010058cc74e1517d2654057317394454494 qg ow km ki)))&&((((((q3 sS qi rh ky ki&&q3 0x3004014444857c06410448c57561578985845c0 pt pn ky ki)&&q3 0x78688820a8cb48c5105d12a0 nY oQ ky km)&&q3 sS 56922427392 ny ky ki)&&(((q3 ve qG ny ky ki&&q3 0x2002822c45057803020045825ce6907118c544214e89040211d382 rt ny ky ki)&&q3 0x4004815025855cd340001045719 pu pB ky ki)&&q3 0x2002812c57807c18c560e650751014056157 rA ow ky ki))&&(((q3 0x2002812c57807c18c501405615751859961a65c5da69c sE ow ky ki&&q3 0x1802812c57807c18c501205615749965c59c5dc pX ow ky ki)&&q3 0x2002c57808c5014157 qh og ky ki)&&q3 0x70068104260474509989e81f pn rh kv ki))&&(((q3 vf qi pn kv ki&&q3 0x1006016426807454cc50d58e5d1701002042 r7 pB kv ki)&&q3 0x10068164260074570089e81f 58888028214 rO kv ki)&&q3 0x5005815c564060174568170081e89f7de r3 ow kv ki)))&&((((((q3 0x70074589e pd og kv ki&&q3 0x5005815c5640601745681700 tV oX kv ki)&&q3 0x64060110268274548c4cd58e5d134c702 qt pB kv ki)&&q3 0x70068100204474511809989e81f79f ow qv kv ki)&&(((q3 0x80101640601745681700 872415284 oX kv ki&&q3 0x80601640745681 tW oX kv ki)&&q3 0x4800814c15c530638744b00604714b7868078cb sF pr kl kk)&&q3 0x30038144550678780b8d34c61871cb tX pr kl kk))&&(((q3 0x7867c78cb px pr kl kk&&q3 0x4805c500614b7868cb og oO kl kk)&&q3 0x4004825855c678888b00c8ce08c15139144618820b rD pg kl kk)&&q3 0x38650a80b490791897 qG qW kl kl))&&(((q3 0x30010238244540678888b8c208618820b nt pg kl kk&&q3 0x30634744b4864c75cb7867c78cb pF pr kl kk)&&q3 0x40644b4865cb8868cb nq oO kl kk)&&q3 0x28258488508650680b18e49079111014e390417 pE qW kl kl)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cM:(((((((((q3 sS qZ qW kl kl&&q3 0x30040238444578688880a8cb4805845025c5 ol nG kk kl)&&q3 sS ol nG km km)&&q3 0x3004020844457868888cb10e18e20e2ce pg nt kg kg)&&(((q3 0x40044589e og nq kg kg&&q3 0x8868cb40c18c2cc rb nq kg kg)&&q3 0x2803024057864488008cb002085148888 oQ nv kg kg)&&q3 0x4004458868cb 2145 nq kg kg))&&(((q3 0x40c89e qf nq kg kg&&q3 0x4024458888cb 2340 nq kg kg)&&q3 0x8020164004560500b74e1512d1391 pP oX km ki)&&q3 0x60070474540c10089e tZ nt kg kg))&&(((q3 0x4805845c5 rD nt kg kg&&q3 0x710751 pd nq kg kg)&&q3 0x1812823052014074811c250558d60e4c25d108170174504d151 835132480 qV kk kk)&&q3 0x18230520260208574e151391 ua pP kg kg))&&((((((q3 0x1802042c57808848c500c10e390151312414457 qg nt kg kg&&q3 0x8888cb2102d1414457 qh nq kg kg)&&q3 0x5025c5 tT pP kg kg)&&q3 0x1824852025c260e751085 562300992 pP kg kg)&&(((q3 u6 nY nv kg kg&&q3 vg rt pE kg kg)&&q3 0x8868cb1902d1412457 oO nq kg kg)&&q3 sS nG ol kg kg))&&(((q3 0x1802012c248568038150c5cd78181164534c04c7588c544015860c300 rn pB kv ki&&q3 0x70060168474500c04e1101514123134d4396457499 qt pu kg kg)&&q3 0x4905d189e sG nq kg kg)&&q3 0x10238244570874b8828c508814b ub pP kg kg))&&(((q3 0x30040244578688800a8cb08a14a20a2a0 nv oQ ki km&&q3 0x712653616757496 13369344 qA (B 951) k8)&&q3 0x4864c75885cb60c64d70e7512c618844c30e sq rS (B 935) lw)&&q3 0x60170268474504c08e1101514d2312414396457652594 r7 pu kg kg)))&&((((((q3 0x80206512698 qC pf kk kk&&q3 u7 qo pc kl kl)&&q3 0x4805845c5 um pt kg kg)&&q3 0x4805815025c540d00d04d14d719 pB pu kg kg)&&(((q3 0x60170268474504c48d58e5105d108d313113153 rz pu kg kg&&q3 sS tQ pu kg kg)&&q3 u7 pc qo kg kg)&&q3 0x401802c22051c064c68e75144e pp pg lh kk))&&(((q3 0x2c05c18c248778804709451f rE nY lh kl&&q3 0x2c08c25c5788480094 nv nY lh kl)&&q3 0x2c05c18c200604808661265468819249478851f qH nY lh kl)&&q3 0x7867c78cb qe ow ki ki))&&(((q3 0x807c77888cb1d861a2da pp ow ki ki&&q3 0x3004414027868c788800a04b08a1ca20b2df2a0 rE oQ lg km)&&q3 0x30044140200604a08b60664b68a7868cb88a2df2a07e0 qH oQ lg km)&&q3 vh pp nt lg km)))&&((((((q3 0x2c018104220560264574078c7ce8d1442305380 ow pg lq kk&&q3 0x2c01810422051420071c260c64e75144c30e qe pg lq kk)&&q3 0x2c00811c11852017928138d75d2 nv pr lq kk)&&q3 0x8c044104478630700b1871d02c489841911d619 qe nt kn kg)&&(((q3 0x8c044104460c65074488c31f ow nt kn kg&&q3 0x2c01418c260664868000878809f qH nv kn kg)&&q3 0x8c02c244578618800a3021502108902a0810 nv oQ kn kg)&&q3 0x2c01418c200778809f rE nv kn kg))&&(((q3 vh pp nt kn kg&&q3 0x8c0441886407007 195 nq kn kg)&&q3 0x8c044101089e41f qI nq kn kg)&&q3 0x4418c24078880470871c8 390 nq kn kg))&&(((q3 0x8c04415c474500c0501101526567d079831649c61c89c59c pn pt lc ky&&q3 0x78c7cd80e8908d138c30d450 re qz (B 2815) kz)&&q3 0x64060170274468500c04d08e110151352313414456397516597 qk qn (B 3062) lx)&&q3 0x1011412872c7 3445 2535 (B 3004) ll)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cN:(((((((((q3 0x80206 3315 3510 (B 2876) ly&&q3 0x1442ca 1495 2535 (B 2620) ll)&&q3 0x4805025845c52062ca80c78e8d0891080144 nG ol li kk)&&q3 0x1011412872c7 3445 2535 ly ll)&&(((q3 0x4805025845c51464488ca08c810784 nG ol ks kg&&q3 0x4803027841855c54488ca502810116 ol nG ks kg)&&q3 0x2805025855c61482c08c00021887888880a0 qJ nv ks kg)&&q3 0x1802042c54401448c440c10e38c880312014797497 qg nt ks kg))&&(((q3 0x2803024051464488c0806012796197496597 oa nv ks kg&&q3 0x3027840851464488ca210290420 uu nt ks kg)&&q3 0x1823047851424488ca084810 uy pE ks kg)&&q3 0x4008844468ca106 1105 nq ks kg))&&(((q3 0x4468cb40c18c88c2cc rb nq ks kg&&q3 0x4488ca210290414896516 ug nq ks kg)&&q3 0x4468cb1902d0412897497 oO nq ks kg)&&q3 0x4488cb2102d0414897517 qh nq ks kg))&&((((((q3 0x4488ca210290420 sP nq ks kg&&q3 0x28070278560618880b68889d745 22900901184 se (B 2701) mb)&&q3 0x1813027851418c744880d rF sn kr kl)&&q3 0x1812823054418c71482c24023487c804e1c278e808088222 ud sn kr kl)&&(((q3 0x2062ca80c7cd78e8d04115125d6462 24702186944 rr kr kr&&q3 0x2062ca58c78d7ce8115125cc88c38d311 ue pv kr kr)&&q3 0x1c02012822c54805c15024c5640685702741 905973120 tg lz lm)&&q3 0x1801c12022842c55c04815825044c5601645684702740141001 su qk (B 3885) lr))&&(((q3 0x78148218404408810b8cd5ce2d0348813216 pY nY lj kl&&q3 0x78148218404408810b8cd5ce2d03483944147d4814222 qK nY lj kl)&&q3 0x48c4cd50e5905d140e 14417920 qz kz kz)&&q3 0x1c00814c104530638044b2c65c01467928068c0192 sF pr ln kk))&&(((q3 0x2c02011850058cc80d79131235445751f pF nY ln kl&&q3 0x30644b2c67928d75d2 qf oO ln kk)&&q3 0x30634738840a44b2c68d27d3814896797497 ro rV (B 4019) ld)&&q3 0x8818c278404608a10b34c40c44e7cb28b2e0 qK oQ lk km)))&&((((((q3 0x8818c278404608a10b34c40c44e2932d41964d4516 pY oQ lk km&&q3 vi r5 nt lk km)&&q3 0x8014438c7cd78c8d08915125d680c pc qp lu kl)&&q3 0x80020410530638540b8c61a2 22548664341 nv ko kg)&&(((q3 0x4078000218410534538840b8c51487c2802222 qK nv ko kg&&q3 0x8cc44e31089e420 sH nq ko kg)&&q3 0x4078000218410534538840b8c51488130942164d4 pY nv ko kg)&&q3 vi r5 nt ko kg))&&(((q3 0x8040088410538c44c8c014c81e31e oh nt ko kg&&q3 0x30038240548650858b8c01422c28060880061a2 sI nv ko kg)&&q3 0x4065877c880b88c1cd18e2ce2118d23533144533974975d4 oY pv lj kr)&&q3 0x40288444e8c208e rH nq ko kg))&&(((q3 0x4004458c089e nq og ko kg&&q3 0x8814028cd44e04208e34e pk nq ko kg)&&q3 0x44e8d0414896516 uf nq ko kg)&&q3 0x30638840a44b2c618875861a 889409536 ti lf lp)))&&((((((q3 0x30634738840a44b2c618875861a qn su (B 3947) lz&&q3 0x1802842c57800043054855905d18c5150884 52626197568 nt kt kg)&&q3 0x1802842c57803040054845905d18c445015089841c11d61c pX nt kt kg)&&q3 0x88640b18b2d18d2457497 oO nq kt kg)&&(((q3 0x2805025855c614808b68c70e75118844c30e sE pg md kk&&q3 0x50658a5cb8c678a88b80a2ca18a 55848206336 te me ld)&&q3 0x50668a80b8d22c65d675679818a49c616896 qi pQ (B 3767) ld)&&q3 0x4805025845c578618800a30b80b20e0903918ca2d0144444884290 nG ol kt kg))&&(((q3 0x30038240548650858b8002020858c62c579819a01c69c sJ nv kt kg&&q3 0x2002842c57803040053848841118d4456157517 rA nt kt kg)&&q3 0x30638840a44b80650a68b8d22ca5d675679818a49c616896 rx qq kt kg)&&q3 0x4805025c578800b8c2 nY nv kt kg))&&(((q3 0x2002842c57803040055045905d18c445015089a41c11d69c sE nt kt kg&&q3 0x28030238578618840b80220508b8d22d4156496 rI nv kt kg)&&q3 0x88840a20a2918d4456516 ug nq kt kg)&&q3 0x4905918d089841c uh nq kt kg)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cO:(((((((((q3 0x88840b20b2d18d4457517 qh nq kt kg&&q3 0x2864c75c848650b58c64d68e71174618c44e30e89e8e0 58902187392 rr k6 kr)&&q3 0x5c64c728848850b58c60d64e7112c874818c20c44d34e30e qc pv k6 kr)&&q3 0x5c64c728850848b58c78d7ce8918c820c44d34e sK pv k6 kr)&&(((q3 0x30634738840a44b1c62c67d28d38148967974974d7 ro rV mf ld&&q3 0x4803027846050020901111506968175d04568dc rh pt kp kg)&&q3 0x50c6908117966174508dc qi pt kp kg)&&q3 0x698719758 uY qA (B 3695) k8))&&(((q3 0x75a uX qA (B 2607) k8&&q3 0x48018130278460500104a08b10b15065168a7d68175d02d144a8dc58a qD rY kp kg)&&q3 u7 qo pc kp ko)&&q3 0x7810421841054854c858b08580820b1588d92dc65c rd nv kp kg))&&(((q3 0x48078118460500404810b50b81314b2166975cb8d94cb2dc65c qt rn kp kg&&q3 0x4008810514588d9 qL nq kp kg)&&q3 0x4008841114588dc rJ nq kp kg)&&q3 0x7107518d0 pd nq kp kg))&&((((((q3 0x48050458560c6907113047851444508d0420 ui nt kp kg&&q3 0x4078000218410564568870b8c51487c2802222 sL nv kp kg)&&q3 0x407800021841054c550858b80508820b8d915a2dc65c uj nv kp kg)&&q3 0x40288411145a8dc uk nq kp kg)&&(((q3 0x8814020420918d945a65a rK nq kp kg&&q3 0x48078118500504814b50c80d21130b34b4578df7cb pF nY (B 3935) kl)&&q3 vj qp pc (B 3935) ko)&&q3 0x70074460500610a14b28c2d01913124164578968d77925925d2 um pQ kx kt))&&(((q3 0x30640a44b2862c67127566178978d2796 pt pQ kx kt&&q3 vj qp pc kx ko)&&q3 0x7810421854854c85cb08580820b8df7cb px nv kx kg)&&q3 0x48078160418500504810b5058136962174cb7dd8dd88b74b ul rn kx kg))&&(((q3 0x710751891 pd nq kx kg&&q3 0x4905d189145e sG nq kx kg)&&q3 0x40088515145e og nq kx kg)&&q3 0x78104218530534844b08580820b8df7cb pF nv kx kg)))&&((((((q3 0x4805845c5010791885 rD nt kx kg&&q3 0x400445785885 nq og kx kg)&&q3 0x40c89145e qf nq kx kg)&&q3 0x40060268570678880b08c14e89138c44c306 uo pg la kk)&&(((q3 0x2802012c21840040846126546967175925d289e81f8df sM qW la kl&&q3 0x70068164260474500404289e81f 59055800375 oz (B 1759) kz)&&q3 0x4864c750858a5cb2862c889e8e0 rm rV me ld)&&q3 0x44630a40b18a28b8d27968975d849c59d pQ pt ku kg))&&(((q3 0x1802812c23044056808016447c50517128961177584574808c015861e59e rY qD ku kp&&q3 0x4805025845c514610808a00b8cc88e810791 nG ol ku kg)&&q3 0x44638840a30b7928148968d77585d2 tf qb ku kg)&&q3 0x30638840a44b2c68d2814896797758 rx qq ku kg))&&(((q3 0x44638840a30b8d2814896797758497 qb tf ku kg&&q3 0x1802042c51408cc88e390791420 sN nt ku kg)&&q3 0x28030240514644808000b8cb8067882d2216197496597 oa nv ku kg)&&q3 0x18230448514210808a50b8c888e8105912ca21145e up pE ku kg)))&&((((((q3 0x30638844b2c68d2814797758 40359055360 rn ku kg&&q3 0x30248450558860a68b2c220e2907118c480588e45038215e09e11e sO pE ku kg)&&q3 0x8cc88e31039145e420 sH nq ku kg)&&q3 0x8cc31089145e qf nq ku kg)&&(((q3 0x44640b18b8d2897497 oO nq ku kg&&q3 0x44640a18a8d2896496 4457536 nq ku kg)&&q3 0x78c7cd80e8908d144c30e390 re qz (B 3903) kz)&&q3 0x60064168270474578c7cd80e8908d114000104208444c30d34e390 oz si mg mh))&&(((q3 0x4864c750858a5cb40c44e2862c889e8e0 qj rq k6 kr&&q3 0x2864c75c848650b40c44e58689e8e0 57996438912 rr k6 kr)&&q3 0x5c64c728850848b8cc7cd40e80e79158888e 54774414528 rr k6 kr)&&q3 0x2864c75c848650b40c44e586 rL pv k6 kr))&&(((q3 vk qk qn mi lf&&q3 0x8038180018440788800c30d78135f 7516221895 qr kj ko)&&q3 0x801412062c780c8cd78e30e34e rM nv kj kg)&&q3 0x64c70d60e75130e34e 159744 qA kz k8)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cP:(((((((((q3 0x4004418868c7 195 nq kj kg&&q3 0x4414028cd88e04234e pk nq kj kg)&&q3 0x8034638740a1c6512 pY pW kj kj)&&q3 0x801442062ca78c7cd80e8908d15125d638c450 59070221815 qs kj kj)&&(((q3 0x40044189e8df qI nq kj kg&&q3 0x1445c67877ca8d65861871ca px pW kj kj)&&q3 0x38634744840b50c4c75c618b5888127c78cc1c888b2d2312 pv oY kj kj)&&q3 0x80c7cd30e8d08915125d639e 54774411264 oY kj kj))&&(((q3 0x7c788880a8cb4cd58e5105d120a rL oY kj kj&&q3 0x5c64c758850a8cc7cd88e81019120a31145e ud oY kj kj)&&q3 vl rF oY kj kj)&&q3 0x44634738840a1871c820a8d27d38148964975de ue oY kj kj))&&(((q3 0x8867c78ca80b18d1ce2902d141235349445639759e4d7 sK oY kj kj&&q3 0x38650a78b28c2d0811412456897592 sI oa kh kh)&&q3 0x2062ca50c8108918d248c5d6310 qJ oa kh kh)&&q3 0x5c658820a48b50c79081128c8cc450 nY oa kh kh))&&((((((q3 0x2062ca48d58e79150d7cd5ce88e391 20406076608 q9 kj kj&&q3 0x4075887cb1cd88e2cd2113538d4397 53700403200 q9 kj kj)&&q3 0x5865c848a20b40c44e2d4 rI oa kh kh)&&q3 0x44634738818b2cc7937d48175d34d4 7516221888 q9 kj kj)&&(((q3 0x38650a78b48c5868105d140a8c618b tX oa kh kh&&q3 0x20644630a40b38a5ca48b58680b8868ca ut oa kh kh)&&q3 0x1412c78df rE nv kj kg)&&q3 0x801442062ca48d78e7d089150d8cd5d6350 qE qm kj kj))&&(((q3 0x801442062ca80c7cd30e8d089139e qX rv kj kj&&q3 0x4414028c78880421c8 390 nq kj kg)&&q3 0x1442ca48c4cd591 145635 pW kj kj)&&q3 0x80206512 uB pW kj kj))&&(((q3 0x8034638740a1c67d28138964d2 qK pW kj kj&&q3 0x1007810021826052827c70481c264b8130942166974c58cb1572dc516 qC ou k7 kn)&&q3 0x2012c21840440846526947175125d27de81e8de7a2 sL nY la kl)&&q3 0x2865c848650b58689e8e0 qJ nY la kl)))&&((((((q3 0x2c21842050845c548a50410a14a89e8e0 uq nY la kl&&q3 0x14058170288050768808a80b1d22132922c17584996130197938d34df641 58888031670 q8 la kp)&&q3 0x2002816857067475c04814cb80188b8c00060472c7187 st pr la kk)&&q3 0x5c12c244504648718830214d64e68d7477d38148c850e20d387 41439725990 pv la kr)&&(((q3 0x2065c648a28b80b886 sP oO la kk&&q3 0x44634738840a30b18b8d27d3814896797758 qP ot (B 3775) lv)&&q3 vm ol nG li kl)&&q3 0x78c7cd80e8908d138c450 re qz mj kz))&&(((q3 vn ol nG (B 3039) km&&q3 vn ol nG lu kl)&&q3 0x8014438c78c8d089180c oh nt kq kg)&&q3 0x8014480c7cd78e8d0411462 qr ps kq kg))&&(((q3 0x4004458c0785885 nq og kq kg&&q3 vm ol nG kq kg)&&q3 0x801442062ca38c7cd78c8d089180c rv qX kq kg)&&q3 0x801442062ca80c7cd78e8d0411462 ur so kq kg)))&&((((((q3 0x2803824054467888c080b1822c5202882005142 ut nv kq kg&&q3 0x4003024440858867888ca185200284100020 uu nt kq kg)&&q3 0x801442062ca80c78e8d030e 87381 nv kq kg)&&q3 0x801442062ca80c30e8d089139e sQ pE kq kg)&&(((q3 0x4024448888ca 1300 nq kq kg&&q3 0x88e8d0391420 uv nq kq kg)&&q3 0x40244488e8c208410e rH nq kq kg)&&q3 0x4004448868ca 1105 nq kq kg))&&(((q3 0x8888ca210291420460 sP nq kq kg&&q3 0x10244238540888b8c52c8202142 51539804208 pP kq kg)&&q3 0x801442062ca78e891 18253612113 pP kq kg)&&q3 0x4805025845c58867888ca80b28c18e2d0211400302444385 nG ol mk km))&&(((q3 0x8014480c30e8d089139e nt oh kh kh&&q3 0x40018288538208a80b791 sQ ny kh kh)&&q3 0x3000021847854441488cb40210e20288e3820a02e0 uw ny kh kh)&&q3 0x3027841854488ca810 ux ny kh kh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cQ:(((((((((q3 0x1802022842c510014240c44e89e8e0 uy ny kh kh&&q3 vc rC ny kh kh)&&q3 0x20040288410538080a08b28c4408cb1402de780 pE ny kh kh)&&q3 0x4003024443858867888ca80b1822052802c4105005142 qZ ny kh kh)&&(((q3 0x4805025845c510614800a08b40c44e89e8e0 nG ol kh kh&&q3 0x4004418988d9 qL nq kj kg)&&q3 0x58764870b74d7ce8913538d44473971c82134d7 54539059200 q9 kj kj)&&q3 0x4807811855c58c70085088130482051d3 pr nY kr kl))&&(((q3 0x4807811845c48c70082ca04a5088131082161d6 pW nY kr kl&&q3 0x2c71ca7988d97dc89d65c71d uZ sr lz ld)&&q3 0x70060174468500c04e1101514123134d44563977977d68948d25974975d4 ul pu kq kg)&&q3 0x4004448988dc rJ nq kq kg))&&(((q3 0x7107518d0891 pd nq kq kg&&q3 0x4905918988dc uh nq kq kg)&&q3 0x10244238570874b8858c22c8 ub pP kq kg)&&q3 vo qE pf li kk))&&((((((q3 0x2ca7987d98dc89d71d uZ sr (B 3053) ld&&q3 0x7811026021850457c72886481cb0928136962174d75dd8cb89d qE ou ku kn)&&q3 0x4805815c42872c700704c1101d1311413 pW oa kh kh)&&q3 0x40000238444588680a8cb1842822c511809c15d61c 822086769 oh kh kh)&&(((q3 0x4003810020444458868078cb1841c22c511809915d619 qe oh kh kh&&q3 0x1822842c58828048c548e5905d140e11809c15d pX oh kh kh)&&q3 0x4805815c400604a10b4cc61065130640644a70b rd oa kh kh)&&q3 0x4805815c500604a14b4cc7907d13064068ca44b28b px oa kh kh))&&(((q3 vo qE pf kh kh&&q3 0x4003810024440458868078ca1851c228411e09f79f 20401095891 oh kh kh)&&q3 0x4000024443858868ca80b1852822c411e 52613352561 oh kh kh)&&q3 0x8867c780a8cb18d1ce2902d14123534943964575984d951c5dd65c qc oY kj kj))&&(((q3 0x3007810026053427c204e6514458c515a802 tq ps kp kg&&q3 0x70040258568638850b00c0881481912127928177588cc5d8612312 40349206885 pu kp kg)&&q3 0x4803026055020106910901507968175d08dc 40349356069 pu kp kg)&&q3 0x8020150000468510628758118770b6137877c18171532d95d38d9047 ou qC kp kg)))&&((((((q3 0x20138564b685751 tW pP kp kg&&q3 0x8020138560b64575114b oX pP kp kg)&&q3 0x1802042c58804058cc14e020 sN nt ko kg)&&q3 vl rF oY ko ko)&&(((q3 0x80020100438588628710104740b8cc2cd18d30d pw pE ko kg&&q3 0x8cc31089e qf nq ko kg)&&q3 0x803818001442041064078862ca00c30d78144718735f8c7 so ur ks kq)&&q3 0x8014480c7cd78e4508908d0 ps qr kx ko))&&(((q3 0x7927d38148d775861a5d2494 tp rU mg kz&&q3 vd pw ny kh kh)&&q3 0x18148208460510128758820770b6817937c78172d95c18d9053 ou pf kh kh)&&q3 0x2801812c25814875c804240c30d44e08d1ce20e rM oa kh kh))&&(((q3 0x2c02821855c558800248208c15021178c8118d044c40c nv oa kh kh&&q3 0x4805815c500604a14b40d7867ca8cb pF oa kh kh)&&q3 0x1822042c510214240c44e89e8e0 sN oh kh kh)&&q3 0x2c018128200104260c6506917927d68175cc490591450310 qH oa kh kh)))&&((((((q3 0x3814020444458078888cb1c42022c509911a15d65a pp oh kh kh&&q3 0x698719758 uY qA ma k8)&&q3 0x75a uX qA (B 2623) k8)&&q3 vk qk qn lm lf)&&(((q3 0x38060468540c44070089e8e0 uo nt k7 kg&&q3 0x30038240548650858b0801408068c878b20b2c61a2 sI nv k7 kg)&&q3 vf qi pn k7 kj)&&q3 0x44e8e0 uv nq k7 kg))&&(((q3 0x44e8d4896516 uf nq k7 kg&&q3 0x8008c278488500608810a14b50c5ce49059131039041120a2c6 ny qW lh kl)&&q3 0x5c12c21444441074087c250d20e08e38781388d8c14c704d tS qV lh kk)&&q3 0x40030244400608a10b18e2ce89879a8dc61a uz oQ lc km))&&(((q3 vp q8 qX lc kg&&q3 0x1447987d98dc71d762 sR ow lc ki)&&q3 0x40044130200604a08b28b2cd18e34e8988d979a61a65a qM oQ lg km)&&q3 0x8c04411444844cc58d6106417c434c04c79001c890404 20724842515 sk lg km)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cR:(((((((((q3 vq sR nt lg km&&q3 0x3403810024441057cc8023018d04054d25125d605e09e162 20406153235 rl lg lk)&&q3 0x401400028d979a65a rK og lg ki)&&q3 0x8c01412c230634838280608879801919a65a qM nv kn kg)&&((q3 vp q8 qX kn kg&&q3 0x8c05c12c21443063473884028065077d205679849919a01c uA sp kn kg)&&q3 0x8c02c214430638840280679819a01c uz nv kn kg))&&((q3 vq sR nt kn kg&&q3 0x4418c240d88e04d08d34e pk nq kn kg)&&q3 0x8c244409089a41c uk nq kn kg))&&((q3 0x8c044401089841c rJ nq kn kg&&q3 0x4418c205009041989a65a rK nq kn kg)&&q3 0x8c0441010898419 qL nq kn kg))&&((((((q3 0x8c244488e08410e rH nq kn kg&&q3 0x4003813024440456026456807048828057808c410009f00515f sM ny kh kh)&&q3 0x3027846058106918dc 22900985877 ny kh kh)&&q3 0x48050258460500c78e31069109081038410589141c8dc sO ny kh kh)&&((q3 vg r3 oh kh kh&&q3 0x30040244500608a14b48658e38a5cb78680a8cb sF oa kh kh)&&q3 0x5814825c404608a10b4cc51065168a40c44670b286 uj oa kh kh))&&((q3 0x2801812c200140c30d44e612656697592 qM oa kh kh&&q3 0x78148218460504408810b8cd5ce2d075114881321668e356411 rz rn ko kg)&&q3 0x18230448520238280a08b2c44448d0144284414896117517 rB pE ko kg))&&((q3 0x44634738840a30b8d27d3814896797497 sB rq lj kr&&q3 0x3003413824044454c05015c24845857c48008c178588205809915a01c11d61a65d69c71d s9 qO lf lm)&&q3 0x48078100218410530534738840b4c57c70481cb5028052165975d88d915a2dc65c uA sp kp kg)))&&((((((q3 0x38634744840a30b18b20b8127d38d4896797698758497517 937168320 rX lp lf&&q3 0x2c04418c208430778820a28740d88e38d1011d23537d40574d4 ru qX kn kg)&&q3 0x801442062ca80c7cd78e8d05125d631634e416 r4 sp lc kg)&&q3 0x7cc8cd78e81089130e34e390411 qz re k8 (B 2815))&&((q3 0x1802022842c53804423044050841408128d4796897496516597 rB ny kh kh&&q3 0x28088140200410520680738618508b2cc8cd4451d27d3354057493517 ru rv kt kj)&&q3 0x8020664d60e710751352494414454 qm pf kh kh))&&((q3 0x80206512698 qC pf kh kh&&q3 0x7811021826050427c72881c864b0928132166978cb4972dc4d7 pf ou ku kn)&&q3 0x2804014825055871c05cd341002085045719 qb tn kp kp))&&((q3 0x38650a60b40c4466862922d21967175925d2 sJ oa kh kh&&q3 0x20650c4cd30e5d160d64e75138d rT q9 kj kj)&&q3 0x5814825c40462871882c708710c1d02114d0314 uB oa kh kh)))&&(((((q3 0x4805815c528700704c1501d13114134d1 pr oa kh kh&&q3 0x1822042c538244440508c14c8128d4897517 qg oh kh kh)&&q3 0x2022842c58828048c510e090151414396457516 rA oh kh kh)&&((q3 0x40238444588880a8cb2042822c511a09c15d69c 872418612 oh kh kh&&q3 0x3814020444458078888cb08d1cd20d2cd sD oh kh kh)&&q3 0x4805815c528700740d04d1471cd 145635 oa kh kh))&&((q3 0x2802c21845845c848000240c44e08e10e20e 87381 oa kh kh&&q3 0x18020228448510088240000c78e5110858113961568d1456 up ny kh kh)&&q3 ve qG ny kh kh))&&((q3 0x1802022c44858801024028cc14e50280e397017 39738300736 ny kh kh&&q3 0x20040288410538080a08b28c2c06807114408c015d75e 56706993460 ny kh kh)&&q3 0x1802822c448578000230480458e0903918c51514578905c4110 52626398272 ny kh kh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cS:((((((((((q1 ki ob lr&&q1 ki oi ll)&&(q1 (B 1836) oj (B 1580)&&q1 mb oc (B 1836)))&&(q1 (B 2028) oe mb&&q1 ll od (B 2028)))&&(q1 (B 1833) oj (B 1577)&&q1 (B 1961) oc (B 1833)))&&((((q1 (B 2025) oe (B 1961)&&q1 lw od (B 2025))&&(q1 (B 1829) oj (B 1573)&&q1 (B 1957) oc (B 1829)))&&(q1 (B 2021) oe (B 1957)&&q1 (B 2037) od (B 2021)))&&(q1 ml ob (B 2021)&&q1 (B 1827) oj (B 1571))))&&((((q1 (B 1955) oc (B 1827)&&q1 (B 1971) od (B 1955))&&(q1 (B 1979) ob (B 1971)&&q1 (B 1983) oo (B 1979)))&&(q2 (B 1981) (B 1983)&&q1 (B 1891) oe (B 1827)))&&(q1 (B 1907) od (B 1891)&&q1 mm ob (B 1907))))&&((((q1 kz oo mm&&q2 (B 1917) kz)&&(q2 (B 1699) (B 1955)&&q1 (B 1763) oe (B 1699)))&&(q1 (B 1771) ob (B 1763)&&q1 (B 1787) od (B 1771)))&&(q1 lv oo (B 1787)&&q2 (B 1789) lv)))&&(((((((q1 kk oj (B 1789)&&q1 kk oc (B 1917))&&(q1 kk oe (B 1981)&&q1 kk od ml))&&(q1 kk ob (B 2037)&&q1 kk oo lw))&&(q1 kk 63 ll&&q2 (B 1021) k8))&&((((q1 kk pe (B 1021)&&q1 kk pZ ld)&&(q1 km 63 mh&&q1 km od lx))&&(q2 mn kz&&q1 ky oc mn))&&(q2 lr ki&&q1 ky 63 lr)))&&((((q2 lx lx&&Nat.ble 13 14)&&(q1 kv oo lx&&q2 ml kk))&&(q1 kv oi ml&&q2 (B 1999) kv))&&(q1 kl od (B 1999)&&q1 kg oo km)))&&((((q1 (B 1933) pe (B 909)&&q1 (B 1997) oe (B 1933))&&(q1 ld od (B 1997)&&q1 kg oi kk))&&(q1 kg od kv&&q2 ki ki))&&(Nat.ble 7 8&&q1 kg 63 ki))))&&(((((((q2 lw lw&&Nat.ble 9 11)&&(q1 (B 951) od (B 935)&&q1 (B 1015) oe (B 951)))&&(q1 k8 ob (B 1015)&&q2 kk kk))&&(Nat.ble 8 9&&q2 kl kl))&&((((q1 kg pZ kl&&q2 mn mn)&&(Nat.ble 10 13&&q1 ky oo (B 2035)))&&(q2 lr lr&&Nat.ble 12 13))&&(q1 kg ob ky&&q1 kg pe k8)))&&((((q1 kg oj lv&&q1 kg oc kz)&&(q1 kg oe (B 1983)&&q1 kn oe lq))&&(q1 kn oc lg&&q1 kn py ki))&&(q1 kn oj lh&&q1 kn ob lm)))&&((((q2 kz kz&&Nat.ble 10 11)&&(q2 (B 2814) (B 2815)&&q1 lc oj (B 2814)))&&(Nat.ble 11 14&&q1 lc ob (B 3062)))&&(q2 (B 572) ll&&Nat.ble 12 14))))&&(((((((q1 (B 2620) py (B 572)&&q1 (B 2876) oj (B 2620))&&(q1 (B 3004) oc (B 2876)&&q1 ly oe (B 3004)))&&(q1 lc oi ly&&q1 kn pe lc))&&(q1 kn oo (B 4090)&&q1 li 63 ly))&&((((q1 ks pe li&&q1 (B 2701) py (B 653))&&(q1 (B 3725) pe (B 2701)&&q1 (B 3981) oj (B 3725)))&&(q1 (B 4045) oe (B 3981)&&q1 lp pZ (B 4045)))&&(q1 ks od lp&&q2 kr ks)))&&((((q1 lz oe (B 3885)&&q1 kr od lz)&&(q2 (B 3964) kn&&q1 kr 63 (B 3964)))&&(q1 ks oc kr&&q2 mm kz))&&(q1 lj py mm&&q1 km ob (B 2035))))&&((((q2 ld ld&&q1 ln ob (B 4019))&&(q2 (B 3771) ln&&q1 lk oe (B 3771)))&&(q2 (B 3003) ln&&q1 lu oe (B 3003)))&&(q1 ko oc lj&&q1 ko pe lu))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cT:((((((((((q1 ko oj lk&&q1 ko oe ln)&&(q1 ko py km&&q1 lf oc (B 3947)))&&(q1 ko od lf&&q2 (B 4089) ks))&&(q1 ko oi (B 4089)&&q1 md pZ me))&&((((q1 md oe (B 3767)&&q1 kt oj md)&&(q1 k6 oo mf&&q1 kt oc k6))&&(q2 lm kn&&q1 kt 63 lm))&&q1 (B 2607) py (B 559)))&&((((q1 (B 3631) pe (B 2607)&&q1 (B 3695) oe (B 3631))&&(q1 mo oj (B 3695)&&q1 kp oc mo))&&(q1 kp oo lf&&q2 lp ks))&&q1 kp oi lp))&&((((q1 kx oc (B 3935)&&Nat.ble 11 13)&&(q1 la py (B 1759)&&q1 la ob me))&&(q1 kx oj la&&q2 (B 4061) ks))&&q1 kx oi (B 4061)))&&(((((((q2 mh mh&&q1 (B 3887) pZ mg)&&(q1 (B 3903) od (B 3887)&&q1 ku oc (B 3903)))&&(q2 lq kn&&q1 ku 63 lq))&&(q2 k6 kt&&q1 k6 63 mi))&&((((q2 k8 k8&&q1 kj py kz)&&(q1 kj ob k6&&q2 mi mi))&&(Nat.ble 10 12&&q2 kj kh))&&q2 mo kp))&&((((q1 kj od mo&&q1 k7 pZ la)&&(q2 lv lv&&q1 k7 oe (B 3775)))&&(q2 lk ko&&q1 k7 oo lk))&&q2 (B 2941) mj))&&((((q1 li oc (B 2941)&&q2 (B 2911) mj)&&(q1 (B 3039) oc (B 2911)&&q2 (B 2939) mj))&&(q1 lu oc (B 2939)&&q1 kq oo lu))&&q1 kq pZ (B 3039))))&&(((((((q1 kq oi li&&q2 (B 2935) k6)&&(q1 mk oc (B 2935)&&q1 mk 63 (B 3062)))&&(q1 kq ob mk&&q2 (B 3055) kp))&&q1 kq od (B 3055))&&((((q1 kj oi kr&&q1 li od (B 3053))&&(q1 kh oc kj&&q1 kh oe ku))&&(q1 kh py kg&&q1 kh pe kq))&&q2 lf kp))&&((((q2 lp kp&&q1 (B 3983) oc mg)&&(q1 (B 4047) oe (B 3983)&&q1 kx od (B 4047)))&&(q1 kh 63 kn&&q1 kh pZ kx))&&q1 kh oi ks))&&((((q1 kh oo ko&&q1 kh od kp)&&(q1 (B 2623) py (B 575)&&q1 (B 3647) pe (B 2623)))&&(q1 ma oe (B 3647)&&q2 (B 3703) ma))&&q1 k6 oj (B 3703))))&&(((((((q2 mf mf&&q2 lf lf)&&(Nat.ble 11 12&&q1 kj oj ma))&&(q2 lj ko&&q1 kj oo lj))&&q1 k7 oc ma)&&((((q2 (B 3830) lm&&q1 lh ob (B 3830))&&(q1 k7 63 lh&&q2 lc kq))&&(q2 lg kj&&q2 ko ko))&&q1 kh oj k7))&&((((q2 kg kg&&q1 kh ob kt)&&(q2 kr kr&&q2 ko kh))&&(q2 kv kg&&q1 kp py kv))&&q2 (B 1022) k8))&&((((q1 lc py (B 1022)&&q2 (B 4078) kp)&&(q1 kn od (B 4078)&&q2 kn kn))&&(Nat.ble 9 10&&q2 k7 k7))&&q2 (B 1535) kg)))=AC:=by decide +kernel
lemma cU:SF sX oS 7:=pS (bT (G b5)) (bB (G cE)) a6
lemma cV:SF qv oS 6:=pS (bX (G b5)) (bF (G cE)) a6
lemma cW:SF og oS 3:=pS (bU (G b5)) (bJ (G cE)) a6
lemma cX:SF rh oS 9:=pS (bY (G b5)) (bO (G cE)) (H cU (H cV (H cW a6)))
lemma cY:SF oX oS 4:=pS (bV (G b5)) (bC (G cE)) a6
lemma cZ:SF pn oS 9:=pS (bZ (G b5)) (bG (G cE)) (H cU (H cW (H cY a6)))
lemma c6:SF pB oS 8:=pS (bW (G b5)) (bK (G cE)) (H cY a6)
lemma c8:SF ow oS 6:=pS (b3 (G b5)) (bP (G cE)) a6
lemma da:SF rO oS 8:=pS (bT (E b5)) (bD (G cE)) (H c8 (H cY a6))
lemma db:SF sC oS 4:=a3 (bB (G cL)) cY
set_option maxHeartbeats 0 in
lemma dc:SF rP oS 10:=pS (bX (E b5)) (bH (G cE)) (H c6 (H da (H c8 (H cW (H db a6)))))
lemma dd:SF nt oS 6:=a3 (bJ (G cL)) c8
lemma de:SF ny oS 8:=pS (bU (E b5)) (bM (G cE)) (H dd a6)
set_option maxHeartbeats 0 in
lemma df:SF qS oS 12:=pS (bY (E b5)) (bQ (G cE)) (H cX (H cZ (H dc (H (a3 (bF (G cL)) c6) (H de (H cV (H dd (H (a3 (bO (G cL)) cV) (H cW (H cY (H (a3 (bC (G cL)) cY) (H db a6))))))))))))
set_option maxHeartbeats 0 in
lemma dg:SF qk 2038 13:=pS (bV (E b5)) (bE (G cE)) a6
lemma dh:SF nz 2038 13:=pS (b3 (E b5)) (bS (G cE)) (H (pS (bW (E b5)) (bN (G cE)) (H (pS (bZ (E b5)) (bI (G cE)) (H dg a6)) a6)) a6)
set_option maxHeartbeats 0 in
lemma di:SF qU 2044 14:=pS (bT (I b5)) (bF (E cE)) a6
lemma dj:SF nx oS 14:=q5 (bX (bB cS)) (pS (bV (I b5)) (bG (E cE)) (H (pS (bY (I b5)) (bC (E cE)) (H (pS (bU (I b5)) (bO (E cE)) (H (pS (bX (I b5)) (bJ (E cE)) (H di a6)) a6)) a6)) a6)) (pR (bV (I b5)) (bK (E cE)) (H (q5 (bT (bB cS)) dh (pR (b3 (E b5)) (bB (E cE)) (H df a6))) a6))
set_option maxHeartbeats 0 in
lemma dk:SF 2535 2044 11:=pS (bZ (I b5)) (bP (E cE)) a6
set_option maxHeartbeats 0 in
lemma dl:SF pp 2028 11:=pS (bW (I b5)) (bD (E cE)) a6
set_option maxHeartbeats 0 in
lemma dm:SF se 1964 11:=pS (b3 (I b5)) (bH (E cE)) a6
set_option maxHeartbeats 0 in
lemma dn:SF ri 1580 12:=pS (bT (F b5)) (bM (E cE)) a6
set_option maxHeartbeats 0 in
lemma dp:SF rS 2041 11:=pS (bY (F b5)) (bF (I cE)) a6
set_option maxHeartbeats 0 in
lemma dq:SF s6 2025 11:=pS (bV (F b5)) (bJ (I cE)) a6
set_option maxHeartbeats 0 in
lemma dr:SF tv 1961 11:=pS (bZ (F b5)) (bO (I cE)) a6
set_option maxHeartbeats 0 in
lemma ds:SF rT 1833 11:=pS (bW (F b5)) (bC (I cE)) a6
set_option maxHeartbeats 0 in
lemma dt:SF rj 1577 12:=pS (b3 (F b5)) (bG (I cE)) a6
set_option maxHeartbeats 0 in
lemma du:SF tw 2037 11:=pS (bX (G b8)) (bE (I cE)) a6
set_option maxHeartbeats 0 in
lemma dv:SF tx 2021 11:=pS (bU (G b8)) (bI (I cE)) a6
set_option maxHeartbeats 0 in
lemma dw:SF qx 1573 12:=pS (bY (G b8)) (bN (I cE)) a6
lemma dx:SF qx 2021 12:=q5 (bV (bF cS)) (q5 (bY (bF cS)) (q5 (bU (bF cS)) dw (pR (bY (G b8)) (bS (I cE)) (H (a3 (bP (G cL)) ds) a6))) (pR (bY (G b8)) (bB (F cE)) (H (a3 (bK (G cL)) dm) a6))) (pR (bY (G b8)) (bF (F cE)) (H dv a6))
set_option maxHeartbeats 0 in
lemma dy:SF ty 2029 11:=pS (bV (G b8)) (bC (F cE)) a6
set_option maxHeartbeats 0 in
lemma dz:SF rU 1983 11:=pS (bZ (G b8)) (bK (F cE)) a6
set_option maxHeartbeats 0 in
lemma dB:SF sg 1979 11:=pS (bW (G b8)) (bP (F cE)) a6
set_option maxHeartbeats 0 in
lemma dC:SF sh 1971 11:=pS (b3 (G b8)) (bD (F cE)) a6
set_option maxHeartbeats 0 in
lemma dD:SF tz 1955 11:=pS (bT (E b8)) (bH (F cE)) a6
set_option maxHeartbeats 0 in
lemma dE:SF tA 1827 11:=pS (bX (E b8)) (bM (F cE)) a6
set_option maxHeartbeats 0 in
lemma dF:SF qa 1571 12:=pS (bU (E b8)) (bQ (F cE)) a6
lemma dG:SF qa 1827 12:=q5 (b3 (bF cS)) dF (pR (bU (E b8)) (bE (F cE)) (H dE a6))
lemma dH:SF qa 1955 12:=q5 (bT (bJ cS)) dG (pR (bU (E b8)) (bI (F cE)) (H dD a6))
set_option maxHeartbeats 0 in
lemma dI:SF rU 1919 11:=pS (bZ (G b8)) (bK (F cE)) a6
set_option maxHeartbeats 0 in
lemma dJ:SF sg 1915 11:=pS (bW (G b8)) (bP (F cE)) a6
set_option maxHeartbeats 0 in
lemma dK:SF sh 1907 11:=pS (b3 (G b8)) (bD (F cE)) a6
set_option maxHeartbeats 0 in
lemma dL:SF s8 1891 11:=pS (bY (E b8)) (bJ (G cF)) a6
set_option maxHeartbeats 0 in
lemma dM:SF rU 1791 11:=pS (bZ (G b8)) (bK (F cE)) a6
set_option maxHeartbeats 0 in
lemma dN:SF sh 1787 11:=pS (b3 (G b8)) (bD (F cE)) a6
set_option maxHeartbeats 0 in
lemma dP:SF sg 1771 11:=pS (bW (G b8)) (bP (F cE)) a6
lemma dQ:SF pg ql 7:=pS (bV (E b8)) (bC (G cF)) a6
lemma dR:SF qV ql 8:=pS (bZ (E b8)) (bG (G cF)) a6
lemma dS:SF uc ql 8:=a3 (bE (G cL)) dR
lemma dT:SF pr ql 6:=pS (bW (E b8)) (bK (G cF)) a6
lemma dU:SF oO ql 3:=pS (b3 (E b8)) (bP (G cF)) a6
abbrev L147:W (ℕ×ℕ):=[(pg,8),(qg,8),(qV,9),(587348195,9),(647498150,9),(uc,9),(pr,7),(oO,4),(qh,4),(2340,4),(rb,4)]
abbrev I147:=l5 pD sf L147 kk
abbrev f147 (k:ℕ) (q:aa×g7):aa:=!l8 pD sf s5 os rN k q.1 q.2.ls q.2.pz q.2.ws
abbrev r147:W g7:=u4 os rN vr 12 [oj,oc,oe,od,ob,oo,63] pD I147
set_option maxHeartbeats 0 in
lemma c147:d8 pD sf s5 os rN vr 12 L147=AC:=b4 (bU (F b5)) (by decide +kernel)
abbrev o147k:W (aa×g7):=(r147).flatMap (fun s=>t6 pD os rN 11 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147s_0:((o147k).take 5).all (f147 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147s_1:(((o147k).drop 5).take 14).all (f147 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147s_d2:((o147k).drop 19).all (f147 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147s:(o147k).all (f147 11)=AC:=U1 o147s_0 (C8 o147s_1 o147s_d2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147:(r147).all (fun s=>!l8 pD sf s5 os rN 12 AC s.ls s.pz s.ws)=AC:=N7 pD sf s5 os rN 9 r147 (by decide +kernel) o147s
lemma q147:RF pD ql 12 [oj,oc,oe,od,ob,oo,63]:=pRL rfl c147 (H dQ (H (a3 (bH (G cL)) dQ) (H dR (H (a3 (bM (G cL)) dR) (H (a3 (bQ (G cL)) dR) (H dS (H dT (H dU (H (a3 (bI (G cL)) dU) (H (a3 (bN (G cL)) dU) (H (a3 (bS (G cL)) dU) a6))))))))))) o147
lemma dV:RF pD ql 12 [oo,63]:=q6 (bV (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bO (F cE)) (H (q5 (bZ (bF cS)) dx (pR (bY (G b8)) (bJ (F cE)) (H du a6))) a6)) a6)) (q6 (bY (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bO (F cE)) (H (q5 (bW (bF cS)) dx (pR (bY (G b8)) (bG (F cE)) (H dy a6))) a6)) a6)) (q6 (bU (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bF (G cF)) (H (c5 (bV (bJ cS)) (q5 (bY (bJ cS)) (q5 (bU (bJ cS)) (q5 (bX (bJ cS)) dH (pR (bU (E b8)) (bN (F cE)) (H dC a6))) (pR (bU (E b8)) (bS (F cE)) (H dB a6))) (pR (bU (E b8)) (bB (G cF)) (H dz a6)))) a6)) a6)) (q6 (bX (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bF (G cF)) (H (c5 (bX (bO cS)) (q5 (bT (bO cS)) (q5 (b3 (bJ cS)) (q5 (bW (bJ cS)) (q5 (bZ (bJ cS)) dG (pR (bU (E b8)) (bO (G cF)) (H dL a6))) (pR (bU (E b8)) (bN (F cE)) (H dK a6))) (pR (bU (E b8)) (bS (F cE)) (H dJ a6))) (pR (bU (E b8)) (bB (G cF)) (H dI a6)))) a6)) a6)) (q6 (bT (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bF (G cF)) (H (c5 (b3 (bO cS)) (q5 (bW (bO cS)) (q5 (bZ (bO cS)) (q5 (bV (bO cS)) (q5 (bY (bO cS)) (c5 (bU (bO cS)) dH) (pR (bU (E b8)) (bO (G cF)) (H (a3 (bD (G cL)) dq) a6))) (pR (bU (E b8)) (bS (F cE)) (H dP a6))) (pR (bU (E b8)) (bN (F cE)) (H dN a6))) (pR (bU (E b8)) (bB (G cF)) (H dM a6)))) a6)) a6)) q147))))
lemma s155 : SF pD ql 12 := i6 (q6 (bW (bC cS)) (pS (bU (F b5)) (bB (I cE)) (H (pS (bX (F b5)) (bS (E cE)) (H (q5 (bZ (bB cS)) (q5 (bV (bB cS)) (q5 (bY (bB cS)) (q5 (bU (bB cS)) dn (pR (bT (F b5)) (bQ (E cE)) (H (a3 (bG (G cL)) dl) a6))) (pR (bT (F b5)) (bE (E cE)) (H dm a6))) (pR (bT (F b5)) (bI (E cE)) (H dl a6))) (pR (bT (F b5)) (bN (E cE)) (H dk a6))) a6)) a6)) (q6 (bZ (bC cS)) (pS (bU (F b5)) (bQ (I cE)) (H (pS (bT (G b8)) (bM (I cE)) (H (q5 (bX (bF cS)) (q5 (bT (bF cS)) (q5 (b3 (bB cS)) (q5 (bW (bB cS)) dt (pR (b3 (F b5)) (bK (I cE)) (H ds a6))) (pR (b3 (F b5)) (bP (I cE)) (H dr a6))) (pR (b3 (F b5)) (bD (I cE)) (H dq a6))) (pR (b3 (F b5)) (bH (I cE)) (H dp a6))) a6)) a6)) dV))
set_option maxHeartbeats 0 in
lemma dW:SF tB 1023 13:=pS (bT (I b8)) (bD (G cF)) a6
set_option maxHeartbeats 0 in
lemma dX:SF rV 2013 14:=pS (bV (I b8)) (bI (G cF)) a6
lemma dY:SF nx ql 14:=q5 (bX (bG cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bB (E cF)) (H (pS (bW (I b8)) (bS (G cF)) (H (pS (bZ (I b8)) (bN (G cF)) (H dX a6)) a6)) a6)) a6)) (pR (bV (I b5)) (bJ (E cF)) (H (q5 (bT (bG cS)) (pS (bY (I b8)) (bQ (G cF)) (H (pS (bU (I b8)) (bM (G cF)) (H (c5 (b3 (bC cS)) (pS (bX (I b8)) (bH (G cF)) (H dW a6))) a6)) a6)) (pR (bY (I b8)) (bE (G cF)) (H s155 a6))) a6))
set_option maxHeartbeats 0 in
lemma dZ:SF si 2042 13:=pS (bT (F b8)) (bO (E cF)) a6
lemma d4:SF sk qQ 8:=pS (bV (F b8)) (bP (E cF)) a6
lemma d7:SF nt qQ 6:=pS (bZ (F b8)) (bD (E cF)) a6
set_option maxHeartbeats 0 in
lemma ea:SF pl qQ 10:=pS (bX (F b8)) (bM (E cF)) (H d4 (H (a3 (bB (E cL)) da) (H (a3 (bF (E cL)) c8) (H d7 (H (pS (bW (F b8)) (bH (E cF)) a6) (H (a3 (bJ (E cL)) cW) (H (a3 (bO (E cL)) cW) a6)))))))
lemma eb:SF sD qQ 6:=a3 (bG (E cL)) cV
set_option maxHeartbeats 0 in
lemma ec:SF qm qQ 10:=pS (b3 (F b8)) (bQ (E cF)) (H (a3 (bC (E cL)) c6) (H eb (H (a3 (bK (E cL)) cV) (H (a3 (bP (E cL)) cV) (H (a3 (bD (E cL)) cY) (H (a3 (bH (E cL)) cY) (H (a3 (bM (E cL)) cY) a6)))))))
lemma ed:SF oQ qQ 7:=pS (bT (G cA)) (bE (E cF)) a6
set_option maxHeartbeats 0 in
lemma ee:SF nG qQ 10:=pS (bX (G cA)) (bI (E cF)) (H ed (H (a3 (bQ (E cL)) de) (H (a3 (bE (E cL)) de) a6)))
set_option maxHeartbeats 0 in
lemma ef:SF oP qQ 13:=q5 (bU (bG cS)) (pS (bY (F b8)) (bK (E cF)) (H (pS (bU (F b8)) (bG (E cF)) (H (pS (bX (F b8)) (bC (E cF)) (H dZ a6)) a6)) a6)) (pR (bY (F b8)) (bN (E cF)) (H ea (H ec (H ee (H ed (H d4 (H (a3 (bI (E cL)) de) (H (a3 (bN (E cL)) de) (H (a3 (bS (E cL)) c8) (H d7 (H eb a6)))))))))))
set_option maxHeartbeats 0 in
lemma eg:SF qn 2027 14:=pS (bU (G cA)) (bS (E cF)) a6
lemma eh:SF ot 2027 14:=pS (bV (G cA)) (bF (I cF)) (H (pS (bY (G cA)) (bB (I cF)) (H eg a6)) a6)
lemma ei:SF qi 2039 9:=a3 (bB (I cL)) cX
lemma ej:SF pt 2039 9:=a3 (bF (I cL)) cZ
lemma ek:SF nY 2039 7:=a3 (bJ (I cL)) ed
set_option maxHeartbeats 0 in
lemma el:SF nG 2039 10:=pS (bX (G cA)) (bC (I cF)) (H ek (H (a3 (bO (I cL)) de) (H (a3 (bC (I cL)) de) a6)))
set_option maxHeartbeats 0 in
lemma em:SF qu 2039 12:=pS (bZ (G cA)) (bG (I cF)) (H ei (H ej (H el (H ek (H (a3 (bG (I cL)) de) (H (a3 (bK (I cL)) c6) (H (a3 (bP (I cL)) c8) (H (a3 (bD (I cL)) c8) (H (a3 (bH (I cL)) c8) (H (a3 (bM (I cL)) cW) a6))))))))))
set_option maxHeartbeats 0 in
lemma en:SF oz 1919 13:=pS (bW (G cA)) (bK (I cF)) a6
lemma eo:SF oy 1911 13:=pS (b3 (G cA)) (bP (I cF)) (H (c5 (bV (bG cS)) en) a6)
lemma ep:SF tV 2031 4:=a3 (bF (F cL)) cY
set_option maxHeartbeats 0 in
lemma er:SF qo 2031 10:=pS (bT (E cA)) (bE (I cF)) (H (a3 (bI (I cL)) c6) (H (a3 (bN (I cL)) da) (H (a3 (bS (I cL)) c8) (H (a3 (bB (F cL)) cW) (H ep a6)))))
set_option maxHeartbeats 0 in
lemma et:SF pA 2031 12:=pS (bW (E b5)) (bI (I cF)) (H (a3 (bQ (I cL)) cX) (H (a3 (bE (I cL)) cZ) (H er (H (a3 (bJ (F cL)) c6) (H (a3 (bO (F cL)) cV) (H ep (H (a3 (bC (F cL)) cY) (H (a3 (bG (F cL)) cY) a6))))))))
lemma eu:SF nx 2031 14:=q5 (bV (bK cS)) (c5 (bY (bK cS)) dY) (pR (bV (I b5)) (bK (E cE)) (H (q5 (bU (bK cS)) (pS (b3 (E b5)) (bN (I cF)) (H (sW (bT (bK cS)) (bX (bK cS)) eh) a6)) (pR (b3 (E b5)) (bS (I cF)) (H et a6))) a6))
lemma ev:SF ps pb 8:=pS (bW (F b8)) (bB (F cF)) (H (a3 (bK (F cL)) dT) a6)
lemma ew:SF px pb 6:=a3 (bD (F cL)) dT
lemma ex:SF rl pb 7:=pS (bX (E cA)) (bF (F cF)) a6
set_option maxHeartbeats 0 in
lemma ey:SF tD pb 10:=pS (bU (E cA)) (bJ (F cF)) (H ev (H (a3 (bP (F cL)) dT) (H ew (H ex (H (a3 (bH (F cL)) dU) a6)))))
lemma ez:SF rD pb 7:=a3 (bM (F cL)) dQ
lemma eA:SF qW pb 8:=pS (bY (E cA)) (bO (F cF)) a6
lemma eB:SF qG pb 8:=a3 (bQ (F cL)) eA
set_option maxHeartbeats 0 in
lemma eC:SF nG pb 10:=pS (bX (G cA)) (bC (F cF)) (H ez (H eA (H eB a6)))
lemma eD:SF nt pb 7:=a3 (bE (F cL)) dQ
lemma eE:SF nq pb 3:=a3 (bN (F cL)) dU
set_option maxHeartbeats 0 in
lemma eF:SF qp pb 10:=pS (bV (E cA)) (bG (F cF)) (H ez (H eD (H (a3 (bI (F cL)) dT) (H ew (H eE a6)))))
lemma eG:SF pc pb 9:=pS (bZ (E cA)) (bK (F cF)) (H ex (H eE a6))
lemma eH:SF sn pb 7:=pS (bW (E cA)) (bP (F cF)) a6
set_option maxHeartbeats 0 in
lemma eI:SF tE pb 11:=pS (bT (I cA)) (bH (F cF)) (H eB (H (a3 (bS (F cL)) eA) (H eG (H eH (H (pS (b3 (E cA)) (bD (F cF)) a6) (H eE a6))))))
lemma eJ:SF nY pb 6:=pS (bX (I cA)) (bM (F cF)) a6
set_option maxHeartbeats 0 in
lemma eK:SF oP pb 13:=pS (bY (F b8)) (bQ (F cF)) (H ey (H eC (H eF (H eI (H eD (H (a3 (bB (G cM)) eA) (H ev (H ew (H eJ a6)))))))))
set_option maxHeartbeats 0 in
lemma eL:SF oz 1983 14:=pS (bW (G cA)) (bE (F cF)) a6
set_option maxHeartbeats 0 in
lemma eM:SF oz 1919 14:=pS (bW (G cA)) (bE (F cF)) a6
set_option maxHeartbeats 0 in
lemma eN:SF rm 1791 14:=pS (bU (I cA)) (bS (F cF)) a6
lemma eO:SF ot 1791 14:=pS (bV (G cA)) (bN (F cF)) (H (pS (b3 (G cA)) (bB (G cG)) (H eN a6)) a6)
set_option maxHeartbeats 0 in
lemma eP:SF oz 1023 14:=pS (bW (G cA)) (bE (F cF)) a6
set_option maxHeartbeats 0 in
lemma eQ:SF qz 1919 11:=pS (bY (I cA)) (bF (G cG)) a6
lemma eR:SF nt ns 6:=pS (bZ (F b8)) (bD (E cF)) a6
lemma eS:SF ps ns 7:=pS (bW (F b8)) (bH (E cF)) a6
lemma eT:SF nq ns 3:=pS (bV (I cA)) (bJ (G cG)) a6
lemma eU:SF nv ns 6:=pS (bZ (I cA)) (bC (G cG)) a6
lemma eV:SF pg ns 6:=a3 (bO (G cM)) eR
lemma eW:SF og ns 3:=a3 (bC (G cM)) eT
lemma eX:SF rb ns 3:=a3 (bG (G cM)) eT
lemma eY:SF oQ ns 6:=a3 (bK (G cM)) eU
lemma eZ:SF ol ns 9:=pS (b3 (I cA)) (bK (G cG)) (H eV (H eY (H eU (H eR a6))))
lemma fa:SF 2145 ns 3:=a3 (bP (G cM)) eT
lemma fb:SF qX ns 9:=pS (bT (F cA)) (bP (G cG)) (H eR (H eY (H fa (H eT (H (a3 (bD (G cM)) eT) a6)))))
lemma fc:SF pE ns 7:=pS (bX (F cA)) (bD (G cG)) a6
lemma fd:SF pP ns 4:=q5 (b3 (bK cS)) (a3 (bM (G cM)) cY) (pR (bU (F cA)) (bH (G cG)) (H (a3 (bH (G cM)) eT) a6))
lemma fe:SF tZ ns 6:=a3 (bQ (G cM)) eR
lemma ff:SF pd ns 3:=a3 (bI (G cM)) eT
lemma fg:SF pt ns 8:=pS (bY (F cA)) (bM (G cG)) (H fe (H (a3 (bE (G cM)) eR) (H ff a6)))
lemma fh:SF te 2013 8:=pS (bV (F cA)) (bQ (G cG)) a6
lemma fi:SF pQ 2013 9:=pS (bT (G cB)) (bJ (E cG)) (H (q5 (bU (bP cS)) (q5 (bX (bP cS)) (q5 (bT (bP cS)) (pS (b3 (F cA)) (bN (G cG)) a6) (pR (b3 (F cA)) (bS (G cG)) (H (pS (bW (F cA)) (bI (G cG)) a6) a6))) (pR (b3 (F cA)) (bB (E cG)) (H (pS (bZ (F cA)) (bE (G cG)) a6) a6))) (pR (b3 (F cA)) (bF (E cG)) (H fh a6))) a6)
lemma fj:SF ua ns 4:=a3 (bS (G cM)) fd
lemma fk:SF qg ns 6:=a3 (bB (E cM)) eR
lemma fl:SF pu ns 7:=pS (bV (G cB)) (bH (E cG)) a6
lemma fm:SF qh ns 3:=a3 (bF (E cM)) eT
lemma fo:SF nY ns 6:=a3 (bC (E cM)) eU
lemma fp:SF qq ns 9:=pS (bW (G cB)) (bQ (E cG)) (H fo (H (a3 (bG (E cM)) fc) (H (a3 (bK (E cM)) eT) (H ff a6))))
lemma fq:SF nG ns 9:=a3 (bP (E cM)) eZ
lemma fr:SF rn ns 7:=q5 (bV (bP cS)) (a3 (bD (E cM)) (sW (bZ (bP cS)) (bW (bP cS)) c6)) (pR (b3 (G cB)) (bE (E cG)) (H fo a6))
lemma fs:SF qt ns 7:=a3 (bH (E cM)) fl
lemma ft:SF sG ns 3:=a3 (bM (E cM)) eT
lemma fu:SF pa ns 9:=pS (bT (E cB)) (bI (E cG)) (H fs (H eW (H ff (H ft (H (a3 (bQ (E cM)) fd) a6)))))
lemma fv:SF nv oS 7:=a3 (bE (E cM)) ed
lemma fw:SF sp ns 9:=pS (bU (E cB)) (bB (I cG)) (H eU (H fo (H (q5 (b3 (bP cS)) (pS (bX (E cB)) (bN (E cG)) (H fv a6)) (pR (bX (E cB)) (bS (E cG)) (H fo a6))) (H eW (H fa (H ft (H fm a6)))))))
lemma fx:SF qA 1023 8:=pS (bY (E cB)) (bF (I cG)) a6
lemma fy:SF pf ql 9:=q5 (bT (bG cS)) (pS (b3 (E cB)) (bP (I cG)) (H (pS (bW (E cB)) (bK (I cG)) (H (c5 (b3 (bC cS)) (q5 (bV (bD cS)) (q5 (bY (bD cS)) (q5 (bU (bD cS)) (a3 (bN (E cM)) (sW (bT (bD cS)) (bX (bD cS)) dp)) (pR (bZ (E cB)) (bO (I cG)) (H (a3 (bI (E cM)) fx) a6))) (pR (bZ (E cB)) (bC (I cG)) (H (pS (bV (E cB)) (bJ (I cG)) a6) a6))) (pR (bZ (E cB)) (bG (I cG)) (H fx a6)))) a6)) a6)) (pR (b3 (E cB)) (bD (I cG)) (H dS a6))
set_option maxHeartbeats 0 in
lemma fz:SF sr 2013 10:=pS (bT (I cB)) (bH (I cG)) a6
lemma fB:SF r7 ns 7:=a3 (bS (E cM)) fl
set_option maxHeartbeats 0 in
lemma fC:SF tJ 2035 11:=pS (bW (I cB)) (bO (F cG)) a6
lemma fD:SF qj 2035 11:=pS (bT (F cB)) (bG (F cG)) (H (pS (b3 (I cB)) (bC (F cG)) (H fC a6)) a6)
lemma fE:SF pB ns 7:=a3 (bO (I cM)) fl
lemma fF:SF rz ns 7:=a3 (bC (I cM)) fl
set_option maxHeartbeats 0 in
lemma fG:SF rp ns 10:=pS (bX (F cB)) (bH (F cG)) (H fE (H fF (H fs (H fl a6))))
abbrev L438:W (ℕ×ℕ):=[(um,9),(pt,9),(pl,10),(pa,10),(rp,11),(nt,7),(pB,8),(ps,8),(r7,8),(tQ,8),(rz,8),(qt,8),(pc,9),(rZ,9),(pd,4),(og,4),(nq,4)]
abbrev I438:=l5 nz sc L438 kg
abbrev f438 (k:ℕ) (q:aa×g7):aa:=!l8 nz sc sY qT r6 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r438:W g7:=u4 qT r6 vt 12 [ob] nz I438
set_option maxHeartbeats 0 in
lemma c438:d8 nz sc sY qT r6 vt 12 L438=AC:=b4 (b3 (E b5)) (by decide +kernel)
abbrev o438k:W (aa×g7):=(r438).flatMap (fun s=>t6 nz qT r6 11 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o438s_0:((o438k).take 59).all (f438 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o438s_d1:((o438k).drop 59).all (f438 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o438s:(o438k).all (f438 11)=AC:=U1 o438s_0 o438s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o438:(r438).all (fun s=>!l8 nz sc sY qT r6 12 AC s.ls s.pz s.ws)=AC:=N7 nz sc sY qT r6 9 r438 (by decide +kernel) o438s
lemma q438:RF nz ns 12 [ob]:=pRL rfl c438 (H (a3 (bJ (I cM)) fg) (H fg (H (pS (bX (F b8)) (bO (G cG)) (H eR (H eS (H eT a6)))) (H fu (H fG (H eR (H fE (H eS (H fB (H (a3 (bG (I cM)) fl) (H fF (H fs (H (a3 (bK (I cM)) (q5 (bT (bH cS)) (a3 (bF (I cM)) (sW (b3 (bD cS)) (bW (bD cS)) eG)) (pR (bT (E cA)) (bB (F cG)) (H fB a6)))) (H (pS (bZ (I cB)) (bF (F cG)) (H eW a6)) (H ff (H eW (H eT a6))))))))))))))))) o438
set_option maxHeartbeats 0 in
lemma vg_0 : vgVQ 504 511 [84,194,292,385] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_1 : vgVQ 496 511 [44,133,328,386] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_2 : vgVQ 60 63 [10,33,50] 4 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_3 : vgVQ 60 63 [17,40,50] 4 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_4 : vgVQ 4064 nr [76,656,1542,2328,3073] 9 := vgVn [(4019,8),(3439,7),(2481,5),(946,5),(2409,5),(1699,5)] (by decide +kernel) (H (vgVm uC vg_0 rfl) (H (vgVm 0x411451862072882c9 vg_1 rfl) (H (vgVm 0x1021431c42052c6 vg_2 rfl) (H (vgVm vu vg_2 rfl) (H (vgVm 0xc21431842052c6 vg_2 rfl) (H (vgVm 0x1431c4285246 vg_3 rfl) a6)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_5 : vgVQ 504 511 [100,193,276,386] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_6 : vgVQ 4064 nr [76,788,1537,2192,3082] 9 := vgVn [(4019,8),(1903,7),(2482,5),(945,5),(869,5),(3235,5)] (by decide +kernel) (H (vgVm uC vg_5 rfl) (H (vgVm 0x410c3145186207288249 vg_1 rfl) (H (vgVm 0x411021432041c52c6 vg_2 rfl) (H (vgVm 0x1021431c4205246 vg_2 rfl) (H (vgVm 0x82143184205246 vg_2 rfl) (H (vgVm 0x1431c42852c6 vg_3 rfl) a6)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_7 : vgVQ 504 511 [84,164,322,385] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_8 : vgVQ 4064 nr [76,656,1300,2570,3073] 9 := vgVn [(4019,8),(3439,7),(1457,5),(946,5),(1381,5),(2723,5)] (by decide +kernel) (H (vgVm uC vg_7 rfl) (H (vgVm 0x410c31451862072c8289 vg_1 rfl) (H (vgVm 0x1021431c4205286 vg_2 rfl) (H (vgVm vu vg_2 rfl) (H (vgVm 0x82143184205286 vg_2 rfl) (H (vgVm 0x1431c42c5246 vg_3 rfl) a6)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_9 : vgVQ 240 255 [74,84,133,168] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_10 : vgVQ 240 255 [26,38,133,200] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_11 : vgVQ 1984 ns [76,546,660,1041,1320] 8 := vgVn [(1971,6),(1501,6),(1006,6)] (by decide +kernel) (H (vgVm 0x1031441c5206247288 vg_9 rfl) (H (vgVm 0x821031851c6207288 vg_10 rfl) (H (vgVm 0x410c21431441852061c7248 vg_10 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_12 : vgVQ 2016 ns [168,336,778,1172,1537] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_13 : vgVQ 240 255 [28,69,168,194] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_14 : vgVQ 224 255 [44,84,137,146] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_15 : vgVQ 32512 pI [312,2632,5264,12354,18564,24609] 10 := vgVn [(8158,9),(32455,8),(13619,7),(19245,7),(17845,6)] (by decide +kernel) (H (vgVm 0x410820c31041851c62072482892ca30b vg_11 rfl) (H (vgVm 0x1841c52462872c830934a38b vg_12 rfl) (H (vgVm 0x143104205286347308 vg_13 rfl) (H (vgVm 0x821432052463872c8 vg_13 rfl) (H (vgVm 0x821031441c5206287388 vg_14 rfl) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_16 : vgVQ 496 511 [74,137,324,416] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_17 : vgVQ 480 511 [13,88,262,400] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_18 : vgVQ oi nr [176,521,1052,2848,3074] 8 := vgVn [(3574,7),(3919,6),(1021,6)] (by decide +kernel) (H (vgVm 0x811031441851c62072882c9 vg_1 rfl) (H (vgVm 0x821852062872482c9 vg_16 rfl) (H (vgVm 0x810820c31041451861c7208249 vg_17 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_19 : vgVQ 504 511 [22,162,324,385] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_20 : vgVQ 4064 nr [88,517,1164,2832,3074] 8 := vgVn [(3578,6)] (by decide +kernel) (H (vgVm 0x410c21031441851c62072882c9 vg_19 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_21 : vgVQ qN nr [13,304,1128,2070,2624] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_22 : vgVQ 240 255 [5,40,130,204] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_23 : vgVQ 480 511 [25,138,336,388] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_24 : vgVQ 65280 pC [720,4138,8217,17504,39040,57348] 10 := vgVn [(48031,9),(57318,9),(8187,7),(43925,7),(26453,7),(53188,6),(18278,6),(25903,6)] (by decide +kernel) (H (vgVm 0x410821c62072482c930a34b3cc vg_18 rfl) (H (vgVm 0x410821431841c52062472882c930a38b3cc vg_20 rfl) (H (vgVm 0xc31041451861c72082892ca2cb30c vg_21 rfl) (H (vgVm 0x821031c42052462c73483c9 vg_1 rfl) (H (vgVm 0x82103184205246287348389 vg_1 rfl) (H (vgVm 0x811821c32042452862c73883c9 vg_19 rfl) (H (vgVm 0x41082143184205246287388 vg_22 rfl) (H (vgVm 0x41145206287348389 vg_23 rfl) a6)))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_25 : vgVQ 240 255 [28,38,130,200] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_26 : vgVQ 120 127 [36,42,66,84] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_27 : vgVQ 992 1023 [56,260,330,514,660] 8 := vgVn [(763,7),(509,7),(967,6)] (by decide +kernel) (H (vgVm 0xc31041451861c7248 vg_25 rfl) (H (vgVm 0x821031451c6208 vg_25 rfl) (H (vgVm 0x1841c5206247 vg_26 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_28 : vgVQ 992 1023 [38,274,328,524,656] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_29 : vgVQ 240 255 [22,44,130,200] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_30 : vgVQ 224 255 [6,42,88,148] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_31 : vgVQ 240 255 [18,36,72,142] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_32 : vgVQ 48 63 [2,4,24,46] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_33 : vgVQ 16128 16383 [294,736,4114,5192,8204,10384] 10 := vgVn [(16089,9),(15647,8),(11977,7),(7889,7),(11173,7),(5987,7),(1901,6),(2995,6),(4065,6),(807,6)] (by decide +kernel) (H (vgVm 0xc21031841c52462872c830934a vg_27 rfl) (H (vgVm 0x2062872c830934a vg_28 rfl) (H (vgVm 0xc21831c42452862c7348 vg_25 rfl) (H (vgVm 0x1021c31842452c6287308 vg_25 rfl) (H (vgVm 0x821431c42052462c7348 vg_29 rfl) (H (vgVm 0x143184205246287308 vg_29 rfl) (H (vgVm 0x820c3144185206247288 vg_30 rfl) (H (vgVm 0x1031441c52062472c8 vg_30 rfl) (H (vgVm 0x1421831c42052862c7248 vg_31 rfl) (H (vgVm 0x144245206 vg_32 rfl) a6)))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_34 : vgVQ 448 511 [88,176,268,290] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_35 : vgVQ qN nr [152,1058,1100,2368,2608] 8 := vgVn ms (by decide +kernel) (H (vgVm va vg_34 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_36 : vgVQ 448 511 [112,152,266,292] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_37 : vgVQ qN nr [176,600,1034,2368,3108] 8 := vgVn ms (by decide +kernel) (H (vgVm va vg_36 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_38 : vgVQ 496 511 [22,42,328,388] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_39 : vgVQ qN nr [14,176,596,2368,3112] 8 := vgVn [(4081,8)] (by decide +kernel) (H (vgVm 0x1021431841c52462072882c9 vg_38 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_40 : vgVQ oi nr [76,1042,1576,2208,2324] 8 := vgVn [(3053,8)] (by decide +kernel) (H (vgVm 0xc21441852461c72082c9 vg_38 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_41 : vgVQ 480 511 [56,138,336,388] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_42 : vgVQ 480 511 [138,148,304,328] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_43 : vgVQ 496 511 [134,168,276,328] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_44 : vgVQ oi nr [522,1104,1320,2208,2580] 8 := vgVn [(2991,7),(1887,6),(3573,6)] (by decide +kernel) (H (vgVm 0x1452061c72482c9 vg_41 rfl) (H (vgVm 0x186207248289 vg_42 rfl) (H (vgVm 0x821031441851c62072c8289 vg_43 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_45 : vgVQ 65024 pC [616,8218,17568,20752,35136,41092] 10 := vgVn [(30399,9),(44783,9),(24443,9),(57317,9),(64919,9)] (by decide +kernel) (H (vgVm 0x821451c61c724830928a34b38c vg_35 rfl) (H (vgVm 0x1451c62882c934b3cc vg_37 rfl) (H (vgVm 0xc31041852062072c828930b38c vg_39 rfl) (H (vgVm 0x821431841c52062473082892ca3cb38c vg_40 rfl) (H (vgVm 0x1041c52062872c830934a38b3cc vg_44 rfl) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_46 : vgVQ 448 511 [104,176,268,274] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_47 : vgVQ qN nr [168,1042,1100,2368,2608] 8 := vgVn ms (by decide +kernel) (H (vgVm va vg_46 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_48 : vgVQ 480 511 [44,88,262,400] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_49 : vgVQ 480 511 [14,52,328,400] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_50 : vgVQ oi nr [76,1046,1312,2192,2600] 8 := vgVn [(1903,7),(2783,6),(4019,6)] (by decide +kernel) (H (vgVm 0x145186247208289 vg_48 rfl) (H (vgVm 0x1041861c72482c9 vg_49 rfl) (H (vgVm uC vg_43 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_51 : vgVQ 240 255 [6,24,160,204] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_52 : vgVQ 32512 pI [304,4106,8768,10408,17536,20564] 10 := vgVn [(15231,9),(23999,9),(28661,9),(32463,9),(11915,6)] (by decide +kernel) (H (vgVm 0x1042082492ca30b34c vg_47 rfl) (H (vgVm 0x1451c72082892ca30b38c vg_37 rfl) (H (vgVm 0x821031441851c62072482892ca38b34c vg_50 rfl) (H (vgVm vw vg_44 rfl) (H (vgVm 0xc31c42852462c7348 vg_51 rfl) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_53 : vgVQ oi nr [88,546,1548,2352,3200] 8 := vgVn [(895,8)] (by decide +kernel) (H (vgVm 0x208249 vg_34 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_54 : vgVQ qN nr [224,530,1328,2632,3076] 8 := vgVn [(1019,8)] (by decide +kernel) (H (vgVm vx vg_36 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_55 : vgVQ 496 511 [134,152,292,328] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_56 : vgVQ oi nr [522,1104,1572,2208,2328] 8 := vgVn [(1887,7),(2991,6),(3573,6)] (by decide +kernel) (H (vgVm 0x206248289 vg_41 rfl) (H (vgVm 0x1451c62072482c9 vg_42 rfl) (H (vgVm 0x821431041851c62072882c9 vg_55 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_57 : vgVQ 480 511 [148,168,266,336] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_58 : vgVQ oi nr [336,1320,1538,2208,2580] 8 := vgVn [(2557,6)] (by decide +kernel) (H (vgVm 0x820c31041451861c72082c9 vg_57 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_59 : vgVQ oi nr [274,808,1540,2144,3216] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_60 : vgVQ 65280 pC [2352,10376,12354,20500,33376,50304] 10 := vgVn [(55159,9),(15231,9),(45035,9),(32159,9),(63183,7)] (by decide +kernel) (H (vgVm 0x10414518620728824930a38b3cc vg_53 rfl) (H (vgVm 0x820c324830a2cb34c vg_54 rfl) (H (vgVm 0xc31841451c620728824934a2cb3cc vg_56 rfl) (H (vgVm 0x1c62072882c930a34b38c vg_58 rfl) (H (vgVm 0xc21c518624728834930a38b3cc vg_59 rfl) a6))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_61 : vgVQ 4064 nr [84,521,1164,2832,3074] 8 := vgVn [(3574,6)] (by decide +kernel) (H (vgVm 0x410821031441851c62072882c9 vg_19 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_62 : vgVQ 2016 ns [74,518,656,1029,1304] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_63 : vgVQ oi nr [146,296,526,2053,3120] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_64 : vgVQ 4064 nr [70,152,1290,2580,3073] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_65 : vgVQ 1984 ns [6,152,554,1045,1312] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_66 : vgVQ 523264 524287 [2212,32796,37632,65609,139616,344704,393234] 11 := vgVn [(489283,9),(486627,9),(319126,8),(179510,8),(122509,8),(98273,7),(425890,7),(93421,7)] (by decide +kernel) (H (vgVm 0x18320424528630734838940a44b48c vg_20 rfl) (H (vgVm 0x1431841c52862c734838940a44b48c vg_61 rfl) (H (vgVm 0x410821031c42452862c73083893ca48b vg_62 rfl) (H (vgVm 0x410821031442052862c73083493ca44b vg_62 rfl) (H (vgVm 0x820c31c42452862c73083893ca40b vg_62 rfl) (H (vgVm 0x1421832041c52462872c830934a38b40c vg_63 rfl) (H (vgVm 0x411421c32042452862c730834938a44b48c vg_64 rfl) (H (vgVm 0x820c31441851c62873483892ca40b vg_65 rfl) a6)))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_67 : vgVQ 496 511 [73,196,296,386] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_68 : vgVQ 480 511 [140,146,265,336] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_69 : vgVQ oi nr [290,529,1304,2720,3076] 8 := vgVn [(3566,7),(3805,6),(1019,6)] (by decide +kernel) (H (vgVm 0x410820c31441851c62072882c9 vg_67 rfl) (H (vgVm 0xc21041851c62872482c9 vg_16 rfl) (H (vgVm vx vg_68 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_70 : vgVQ 16128 16383 [48,1154,2113,5208,10912,12292] 9 := vgVn [(16335,9)] (by decide +kernel) (H (vgVm 0x1851c62072482892ca30b34c vg_69 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_71 : vgVQ 240 255 [40,73,164,194] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_72 : vgVQ 480 511 [138,148,265,336] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_73 : vgVQ 240 255 [68,74,137,164] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_74 : vgVQ 32256 pI [2096,4289,5408,8274,18568,24836] 9 := vgVn [(27166,7),(22413,6),(14151,6),(7849,6)] (by decide +kernel) (H (vgVm 0x410820c31042452c6347388 vg_71 rfl) (H (vgVm 0x820c31c4205246287388309 vg_68 rfl) (H (vgVm 0x184205246287348309 vg_72 rfl) (H (vgVm 0xc21431c42452862c7308 vg_73 rfl) a6)))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_75 : vgVQ 480 511 [81,146,328,388] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_76 : vgVQ oi nr [273,804,1538,2208,3096] 8 := vgVn [(1887,8)] (by decide +kernel) (H (vgVm 0xc20c3186207288249 vg_75 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_77 : vgVQ 32512 pI [1072,3140,6273,12312,17056,24642] 9 := vgVn [(31695,9)] (by decide +kernel) (H (vgVm 0x810c21851c62072482c930a34b38c vg_76 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_78 : vgVQ 3840 nr [97,642,1192,2640,3076] 8 := vgVn [(3998,8)] (by decide +kernel) (H (vgVm 0x410c21041c52062472882c9 vg_75 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_79 : vgVQ 15872 16383 [193,1056,2306,5448,10416,12292] 9 := vgVn [(15327,9)] (by decide +kernel) (H (vgVm 0x1861c72082492ca30b34c vg_78 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_80 : vgVQ 65024 pC [2210,4193,10500,24656,38144,49288] 9 := vgVn [(27391,9)] (by decide +kernel) (H (vgVm 0xc224938a2cb34c vg_78 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_81 : vgVQ 1984 ns [24,289,556,1424,1538] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_82 : vgVQ 32256 pI [2096,2370,4244,8385,20744,25632] 8 := vgVn [(30397,8)] (by decide +kernel) (H (vgVm 0xc21041451c624728834930a38b vg_81 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_83 : vgVQ 1984 ns [24,289,780,1200,1538] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_84 : vgVQ 1984 ns [280,289,522,1168,1572] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_85 : vgVQ 1984 ns [264,545,788,1042,1192] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_86 : vgVQ 522240 524287 [8288,16769,41608,99330,196912,283712,393732] 11 := vgVn [(482679,10),(130555,10),(507518,10),(240575,10),(515999,10),(424957,9),(466038,8),(408188,7),(310862,7)] (by decide +kernel) (H (vgVm 0x1041451862072882c930a40b38c44d48e vg_70 rfl) (H (vgVm 0x1021031451862072892ca30b34c38d40e3cf vg_74 rfl) (H (vgVm 0x410820c31041451862472882c930a34b3cc40d44e48f vg_77 rfl) (H (vgVm 0x821c72082492ca34b44c3cd40e vg_79 rfl) (H (vgVm 0xc20c31c62072482892ca30b3cc38d40e44f490 vg_80 rfl) (H (vgVm 0xc21031041451861c72082492ca30b34c44d38e48f vg_82 rfl) (H (vgVm 0x410821031441852862c730840944a48b vg_83 rfl) (H (vgVm 0xc11021441852462c730834944a48b vg_84 rfl) (H (vgVm 0x410820c31842452862c73083493ca48b vg_85 rfl) a6))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_87 : vgVQ 65024 pC [2146,4768,20752,24644,36096,41096] 9 := vgVn [(63389,9)] (by decide +kernel) (H (vgVm 0x820c31041c520624728830934a38b3cc vg_58 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_88 : vgVQ 32512 pI [304,2624,10408,12290,17536,20564] 9 := vgVn [(32463,9)] (by decide +kernel) (H (vgVm vw vg_58 rfl) a6) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_89 : vgVQ qN nr [176,596,1344,2562,3112] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_90 : vgVQ qN nr [530,1076,1344,2208,2632] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_91 : vgVQ 3840 nr [304,1090,1172,2152,2688] 6 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_92 : vgVQ 64512 pC [4420,6784,8354,17504,41224,49680] 9 := vgVn [(61115,8),(57181,8),(15855,7)] (by decide +kernel) (H (vgVm 0xc20c31041c52462472c828934a38b3cc vg_89 rfl) (H (vgVm 0xc21042051862472882c93ca30b38c vg_90 rfl) (H (vgVm 0xc20c31451862072892ca34b30c vg_91 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_93 : vgVQ qN nr [152,1108,1312,2090,2624] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_94 : vgVQ 480 511 [138,176,276,328] 5 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_95 : vgVQ 65024 pC [4292,4880,8242,17504,43136,49416] 9 := vgVn [(16119,8),(39821,6),(22349,6)] (by decide +kernel) (H (vgVm 0x1441851861c72882492ca30b34c vg_93 rfl) (H (vgVm 0x820c31c42052462c73083c9 vg_94 rfl) (H (vgVm 0x820c3184205246287308389 vg_94 rfl) a6))) (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_96 : vgVQ qN nr [176,596,1538,2368,3112] 7 := vgVn [] (by decide +kernel) a6 (by decide +kernel)
set_option maxHeartbeats 0 in
lemma vg_97 : vgVQ 1046528 oq [18528,37248,148752,197122,327844,557640,795648] 11 := vgVn [(1011327,10),(490935,10),(252927,10),(851453,10),(472471,8),(294325,8),(683611,8)] (by decide +kernel) (H (vgVm 0xc20c31862472482892ca34b4cc38d40e44f490 vg_87 rfl) (H (vgVm 0x1041c52062072883092ca34b38c40d44e48f vg_88 rfl) (H (vgVm 0x820c32492cb30c3cd40e450 vg_92 rfl) (H (vgVm 0x821031451c62072882ca30b34c38d48e3cf4d0 vg_95 rfl) (H (vgVm 0x1031042051c628730834944a40b48c vg_96 rfl) (H (vgVm 0x821031c42052873082c934a38b48c vg_93 rfl) (H (vgVm 0xc31042451862872c834944a4cb38c vg_90 rfl) a6))))))) (by decide +kernel)
abbrev vgBank443 : W ℕ := [55,3520,qz,14417920,pV,re,69810262081,139620524162,279241048324,567208379408]
set_option maxHeartbeats 0 in
lemma q443 : RF nx ns 14 [pe,oj,oc,oe,pZ,od,ob,oo,oi,63] := vgVtM nx ns 5 14 [pe,oj,oc,oe,pZ,od,ob,oo,oi,63] vgBank443 (fun w : ℕ => if w = oe then 69810262081 else if w = oc then 139620524162 else if w = oj then 279241048324 else if w = pe then 567208379408 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vgVpM (L:=[(1771422552064,1668074831872,9),(1443118864704,1168239640896,9),(1770613313536,1186497429504,9),(811544084480,156258795520,10),(2119580516406,1391581986866,10),(1168241487911,68728012834,10),(1856294882496,687760998464,10),(1718822050880,550322176064,10),(2050676228096,293764857856,10),(1484995168743,1444191142242,11),(1914481675767,1117765239154,11),(2050662551605,18874515504,11)]) (by decide +kernel) (H (vgVm 0x8c1902303404705a064477489c960a78b88c vg_4 rfl) (H (vgVm 0x2c1982483504305a065c74489095ca90b38c vg_6 rfl) (H (vgVm 0x8c19c2303404485a064475c890958a78b88c vg_8 rfl) (H (vgVm 0x8c19029c34c46457c64877089495ca74b58c60d78e88f vg_15 rfl) (H (vgVm 0x8c19429c37c48054c65079c8a0998a5cb4cc94d88e58f810 vg_24 rfl) (H (vgVm 0xa014c2503504345486a073085c990a48b44c4cd38e vg_33 rfl) (H (vgVm 0xa012c29031c42854c664748870994a5cb74c9cd64e58f610 vg_45 rfl) (H (vgVm 0xa012c29032843054064877084495ca74b9cc48d58e60f vg_52 rfl) (H (vgVm 0xa018c29039c44855068077085c998a74b58c78d88e60f690 vg_60 rfl) (H (vgVm 0x8c12c24c37c41c55068074884c98caa0b5cc50d98e90f5d07914d2813 vg_66 rfl) (H (vgVm 0x9419029c32c48c58069c77c928a94ba0c80d7ce90f9d07918928d3 vg_86 rfl) (H (vgVm 0xa018c29039849c5a0690730840980a70ba0c44d74e9cf9d0791892613694 vg_97 rfl) a6)))))))))))))
lemma s454 : SF nx ns 14 := i6 (q6 (b3 (bP cS)) dj (q6 (bY (bP cS)) dY (q6 (b3 (bK cS)) (q5 (bY (bG cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bJ (I cF)) (H eh a6)) a6)) (pR (bV (I b5)) (bO (I cF)) (H ef a6))) (q6 (bW (bH cS)) (q5 (b3 (bG cS)) (c5 (bW (bG cS)) dj) (pR (bV (I b5)) (bQ (I cF)) (H (q5 (bZ (bG cS)) (pS (b3 (I b8)) (bH (I cF)) (H (pS (bV (G cA)) (bD (I cF)) (H eo a6)) a6)) (pR (b3 (I b8)) (bM (I cF)) (H em a6))) a6))) (q6 (bV (bP cS)) eu (q6 (bT (bH cS)) (q5 (bW (bK cS)) (c5 (bZ (bK cS)) eu) (pR (bV (I b5)) (bO (I cF)) (H eK a6))) (q6 (bU (bM cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bJ (I cF)) (H (pS (bV (G cA)) (bN (F cF)) (H (pS (b3 (G cA)) (bI (F cF)) (H eL a6)) a6)) a6)) a6)) (q6 (bX (bM cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bJ (I cF)) (H (pS (bV (G cA)) (bN (F cF)) (H (pS (b3 (G cA)) (bI (F cF)) (H eM a6)) a6)) a6)) a6)) (q6 (bT (bM cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bJ (I cF)) (H eO a6)) a6)) (q6 (b3 (bH cS)) (pS (bV (I b5)) (bF (E cF)) (H (pS (b3 (I b8)) (bJ (I cF)) (H (pS (bV (G cA)) (bN (F cF)) (H (pS (b3 (G cA)) (bI (F cF)) (H eP a6)) a6)) a6)) a6)) q443))))))))))
set_option maxHeartbeats 0 in
lemma fH:SF ou 3838 10:=pS (bU (F cB)) (bM (F cG)) (H (a3 (bP (I cM)) dQ) (H (a3 (bD (I cM)) eJ) (H (a3 (bH (I cM)) eJ) (H (a3 (bM (I cM)) eJ) a6))))
set_option maxHeartbeats 0 in
lemma fI:SF ou oS 10:=pS (bU (F cB)) (bQ (F cG)) (H fv (H da (H (a3 (bQ (I cM)) c8) (H (a3 (bE (I cM)) c8) a6))))
set_option maxHeartbeats 0 in
lemma fJ:SF ou 3966 10:=pS (bU (F cB)) (bE (F cG)) (H (a3 (bI (I cM)) ed) (H (a3 (bN (I cM)) ed) (H (a3 (bS (I cM)) d7) a6)))
set_option maxHeartbeats 0 in
lemma fK:SF ou 4030 10:=pS (bU (F cB)) (bI (F cG)) (H (a3 (bB (F cM)) dQ) (H (a3 (bF (F cM)) dQ) (H (a3 (bJ (F cM)) dT) a6)))
lemma fL:SF qI rf 3:=a3 (bM (F cM)) eT
set_option maxHeartbeats 0 in
lemma fM:SF ou rf 10:=q5 (bW (bM cS)) fH (q6 (bZ (bM cS)) fI (q6 (bV (bM cS)) fJ (q6 (bY (bM cS)) fK (pR (bU (F cB)) (bN (F cG)) (H (a3 (bO (F cM)) eR) (H (a3 (bC (F cM)) eR) (H (a3 (bG (F cM)) eU) (H (a3 (bK (F cM)) eY) (H (a3 (bP (F cM)) eU) (H (a3 (bD (F cM)) eR) (H (a3 (bH (F cM)) eT) (H fL (H (a3 (bQ (F cM)) eT) a6)))))))))))))
set_option maxHeartbeats 0 in
lemma fN:SF tg 4086 11:=pS (bY (F cB)) (bS (F cG)) a6
lemma fP:SF re 2815 10:=a3 (bI (F cM)) (sW (bT (bQ cS)) (bX (bQ cS)) eQ)
set_option maxHeartbeats 0 in
lemma fQ:SF 3510 3068 11:=pS (b3 (F cB)) (bM (G cH)) a6
lemma fR:SF pH rf 12:=q5 (bZ (bE cS)) (q5 (bV (bE cS)) (pS (bY (I b5)) (bF (E cH)) (H (pS (bU (I b5)) (bB (E cH)) (H (pS (bX (I b5)) (bS (G cH)) (H (q5 (bY (bE cS)) (q5 (bU (bE cS)) (q5 (bX (bE cS)) (q5 (bT (bE cS)) (sW (bW (bQ cS)) (b3 (bQ cS)) di) (pR (bT (I b5)) (bQ (G cH)) (H (a3 (bF (G cN)) dk) a6))) (pR (bT (I b5)) (bE (G cH)) (H (a3 (bB (G cN)) fQ) a6))) (pR (bT (I b5)) (bI (G cH)) (H (a3 (bS (F cM)) dk) a6))) (pR (bT (I b5)) (bN (G cH)) (H fQ a6))) a6)) a6)) a6)) (pR (bY (I b5)) (bJ (E cH)) (H (q5 (bZ (bQ cS)) (pS (bW (E b5)) (bD (G cH)) (H (pS (bZ (E b5)) (bP (G cH)) (H (a3 (bN (F cM)) (sW (bT (bK cS)) (bV (bQ cS)) eg)) a6)) a6)) (pR (bW (E b5)) (bH (G cH)) (H (q5 (bY (bQ cS)) (pS (bW (F cB)) (bG (G cH)) (H (c5 (bU (bQ cS)) (pS (bW (G cA)) (bC (G cH)) (H fP a6))) a6)) (pR (bW (F cB)) (bK (G cH)) (H (a3 (bE (F cM)) ej) a6))) a6))) a6))) (pR (bY (I b5)) (bO (E cH)) (H (q5 (b3 (bM cS)) (pS (bZ (F cB)) (bJ (G cH)) (H (pS (bZ (I cB)) (bF (G cH)) (H (pS (bV (F cB)) (bB (G cH)) (H fN a6)) a6)) a6)) (pR (bZ (F cB)) (bO (G cH)) (H fM a6))) a6))
set_option maxHeartbeats 0 in
lemma fS:SF si 4090 13:=pS (bT (F b8)) (bO (E cF)) a6
lemma fT:SF nx rf 13:=q5 (bW (bE cS)) (pS (bV (I b5)) (bK (E cH)) (H (pS (b3 (E b5)) (bG (E cH)) (H (pS (bY (E b5)) (bC (E cH)) (H (pS (bX (F b8)) (bC (E cF)) (H fS a6)) a6)) a6)) a6)) (pR (bV (I b5)) (bP (E cH)) (H fR a6))
lemma fU:SF qJ 4093 6:=a3 (bK (G cN)) eU
lemma fV:SF oa 4093 6:=a3 (bD (G cN)) eU
abbrev L548:W (ℕ×ℕ):=[(nG,10),(ol,10),(qJ,7),(qg,7),(oa,7),(uu,7),(uy,8),(1105,4),(rb,4),(ug,4),(oO,4),(qh,4),(sP,4)]
abbrev I548:=l5 qd ss L548 ks
abbrev f548 (k:ℕ) (q:aa×g7):aa:=!l8 qd ss th os rG k q.1 q.2.ls q.2.pz q.2.ws
abbrev r548:W g7:=u4 os rG vy 11 [pe] qd I548
set_option maxHeartbeats 0 in
lemma c548:d8 qd ss th os rG vy 11 L548=AC:=b4 (bU (G cC)) (by decide +kernel)
abbrev o548k:W (aa×g7):=(r548).flatMap (fun s=>t6 qd os rG 10 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o548s_0:((o548k).take 79).all (f548 10)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o548s_d1:((o548k).drop 79).all (f548 10)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o548s:(o548k).all (f548 10)=AC:=U1 o548s_0 o548s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o548:(r548).all (fun s=>!l8 qd ss th os rG 11 AC s.ls s.pz s.ws)=AC:=N7 qd ss th os rG 8 r548 (by decide +kernel) o548s
lemma q548:RF qd 4093 11 [pe]:=pRL rfl c548 (H (a3 (bC (G cN)) eZ) (H (a3 (bG (G cN)) fq) (H fU (H (a3 (bP (G cN)) eR) (H fV (H (a3 (bH (G cN)) eR) (H (a3 (bM (G cN)) fc) (H (a3 (bQ (G cN)) eT) (H (a3 (bE (G cN)) eT) (H (a3 (bI (G cN)) eT) (H (a3 (bN (G cN)) eT) (H (a3 (bS (G cN)) eT) (H (a3 (bB (E cN)) eT) a6))))))))))))) o548
set_option maxHeartbeats 0 in
lemma fW:SF ti 4077 11:=pS (bY (G cC)) (bE (E cH)) a6
set_option maxHeartbeats 0 in
lemma fX:SF st 4045 11:=pS (bV (G cC)) (bI (E cH)) a6
set_option maxHeartbeats 0 in
lemma fY:SF qY 3981 11:=pS (b3 (F cA)) (bN (E cH)) a6
set_option maxHeartbeats 0 in
lemma fZ:SF tL 3725 11:=pS (bZ (G cC)) (bS (E cH)) a6
set_option maxHeartbeats 0 in
lemma f7:SF q7 653 12:=pS (bW (G cC)) (bB (I cH)) a6
lemma f8:SF rF 3965 7:=a3 (bJ (E cN)) eH
lemma f9:SF rq 3965 9:=pS (bT (E cC)) (bM (I cH)) (H f8 (H (a3 (bO (E cN)) eH) a6))
lemma ga:SF pv 3965 7:=pS (bX (E cC)) (bQ (I cH)) a6
lemma gb:SF rr 3965 9:=pS (bU (E cC)) (bE (I cH)) (H ga (H f8 a6))
set_option maxHeartbeats 0 in
lemma gc:SF oR 3965 11:=pS (bV (E cC)) (bN (I cH)) (H f9 (H gb (H (a3 (bC (E cN)) gb) (H (a3 (bG (E cN)) ga) (H ga (H (c5 (b3 (bI cS)) fU) (H (c5 (b3 (bI cS)) fV) (H (pS (bY (E cC)) (bI (I cH)) a6) a6))))))))
lemma ge:SF su 3949 12:=q5 (bT (bN cS)) (a3 (bP (E cN)) (sW (bV (bH cS)) (bZ (bH cS)) dg)) (pR (bZ (E cC)) (bS (I cH)) (H (a3 (bK (E cN)) fN) a6))
lemma gf:SF nx 4093 13:=q5 (bV (bN cS)) (q5 (bY (bN cS)) (c5 (bU (bN cS)) fT) (pR (bV (I b5)) (bC (F cH)) (H (q5 (bX (bN cS)) (pS (b3 (I b8)) (bJ (F cH)) (H (pS (bW (I b8)) (bF (F cH)) (H (pS (bZ (I b8)) (bB (F cH)) (H ge a6)) a6)) a6)) (pR (b3 (I b8)) (bO (F cH)) (H gc a6))) a6))) (pR (bV (I b5)) (bG (F cH)) (H (q5 (bW (bI cS)) (pS (b3 (G cC)) (bD (I cH)) (H (pS (bZ (G cA)) (bP (I cH)) (H (pS (bW (G cB)) (bK (I cH)) (H (q5 (bZ (bI cS)) (q5 (bV (bI cS)) (q5 (bY (bI cS)) (q5 (bU (bI cS)) (q5 (bX (bI cS)) f7 (pR (bW (G cC)) (bF (I cH)) (H (a3 (bF (E cN)) dm) a6))) (pR (bW (G cC)) (bJ (I cH)) (H fZ a6))) (pR (bW (G cC)) (bO (I cH)) (H fY a6))) (pR (bW (G cC)) (bC (I cH)) (H fX a6))) (pR (bW (G cC)) (bG (I cH)) (H fW a6))) a6)) a6)) a6)) (pR (b3 (G cC)) (bH (I cH)) (H (q5 (bT (bI cS)) (q5 (b3 (bE cS)) (pS (bU (G cC)) (bM (E cH)) (H (pS (bX (G cC)) (bH (E cH)) (H (pS (bT (G cC)) (bD (E cH)) (H (a3 (bO (G cN)) dk) a6)) a6)) a6)) (pR (bU (G cC)) (bQ (E cH)) (H (a3 (bJ (G cN)) (a3 (bF (G cM)) eC)) a6))) q548) a6))) a6))
set_option maxHeartbeats 0 in
lemma gg:SF sw 3963 10:=pS (b3 (E cC)) (bP (F cH)) (H (pS (bW (E cC)) (bK (F cH)) a6) (H (a3 (bD (E cN)) eJ) (H (a3 (bH (E cN)) eJ) a6)))
set_option maxHeartbeats 0 in
lemma gh:SF pl 4027 10:=pS (bX (F b8)) (bI (F cH)) (H (pS (bW (E cC)) (bK (F cH)) a6) (H (a3 (bQ (E cN)) dT) (H (a3 (bE (E cN)) eJ) (H (a3 (bI (E cN)) dU) a6))))
lemma gi:SF oC 4027 11:=q5 (bX (bS cS)) (pS (bU (F b8)) (bM (F cH)) (H (pS (bT (F cB)) (bG (F cG)) (H (a3 (bN (E cN)) (sW (bT (bS cS)) (bV (bQ cS)) dX)) a6)) a6)) (pR (bU (F b8)) (bE (F cH)) (H gh a6))
lemma gj:SF rl 3835 7:=pS (bX (E cA)) (bF (F cF)) a6
set_option maxHeartbeats 0 in
lemma gk:SF pc 3835 10:=pS (bZ (E cA)) (bN (F cH)) (H (a3 (bS (E cN)) ed) (H (a3 (bB (I cN)) ed) (H (a3 (bF (I cN)) d7) (H gj a6))))
lemma gl:SF qK pm 6:=a3 (bC (I cN)) eU
lemma gm:SF sH pm 3:=a3 (bG (I cN)) eT
lemma gn:SF qr pm 8:=pS (bT (I cC)) (bB (G cI)) (H (a3 (bO (I cN)) eU) (H gl (H gm a6)))
lemma gp:SF pY pm 6:=a3 (bK (I cN)) eU
lemma gq:SF r5 pm 6:=a3 (bP (I cN)) eR
lemma gt:SF oh pm 6:=a3 (bD (I cN)) eR
lemma gu:SF pc pm 9:=pS (bZ (E cA)) (bF (G cI)) (H gp (H gq (H gt (H gl a6))))
lemma gv:SF oY pm 7:=q5 (bW (bS cS)) (a3 (bM (I cN)) ga) (pR (bX (I cC)) (bJ (G cI)) (H gq a6))
lemma gw:SF pk pm 3:=a3 (bI (I cN)) eT
set_option maxHeartbeats 0 in
lemma gx:SF oC pm 11:=q5 (bW (bS cS)) (q5 (bW (bN cS)) (pS (bU (F b8)) (bM (F cH)) (H (pS (bT (F cB)) (bH (F cH)) (H (c5 (bZ (bN cS)) (pS (bU (I cA)) (bD (F cH)) (H (a3 (bM (E cN)) eQ) a6))) a6)) a6)) (pR (bU (F b8)) (bQ (F cH)) (H gg a6))) (q6 (bU (bB cT)) (q5 (b3 (bN cS)) (pS (bU (F b8)) (bM (F cH)) (H fD a6)) (pR (bU (F b8)) (bE (F cH)) (H ea a6))) (q6 (bX (bB cT)) gi (q6 (bT (bB cT)) (q5 (bY (bS cS)) (c5 (bU (bS cS)) gi) (pR (bU (F b8)) (bS (F cH)) (H gk a6))) (q6 (b3 (bS cS)) (q5 (bZ (bS cS)) (c5 (bV (bS cS)) gi) (pR (bU (F b8)) (bS (F cH)) (H (a3 (bJ (I cN)) eF) a6))) (pR (bU (F b8)) (bC (G cI)) (H gn (H gu (H gp (H gq (H (a3 (bH (I cN)) eU) (H gt (H gv (H (pS (bV (E cA)) (bO (G cI)) a6) (H (a3 (bQ (I cN)) eT) (H (a3 (bE (I cN)) eW) (H gm (H gw (H (a3 (bN (I cN)) eT) a6))))))))))))))))))
lemma gy:SF qn 4075 12:=q5 (bY (bB cT)) (a3 (bB (F cN)) ge) (pR (bU (G cA)) (bG (G cI)) (H (a3 (bS (I cN)) fW) a6))
lemma gA:SF rX 4075 12:=pS (bY (G cA)) (bK (G cI)) (H gy a6)
lemma gB:SF nz 4075 12:=pS (b3 (E b5)) (bD (G cI)) (H (pS (bV (G cA)) (bP (G cI)) (H gA a6)) a6)
lemma gC:SF nz pm 12:=q5 (bV (bB cT)) gB (pR (b3 (E b5)) (bH (G cI)) (H gx a6))
lemma gD:SF nx pm 13:=q5 (bW (bB cT)) (c5 (bZ (bB cT)) gf) (pR (bV (I b5)) (bM (G cI)) (H gC a6))
lemma gE:SF pX rg 6:=a3 (bJ (F cN)) eR
lemma gF:SF pQ rg 8:=pS (bT (G cB)) (bQ (G cI)) (H (a3 (bF (F cN)) eR) (H gE (H (a3 (bO (F cN)) eT) a6)))
lemma gG:SF qb rg 9:=pS (bZ (G cB)) (bJ (E cI)) (H (a3 (bD (F cN)) eU) (H (a3 (bH (F cN)) eR) (H gE a6)))
lemma gH:SF rx rg 9:=a3 (bM (F cN)) fp
lemma gI:SF nY rg 6:=a3 (bQ (F cN)) eU
lemma gJ:SF rI rg 6:=a3 (bI (F cN)) eU
set_option maxHeartbeats 0 in
lemma gK:SF qu rg 11:=pS (bZ (G cA)) (bO (E cI)) (H gF (H (q5 (bX (bF cT)) (q5 (bT (bF cT)) (pS (bW (G cB)) (bS (G cI)) (H (a3 (bK (F cN)) fi) a6)) (pR (bW (G cB)) (bB (E cI)) (H (q5 (b3 (bB cT)) (pS (bY (I cC)) (bI (G cI)) (H (pS (bU (I cC)) (bE (G cI)) (H (a3 (bG (F cN)) fh) a6)) a6)) (pR (bY (I cC)) (bN (G cI)) (H (a3 (bC (F cN)) dQ) a6))) a6))) (pR (bW (G cB)) (bF (E cI)) (H gF a6))) (H (a3 (bP (F cN)) eZ) (H gG (H gH (H gI (H (a3 (bE (F cN)) eR) (H gE (H gJ (H (a3 (bN (F cN)) eT) (H (a3 (bS (F cN)) eT) (H (a3 (bB (G cO)) eT) a6))))))))))))
lemma gL:SF sx qR 8:=pS (bV (I cC)) (bC (E cI)) a6
lemma gM:SF qc qR 7:=a3 (bJ (G cO)) ga
lemma gN:SF sK qR 7:=a3 (bO (G cO)) ga
set_option maxHeartbeats 0 in
lemma gO:SF qP qR 11:=pS (bW (I b8)) (bK (E cI)) (H gL (H (a3 (bF (G cO)) gb) (H gM (H gN (H (pS (bZ (I cC)) (bG (E cI)) a6) a6)))))
lemma gP:SF ot 3955 12:=pS (bV (G cA)) (bD (E cI)) (H (pS (bT (F cB)) (bP (E cI)) (H (a3 (bC (G cO)) (sW (bT (bS cS)) (b3 (bQ cS)) dX)) a6)) a6)
lemma gQ:SF qD pG 9:=a3 (bH (G cO)) (q5 (bY (bP cS)) (q5 (bX (bG cS)) (pS (bX (G cB)) (bO (E cG)) (H fi a6)) (pR (bX (G cB)) (bC (E cG)) (H (a3 (bN (G cM)) dR) a6))) (pR (bX (G cB)) (bG (E cG)) (H fg a6)))
lemma gR:SF rd pG 6:=a3 (bQ (G cO)) eU
lemma gS:SF qt pG 7:=a3 (bE (G cO)) fr
lemma gT:SF qL pG 3:=a3 (bI (G cO)) eT
lemma gU:SF ui pG 6:=a3 (bB (E cO)) eR
lemma gV:SF q8 pG 9:=pS (bT (F cC)) (bK (I cI)) (H gU (H (a3 (bF (E cO)) eU) (H gR a6)))
lemma gW:SF rK pG 3:=a3 (bC (E cO)) eT
set_option maxHeartbeats 0 in
lemma gX:SF pA pG 11:=pS (bW (E b5)) (bD (I cI)) (H (a3 (bG (G cO)) fg) (H (q5 (bY (bJ cT)) (q5 (bU (bJ cT)) (pS (b3 (G cA)) (bJ (I cI)) (H (pS (bW (G cA)) (bF (I cI)) (H (q5 (bX (bJ cT)) (q5 (bT (bJ cT)) (q5 (bP (G cT)) (pS (b3 (I cC)) (bI (E cI)) a6) (pR (b3 (I cC)) (bN (E cI)) (H (a3 (bD (G cO)) fx) a6))) (pR (b3 (I cC)) (bS (E cI)) (H (pS (bW (I cC)) (bE (E cI)) a6) a6))) (pR (b3 (I cC)) (bB (I cI)) (H (a3 (bP (G cO)) fx) a6))) a6)) a6)) (pR (b3 (G cA)) (bO (I cI)) (H (pS (bV (I cC)) (bC (E cI)) a6) a6))) (pR (b3 (G cA)) (bC (I cI)) (H (a3 (bK (G cO)) fg) a6))) (H gQ (H (a3 (bM (G cO)) gu) (H (pS (bT (E cB)) (bG (I cI)) (H gR (H gS (H gT (H (a3 (bN (G cO)) eT) (H (a3 (bS (G cO)) eT) a6)))))) (H gV (H (a3 (bJ (E cO)) eU) (H gU (H gS (H (pS (bZ (I cB)) (bP (I cI)) (H gT a6)) (H (a3 (bO (E cO)) eT) (H gW (H gT a6)))))))))))))
lemma gY:SF nx pG 13:=q5 (bQ (G cT)) (c5 (bZ (bJ cT)) gf) (pR (bV (I b5)) (bM (G cI)) (H (q5 (bV (bJ cT)) gB (pR (b3 (E b5)) (bH (I cI)) (H gX a6))) a6))
lemma gZ:SF pF 3935 6:=a3 (bG (E cO)) eJ
set_option maxHeartbeats 0 in
lemma g5:SF sy 3935 11:=pS (bU (F cC)) (bE (I cI)) (H (pS (bV (I cC)) (bC (E cI)) a6) (H (pS (bX (F cC)) (bQ (I cI)) (H gZ (H (pS (bZ (G b5)) (bM (I cI)) a6) a6))) (H (a3 (bK (E cO)) gu) (H gZ a6))))
lemma hD:SF pd 4063 3:=a3 (bE (E cO)) eT
lemma hE:SF og 4063 3:=a3 (bN (E cO)) eT
set_option maxHeartbeats 0 in
lemma hH:SF sy 4063 11:=q5 (bT (bO cT)) g5 (pR (bU (F cC)) (bN (I cI)) (H (a3 (bP (E cO)) gF) (H (a3 (bD (E cO)) gF) (H (a3 (bH (E cO)) gu) (H (pS (bT (E cB)) (bI (I cI)) (H (a3 (bM (E cO)) eU) (H (a3 (bQ (E cO)) fr) (H hD (H (a3 (bI (E cO)) eT) (H hE a6)))))) (H (a3 (bS (E cO)) eU) (H (a3 (bB (I cO)) eR) (H (a3 (bF (I cO)) eW) (H (a3 (bJ (I cO)) eT) (H hD (H hE a6)))))))))))
set_option maxHeartbeats 0 in
lemma hI:SF tN 3807 10:=pS (bY (F cC)) (bS (I cI)) (H (pS (bW (E cC)) (bK (F cH)) a6) (H (a3 (bO (I cO)) dQ) (H (a3 (bC (I cO)) eA) a6)))
set_option maxHeartbeats 0 in
lemma hJ:SF qu 4031 11:=pS (bZ (G cA)) (bP (F cI)) (H (a3 (bP (I cO)) fg) (H (a3 (bD (I cO)) gQ) (H (a3 (bH (I cO)) eZ) (H (a3 (bM (I cO)) (pS (bZ (G cB)) (bM (E cG)) (H fk (H (q5 (bV (bP cS)) (pS (bY (G cB)) (bP (E cG)) a6) (pR (bY (G cB)) (bD (E cG)) (H fk a6))) (H fl (H fm (H eX (H (a3 (bJ (E cM)) fd) (H (a3 (bO (E cM)) fd) (H fj a6)))))))))) (H (a3 (bQ (I cO)) fp) (H (a3 (bE (I cO)) (pS (bU (G cB)) (bK (E cG)) (H fe (H eY (H ff (H eX (H fj a6))))))) (H (a3 (bI (I cO)) eR) (H (a3 (bN (I cO)) eU) (H (a3 (bS (I cO)) fc) (H (a3 (bB (F cO)) fr) (H (a3 (bF (F cO)) fc) (H (a3 (bJ (F cO)) eT) (H (a3 (bO (F cO)) eT) (H (a3 (bC (F cO)) eT) (H (a3 (bG (F cO)) eT) a6)))))))))))))))
set_option maxHeartbeats 0 in
lemma hP:SF pV 3887 11:=pS (b3 (I cC)) (bD (F cI)) a6
lemma hQ:SF qj qR 9:=a3 (bD (F cO)) f9
lemma hU:SF rL qR 7:=a3 (bQ (F cO)) ga
set_option maxHeartbeats 0 in
lemma hV:SF oR qR 11:=pS (bV (E cC)) (bE (F cI)) (H hQ (H (a3 (bH (F cO)) gb) (H (a3 (bM (F cO)) gb) (H hU (H gN (H (c5 (bW (bC cT)) gJ) (H (c5 (bW (bC cT)) gI) a6)))))))
lemma hW:SF oC 3958 12:=pS (bU (F b8)) (bN (F cI)) (H (pS (bZ (E b5)) (bI (F cI)) (H (a3 (bE (F cO)) gy) a6)) a6)
lemma hZ:SF rM ov 6:=a3 (bN (F cO)) eU
lemma h6:SF qm ov 8:=pS (b3 (F b8)) (bF (G cJ)) a6
lemma ia:SF 195 ov 3:=a3 (bB (G cP)) eT
lemma ib:SF pk ov 3:=a3 (bF (G cP)) eT
lemma ic:SF pW ov 5:=pS (b3 (F cC)) (bD (G cJ)) a6
lemma ie:SF pY ov 5:=a3 (bJ (G cP)) ic
set_option maxHeartbeats 0 in
lemma ig:SF qs ov 10:=pS (bT (G cD)) (bH (G cJ)) (H hZ (H h6 (H (q5 (bU (bG cT)) (pS (bZ (F cC)) (bG (G cJ)) a6) (pR (bZ (F cC)) (bK (G cJ)) (H (q5 (bX (bG cT)) (pS (bV (F cC)) (bO (G cJ)) (H (pS (bY (F b5)) (bJ (G cJ)) (H (a3 (bS (F cO)) (sW (bT (bG cT)) (bW (bP cS)) fx)) a6)) a6)) (pR (bV (F cC)) (bC (G cJ)) (H hZ a6))) a6))) (H (pS (bW (F cC)) (bP (G cJ)) (H hZ a6)) (H ia (H ib (H ic (H ie a6))))))))
lemma ii:SF qI ov 3:=a3 (bC (G cP)) eT
lemma ij:SF px ov 5:=a3 (bG (G cP)) ic
lemma ik:SF oY ov 6:=pS (bX (I cC)) (bQ (G cJ)) a6
set_option maxHeartbeats 0 in
lemma il:SF oC ov 10:=q5 (bU (bG cT)) (q5 (b3 (bC cT)) (sW (bY (bG cT)) (bV (bG cT)) hW) (pR (bU (F b8)) (bM (G cJ)) (H hQ a6))) (pR (bU (F b8)) (bE (G cJ)) (H ib (H ii (H ij (H ie (H ik a6))))))
lemma im:SF pv ov 6:=a3 (bK (G cP)) ik
lemma ip:SF rL ov 6:=a3 (bD (G cP)) ik
lemma iq:SF oa nr 5:=pS (bX (G cD)) (bI (G cJ)) a6
lemma ir:SF q9 ov 4:=pS (bU (G cD)) (bN (G cJ)) a6
lemma it:SF rI nr 5:=a3 (bJ (E cP)) iq
abbrev L867:W (ℕ×ℕ):=[(pv,7),(oY,7),(54774411264,7),(rL,7),(ud,7),(rF,7),(ue,7),(sK,7),(oa,6),(sI,6),(qJ,6),(q9,5),(nY,6),(20406076608,5),(53700403200,5),(rI,6),(7516221888,5),(tX,6),(ut,6)]
abbrev I867:=l5 oR rW L867 kj
abbrev f867 (k:ℕ) (q:aa×g7):aa:=!l8 oR rW tj rs sT k q.1 q.2.ls q.2.pz q.2.ws
abbrev r867:W g7:=u4 rs sT vz 10 [] oR I867
set_option maxHeartbeats 0 in
lemma c867:d8 oR rW tj rs sT vz 10 L867=AC:=b4 (bV (E cC)) (by decide +kernel)
abbrev o867k:W (aa×g7):=(r867).flatMap (fun s=>t6 oR rs sT 9 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o867s_0:((o867k).take 205).all (f867 9)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o867s_1:(((o867k).drop 205).take 35).all (f867 9)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o867s_d2:((o867k).drop 240).all (f867 9)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o867s:(o867k).all (f867 9)=AC:=U1 o867s_0 (C8 o867s_1 o867s_d2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o867:(r867).all (fun s=>!l8 oR rW tj rs sT 10 AC s.ls s.pz s.ws)=AC:=N7 oR rW tj rs sT 7 r867 (by decide +kernel) o867s
lemma s867:SF oR ov 10:=pSL rfl c867 (H im (H ik (H (a3 (bP (G cP)) ik) (H ip (H (a3 (bH (G cP)) ik) (H (a3 (bM (G cP)) ik) (H (a3 (bQ (G cP)) ik) (H (a3 (bE (G cP)) ik) (H (c5 (bZ (bG cT)) iq) (H (c5 (bZ (bG cT)) (a3 (bI (G cP)) iq)) (H (c5 (bZ (bG cT)) (a3 (bN (G cP)) iq)) (H ir (H (c5 (bZ (bG cT)) (a3 (bS (G cP)) iq)) (H (a3 (bB (E cP)) ir) (H (a3 (bF (E cP)) ir) (H (c5 (bZ (bG cT)) it) (H (a3 (bO (E cP)) ir) (H (c5 (bZ (bG cT)) (a3 (bC (E cP)) iq)) (H (c5 (bZ (bG cT)) (a3 (bG (E cP)) iq)) a6))))))))))))))))))) o867
lemma iu:SF rv ov 8:=pS (bY (G cD)) (bS (G cJ)) (H ib a6)
abbrev L876:W (ℕ×ℕ):=[(7516221895,9),(qs,11),(59070221815,11),(oC,11),(oR,11),(rE,7),(rM,7),(qm,9),(qE,9),(rv,9),(qX,9),(390,4),(pk,4),(qI,4),(195,4),(145635,6),(uB,6),(qK,6)]
abbrev I876:=l5 oP sj L876 kj
abbrev f876 (k:ℕ) (q:aa×g7):aa:=!l8 oP sj tb rk sU k q.1 q.2.ls q.2.pz q.2.ws
abbrev r876:W g7:=u4 rk sU vA 12 [ob] oP I876
set_option maxHeartbeats 0 in
lemma c876:d8 oP sj tb rk sU vA 12 L876=AC:=b4 (bY (F b8)) (by decide +kernel)
abbrev o876k:W (aa×g7):=(r876).flatMap (fun s=>t6 oP rk sU 11 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o876s_0:((o876k).take 61).all (f876 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o876s_d1:((o876k).drop 61).all (f876 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o876s:(o876k).all (f876 11)=AC:=U1 o876s_0 o876s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o876:(r876).all (fun s=>!l8 oP sj tb rk sU 12 AC s.ls s.pz s.ws)=AC:=N7 oP sj tb rk sU 9 r876 (by decide +kernel) o876s
lemma q876:RF oP ov 12 [ob]:=pRL rfl c876 (H (a3 (bI (F cO)) gn) (H ig (H (a3 (bO (G cP)) ig) (H il (H s867 (H (a3 (bK (E cP)) eU) (H hZ (H h6 (H (a3 (bP (E cP)) h6) (H iu (H (a3 (bD (E cP)) iu) (H (a3 (bH (E cP)) eT) (H ib (H ii (H ia (H (a3 (bM (E cP)) ic) (H (a3 (bQ (E cP)) ic) (H (a3 (bE (E cP)) ic) a6)))))))))))))))))) o876
lemma iv:SF sL 3807 6:=a3 (bN (E cP)) eJ
lemma iw:SF qJ 3807 6:=a3 (bS (E cP)) eJ
lemma ix:SF uq 3807 6:=a3 (bB (I cP)) eJ
set_option maxHeartbeats 0 in
lemma iy:SF tk 3807 11:=pS (bJ cD) (bO (E cJ)) (H (pS (bT (E cA)) (bF (E cJ)) (H iv a6)) (H (pS (b3 (E cA)) (bJ (E cJ)) (H iw (H ix a6))) (H (a3 (bF (I cP)) gV) (H ix (H iv (H (a3 (bJ (I cP)) dT) (H iw (H (a3 (bO (I cP)) ga) (H (a3 (bC (I cP)) dU) a6)))))))))
lemma iz:SF pH 3839 12:=q5 (bY (bK cT)) (pS (bY (I b5)) (bG (E cJ)) (H (a3 (bG (I cP)) (sW (bU (bK cT)) (b3 (bQ cS)) eO)) a6)) (pR (bY (I b5)) (bK (E cJ)) (H (q5 (bX (bK cT)) iy (pR (bJ cD) (bC (E cJ)) (H (a3 (bI (E cP)) fM) a6))) a6))
lemma iA:SF tO 2943 11:=pS (bO cD) (bP (E cJ)) (H (a3 (bP (I cP)) eQ) a6)
lemma iB:SF qr 3071 7:=a3 (bQ (I cP)) eS
lemma iC:SF nq 3071 3:=a3 (bE (I cP)) eW
lemma iD:SF ur 3071 9:=a3 (bS (I cP)) (pS (bW (I cA)) (bG (G cG)) (H eU (H eV (H eS (H eW (H eX a6))))))
lemma iE:SF rH 3071 3:=a3 (bK (F cP)) eT
set_option maxHeartbeats 0 in
lemma iF:SF sA 3071 11:=q5 (bT (bD cT)) (q5 (bT (bP cT)) (pS (bT (E cD)) (bH (E cJ)) (H (pS (bT (E cC)) (bD (E cJ)) (H (c5 (bQ (E cT)) iA) a6)) a6)) (pR (bT (E cD)) (bM (E cJ)) (H (a3 (bK (I cP)) eC) a6))) (q6 (bS (E cT)) (q5 (bU (bP cT)) (pS (bT (E cD)) (bH (E cJ)) (H (pS (bT (E cC)) (bD (E cJ)) (H (c5 (bX (bP cT)) iA) a6)) a6)) (pR (bT (E cD)) (bM (E cJ)) (H (a3 (bD (I cP)) ee) a6))) (q6 (bZ (bP cT)) (q5 (bV (bP cT)) (pS (bT (E cD)) (bH (E cJ)) (H (pS (bT (E cC)) (bD (E cJ)) (H (c5 (bY (bP cT)) iA) a6)) a6)) (pR (bT (E cD)) (bM (E cJ)) (H (a3 (bH (I cP)) eC) a6))) (pR (bT (E cD)) (bE (E cJ)) (H (pS (bX (F b8)) (bQ (E cJ)) (H (a3 (bM (I cP)) eR) (H iB (H iC a6)))) (H (a3 (bI (I cP)) fq) (H (a3 (bN (I cP)) fb) (H iD (H (a3 (bB (F cP)) eU) (H (a3 (bF (F cP)) eR) (H (a3 (bJ (F cP)) eU) (H iB (H (a3 (bO (F cP)) fc) (H (a3 (bC (F cP)) eT) (H (a3 (bG (F cP)) eT) (H iC (H iE (H (a3 (bP (F cP)) eT) (H (a3 (bD (F cP)) eT) (H (a3 (bH (F cP)) fd) (H (a3 (bM (F cP)) fd) a6))))))))))))))))))))
lemma iG:SF oh nr 5:=pS (bX (E cD)) (bS (E cJ)) a6
lemma iH:SF ny nr 7:=pS (bU (E b5)) (bB (I cJ)) (H iG (H (a3 (bE (F cP)) iG) a6))
lemma iI:SF sQ nr 7:=a3 (bI (F cP)) iH
lemma iJ:SF uw nr 7:=a3 (bN (F cP)) iH
lemma iK:SF ux nr 7:=a3 (bS (F cP)) iH
lemma iL:SF rC nr 7:=a3 (bF (G cQ)) iH
lemma iM:SF qZ nr 7:=a3 (bO (G cQ)) iH
lemma iN:SF ol nr 9:=pS (b3 (I cA)) (bF (I cJ)) (H iH (H iI (H iJ (H iK (H (a3 (bB (G cQ)) iH) (H iL (H (a3 (bJ (G cQ)) iH) (H iM a6))))))))
lemma iO:SF nG nr 9:=a3 (bC (G cQ)) iN
lemma iP:SF pn ov 7:=pS (bZ (G b5)) (bM (I cI)) a6
lemma iQ:SF pa ov 9:=pS (bT (E cB)) (bJ (I cJ)) (H iP (H (a3 (bG (G cQ)) eT) (H ii (H ij (H (a3 (bK (G cQ)) ir) a6)))))
lemma iR:SF rJ 3071 3:=a3 (bQ (G cQ)) eT
lemma iS:SF qe nr 5:=a3 (bC (E cQ)) iG
lemma iT:SF pX nr 5:=a3 (bG (E cQ)) iG
lemma iU:SF rd nr 5:=a3 (bK (E cQ)) iq
lemma iV:SF pf nr 8:=pS (b3 (E cB)) (bD (I cJ)) (H (a3 (bJ (E cQ)) iq) (H (a3 (bO (E cQ)) iG) (H iS (H iT (H iU a6)))))
lemma iW:SF tm nr 5:=pS (bY (E cD)) (bH (I cJ)) a6
lemma iX:SF px nr 5:=a3 (bP (E cQ)) iq
lemma iY:SF pa nr 8:=pS (bT (E cB)) (bM (I cJ)) (H iU (H iW (H iX a6)))
lemma iZ:SF qc ov 6:=a3 (bQ (E cQ)) ik
set_option maxHeartbeats 0 in
lemma i2:SF qB nr 10:=q5 (bU (bH cT)) (q5 (bT (bH cT)) (q5 (bX (bN cS)) (pS (bY (I cB)) (bE (I cG)) (H (pS (bU (I cB)) (bQ (I cG)) (H (pS (bX (I cB)) (bC (I cJ)) (H (a3 (bH (G cQ)) fz) a6)) a6)) a6)) (pR (bY (I cB)) (bG (I cJ)) (H (pS (bU (E cD)) (bO (I cJ)) (H (a3 (bP (G cQ)) eJ) (H (a3 (bD (G cQ)) eJ) a6))) a6))) (pR (bY (I cB)) (bN (I cG)) (H iQ a6))) (q6 (bZ (bH cT)) (q5 (bT (bD cT)) (q5 (bX (bH cT)) (pS (bY (I cB)) (bE (I cG)) (H (pS (bU (I cB)) (bQ (I cG)) (H (pS (bX (I cB)) (bC (I cJ)) (H (a3 (bB (E cQ)) fz) a6)) a6)) a6)) (pR (bY (I cB)) (bG (I cJ)) (H (a3 (bS (G cQ)) fy) a6))) (pR (bY (I cB)) (bN (I cG)) (H (pS (bT (E cB)) (bK (I cJ)) (H (a3 (bM (G cQ)) fl) (H iR (H (a3 (bE (G cQ)) eT) (H (a3 (bI (G cQ)) eT) (H (a3 (bN (G cQ)) fd) a6)))))) a6))) (q6 (bV (bH cT)) (q5 (bY (bP cS)) (q5 (bX (bG cS)) (pS (bY (I cB)) (bE (I cG)) (H (pS (bU (I cB)) (bQ (I cG)) (H (pS (bX (I cB)) (bM (I cG)) (H fz a6)) a6)) a6)) (pR (bY (I cB)) (bI (I cG)) (H fy a6))) (pR (bY (I cB)) (bN (I cG)) (H fu a6))) (q6 (bY (bH cT)) (pS (bY (I cB)) (bP (I cJ)) (H (a3 (bF (E cQ)) fM) a6)) (pR (bY (I cB)) (bE (I cJ)) (H iV (H iY (H (a3 (bD (E cQ)) iV) (H iT (H iS (H (a3 (bH (E cQ)) iG) (H (a3 (bM (E cQ)) iG) (H iX (H iU (H iW (H (q5 (bU (bH cT)) iZ (pR (bW (E cB)) (bQ (I cJ)) (H iT a6))) a6)))))))))))))))
lemma i8:SF tn pG 8:=pS (bK cD) (bN (I cJ)) (H gT a6)
set_option maxHeartbeats 0 in
lemma ja:SF qF pG 10:=pS (bT (I cD)) (bB (F cJ)) (H (a3 (bE (E cQ)) eS) (H (a3 (bI (E cQ)) fl) (H (a3 (bN (E cQ)) fl) (H (a3 (bS (E cQ)) (q5 (bY (bP cS)) (a3 (bB (I cM)) (sW (bZ (bD cS)) (bW (bD cS)) fy)) (pR (bV (I cB)) (bS (I cG)) (H fB a6)))) (H i8 (H gW (H (a3 (bB (I cQ)) fd) (H (a3 (bF (I cQ)) fd) (H (pS (bP cD) (bS (I cJ)) a6) a6)))))))))
lemma jb:SF pw pm 7:=a3 (bC (I cQ)) fc
lemma jc:SF qF 4093 10:=q5 (bW (bI cS)) (c5 (bT (bM cT)) ja) (pR (bT (I cD)) (bJ (F cJ)) (H (a3 (bK (I cQ)) iD) a6))
lemma jd:SF pw nr 7:=a3 (bH (I cQ)) iH
lemma je:SF ou nr 8:=a3 (bM (I cQ)) iV
lemma jf:SF pF nr 5:=a3 (bI (I cQ)) iq
lemma jg:SF qH nr 5:=a3 (bS (I cQ)) iq
set_option maxHeartbeats 0 in
lemma jh:SF qF nr 10:=q5 (bX (bQ cT)) ja (q6 (bT (bQ cT)) (q5 (bV (bB cT)) (c5 (bP (I cT)) ja) (pR (bT (I cD)) (bJ (F cJ)) (H (pS (bW (I cA)) (bF (F cJ)) (H (a3 (bJ (I cQ)) eR) (H (a3 (bO (I cQ)) gv) (H jb (H (a3 (bG (I cQ)) eT) (H gw a6)))))) a6))) (q6 (bQ (I cT)) jc (q6 (bZ (bM cT)) (q5 (bS (G cT)) (c5 (bZ (bO cT)) jc) (pR (bT (I cD)) (bM (F cJ)) (H (q5 (bY (bM cT)) (pS (bX (E b5)) (bD (F cJ)) (H (pS (bM cD) (bP (F cJ)) (H (q5 (bU (bM cT)) (q5 (bX (bM cT)) (a3 (bD (I cQ)) (sW (bT (bQ cS)) (bX (bD cS)) dI)) (pR (bY (I cD)) (bG (F cJ)) (H (pS (bU (I cD)) (bC (F cJ)) a6) a6))) (pR (bY (I cD)) (bK (F cJ)) (H (pS (bX (I cD)) (bO (F cJ)) a6) a6))) a6)) a6)) (pR (bX (E b5)) (bH (F cJ)) (H (a3 (bP (I cQ)) gn) a6))) a6))) (q6 (bV (bM cT)) (pS (bT (I cD)) (bQ (F cJ)) (H fM a6)) (pR (bT (I cD)) (bE (F cJ)) (H iJ (H jd (H je (H (a3 (bQ (I cQ)) iq) (H (a3 (bE (I cQ)) iq) (H jf (H (a3 (bN (I cQ)) iG) (H jg (H (a3 (bB (F cQ)) iG) a6))))))))))))))
lemma ji:SF qk 4086 11:=a3 (bO (F cQ)) (sW (bX (bE cT)) (bU (bE cT)) gy)
lemma jj:SF qO 4086 11:=pS (bZ (E b5)) (bP (G cH)) (H ji a6)
set_option maxHeartbeats 0 in
lemma jk:SF pV 3711 10:=pS (b3 (I cC)) (bF (G cK)) a6
lemma jl:SF oy 3711 10:=pS (b3 (G cA)) (bO (G cK)) (H (pS (bW (G cA)) (bJ (G cK)) (H jk a6)) a6)
set_option maxHeartbeats 0 in
lemma jm:SF pl 3838 10:=pS (bX (F b8)) (bZ (G cK)) (H (pS (bW (E cC)) (bK (F cH)) a6) (H (a3 (bH (F cQ)) eA) (H (a3 (bM (F cQ)) dR) a6)))
set_option maxHeartbeats 0 in
lemma jn:SF ry 3070 11:=pS (bT (F cD)) (b3 (G cK)) (H (a3 (bQ (F cQ)) ed) (H (a3 (bE (F cQ)) fb) (H (a3 (bI (F cQ)) c8) (H (c5 (bY (bI cT)) iB) (H (c5 (bY (bI cT)) iE) (H (c5 (bY (bI cT)) iR) a6))))))
set_option maxHeartbeats 0 in
lemma jo:SF ry 3966 11:=pS (bT (F cD)) (O (bT (E cK))) (H (a3 (bN (F cQ)) ed) (H (a3 (bS (F cQ)) d4) (H (a3 (bB (G cR)) d7) (H (a3 (bF (G cR)) gj) (H (c5 (bV (bI cT)) ib) (H (a3 (bJ (G cR)) cW) a6))))))
lemma jp:SF qM rf 6:=a3 (bO (G cR)) eU
lemma jq:SF pk rf 3:=a3 (N (bV (G cR))) eT
set_option maxHeartbeats 0 in
lemma jr:SF ry rf 11:=q5 (bZ (bE cS)) jn (q6 (bV (bM cS)) jo (pR (bT (F cD)) (O (bU (E cK))) (H (pS (bX (F cD)) (N (bT (E cK))) (H jp (H fL a6))) (H (a3 (O (bU (G cR))) fb) (H (a3 (N (bU (G cR))) fw) (H (a3 (bY (G cR)) eU) (H (a3 (O (bV (G cR))) eR) (H jp (H (pS (b3 (E cC)) (bX (E cK)) (H jq a6)) (H fL (H jq (H (a3 (bZ (G cR)) eT) (H (a3 (O (bW (G cR))) eT) (H (a3 (N (bW (G cR))) eT) (H (a3 (b3 (G cR)) eT) (H (a3 (bB (E cR)) eT) a6))))))))))))))))
lemma js:SF sM nr 7:=a3 (bF (E cR)) iH
lemma jt:SF sO nr 7:=a3 (bO (E cR)) iH
lemma ju:SF qM nr 5:=a3 (O (bV (E cR))) iq
set_option maxHeartbeats 0 in
lemma jv:RF nz nr 11 [ob]:=q6 (bU (bH cT)) (q5 (bZ (bE cT)) (sW (bV (bE cT)) (bU (bE cT)) gC) (pR (b3 (E b5)) (bY (G cK)) (H (q5 (bY (bE cT)) (pS (bW (E b5)) (O (bU (G cK))) (H jl a6)) (pR (bW (E b5)) (N (bU (G cK))) (H iQ a6))) a6))) (q6 (bV (bH cT)) (sW (bT (bN cT)) (bU (bE cT)) (q5 (bW (bH cS)) (q5 (b3 (bG cS)) (sW (bV (bH cS)) (bZ (bH cS)) dh) (pR (b3 (E b5)) (bD (F cG)) (H (q5 (bY (bH cS)) (pS (bV (G cA)) (bK (F cG)) (H fD a6)) (pR (bV (G cA)) (bP (F cG)) (H (q5 (bZ (bG cS)) (sW (bX (bH cS)) (bU (bH cS)) eo) (pR (b3 (G cA)) (bJ (F cG)) (H ei a6))) a6))) a6))) q438)) (q6 (bP (F cT)) (q5 (bU (bI cT)) (pS (b3 (E b5)) (N (bW (G cK))) (H (q5 (bX (bI cT)) (pS (bU (F b8)) (O (bW (G cK))) (H (c5 (bT (bI cT)) jj) a6)) (pR (bU (F b8)) (bE (F cH)) (H jm a6))) a6)) (pR (b3 (E b5)) (bB (G cK)) (H (q5 (bO (F cT)) (pS (bV (G cA)) (N (bV (G cK))) (H jl a6)) (pR (bV (G cA)) (bN (F cJ)) (H (pS (bQ cD) (O (bV (G cK))) (H (a3 (bC (F cQ)) eR) (H (a3 (bG (F cQ)) eU) (H (a3 (bK (F cQ)) iP) (H (a3 (bP (F cQ)) eT) (H (a3 (bD (F cQ)) eT) a6)))))) a6))) a6))) (q6 (bT (bQ cT)) (sW (bZ (bI cT)) (bU (bE cT)) gC) (q6 (bV (bM cT)) (pS (b3 (E b5)) (N (bU (E cK))) (H jr a6)) (pR (b3 (E b5)) (bY (E cK)) (H js (H (a3 (bJ (E cR)) iH) (H iH (H jt (H iY (H (a3 (O (bU (E cR))) iG) (H jf (H (a3 (N (bU (E cR))) iq) (H jg (H (a3 (bY (E cR)) iq) (H ju a6))))))))))))))))
set_option maxHeartbeats 0 in
lemma jw:SF qs pm 10:=pS (bT (G cD)) (bZ (E cK)) (H (c5 (bY (bN cT)) iL) (H jb (H (a3 (N (bV (E cR))) fr) (H (q5 (bW (bS cS)) (a3 (O (bW (E cR))) (sW (bU (bN cT)) (bW (bD cS)) f9)) (pR (bU (F cD)) (O (bV (E cK))) (H (a3 (bZ (E cR)) fc) a6))) (H (pS (bW (F cC)) (N (bV (E cK))) (H gp a6)) (H gw a6))))))
set_option maxHeartbeats 0 in
lemma jx:SF pJ qR 10:=pS (bU (I b8)) (O (bT (I cK))) (H hU (H gM a6))
lemma jy:SF pL pG 11:=q5 (bQ (G cT)) (pS (bY (I b8)) (N (bW (E cK))) (H (pS (bU (I b8)) (N (bV (I cK))) (H (a3 (bB (I cR)) (sW (bX (bE cT)) (bU (bE cT)) gA)) a6)) a6)) (pR (bY (I b8)) (bZ (I cK)) (H (q5 (bZ (bN cT)) (c5 (bV (bN cT)) fG) (pR (bX (F cB)) (O (bV (I cK))) (H (a3 (b3 (E cR)) fw) a6))) a6))
lemma jz:SF rB nr 7:=a3 (O (bU (I cR))) iH
lemma kc:SF qC nr 8:=a3 (O (bV (I cR))) iV
lemma kd:SF sJ nr 5:=a3 (O (bW (I cR))) iq
set_option maxHeartbeats 0 in
lemma ke:RF pL nr 11 [od,ob,oo]:=q6 (bV (bM cT)) (q5 (bU (bS cT)) (c5 (bX (bS cT)) jy) (pR (bY (I b8)) (b3 (E cK)) (H (q5 (bZ (bE cS)) (q5 (bT (bS cT)) (pS (bT (G cD)) (b3 (I cK)) (H (c5 (bQ (F cT)) (pS (bU (F cD)) (N (bW (I cK))) (H (pS (b3 (I cB)) (O (bW (I cK))) (H (a3 (bO (I cR)) fP) a6)) a6))) a6)) (pR (bT (G cD)) (O (bT (F cK))) (H (a3 (bJ (I cR)) fw) a6))) (pR (bT (G cD)) (N (bT (F cK))) (H (a3 (bF (I cR)) fb) a6))) a6))) (pR (bY (I b8)) (N (bV (F cK))) (H jz (H iL (H jd (H (q5 (bX (bN cT)) (a3 (N (bU (I cR))) iu) (pR (bZ (F cC)) (bK (G cJ)) (H jd a6))) (H (a3 (bY (I cR)) iV) (H iV (H kc (H (q5 (bY (bH cT)) (pS (bN cD) (bX (F cK)) (H (a3 (N (bV (I cR))) (sW (bY (bS cT)) (bV (bS cT)) fM)) a6)) (pR (bN cD) (O (bU (F cK))) (H kc a6))) (H (q5 (bU (bH cT)) (pS (bU (I b8)) (bY (F cK)) (H ip (H iZ (H im (H (c5 (bZ (bG cT)) kd) (H (a3 (N (bW (I cR))) ir) a6)))))) (pR (bU (I b8)) (O (bV (F cK))) (H (q5 (bX (bQ cT)) (a3 (bZ (I cR)) i8) (pR (bZ (G cB)) (N (bU (F cK))) (H jz a6))) a6))) (H (a3 (b3 (I cR)) iq) (H (a3 (O (bT (F cR))) iq) (H kd (H it (H (a3 (N (bT (F cR))) iG) (H (a3 (bX (F cR)) iG) (H (a3 (O (bU (F cR))) iG) (H (a3 (N (bU (F cR))) iG) (H (a3 (bY (F cR)) iq) (H (a3 (O (bV (F cR))) iq) (H iT (H ju a6))))))))))))))))))))))
abbrev L1235:W (ℕ×ℕ):=[(ol,10),(nG,10),(qB,11),(oR,11),(qF,11),(nz,12),(pL,12),(pH,12),(pw,8),(ny,8),(rC,8),(up,8),(sM,8),(qG,8),(sO,8),(39738300736,8),(qZ,8),(ux,8),(56706993460,8),(sQ,8),(52626398272,8),(pa,9),(ou,9)]
abbrev I1235:=l5 nx sd L1235 kh
abbrev f1235 (k:ℕ) (q:aa×g7):aa:=!l8 nx sd s4 rR sV k q.1 q.2.ls q.2.pz q.2.ws
abbrev r1235:W g7:=u4 rR sV vB 13 [py,pe,oj,oc,oe,pZ,od,ob,oo,oi,63] nx I1235
set_option maxHeartbeats 0 in
lemma c1235:d8 nx sd s4 rR sV vB 13 L1235=AC:=b4 (bV (I b5)) (by decide +kernel)
abbrev o1235k:W (aa×g7):=(r1235).flatMap (fun s=>t6 nx rR sV 12 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235s_0:((o1235k).take 7).all (f1235 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235s_1:(((o1235k).drop 7).take 11).all (f1235 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235s_2:(((o1235k).drop 18).take 13).all (f1235 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235s_d3:((o1235k).drop 31).all (f1235 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235s:(o1235k).all (f1235 12)=AC:=U1 o1235s_0 (C8 o1235s_1 (C8 o1235s_2 o1235s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1235:(r1235).all (fun s=>!l8 nx sd s4 rR sV 13 AC s.ls s.pz s.ws)=AC:=N7 nx sd s4 rR sV 10 r1235 (by decide +kernel) o1235s
lemma q1235:RF nx nr 13 [py,pe,oj,oc,oe,pZ,od,ob,oo,oi,63]:=pRL rfl c1235 (H iN (H iO (H i2 (H (q5 (bU (bH cT)) s867 (pR (bV (E cC)) (bI (I cJ)) (H iO a6))) (H jh (H (q5 (bX (bN cT)) (q5 (bZ (bF cT)) (pS (b3 (E b5)) (bS (F cJ)) (H (pS (bW (E b5)) (bD (G cH)) (H jj a6)) a6)) (pR (b3 (E b5)) (bB (G cK)) (H (q5 (bY (bF cT)) (q5 (bU (bF cT)) (sW (bT (bE cT)) (bV (bG cT)) gP) (pR (bV (G cA)) (bI (F cJ)) (H (q5 (bS (I cT)) (pS (b3 (G cA)) (bJ (I cI)) (H (c5 (bZ (bQ cT)) (pS (bW (G cA)) (bF (I cI)) (H (q5 (bV (bQ cT)) (q5 (bY (bQ cT)) (q5 (bU (bQ cT)) (pS (b3 (I cC)) (bI (E cI)) a6) (pR (b3 (I cC)) (bN (E cI)) (H (a3 (bJ (F cQ)) fx) a6))) (pR (b3 (I cC)) (bS (E cI)) (H (pS (bW (I cC)) (bE (E cI)) a6) a6))) (pR (b3 (I cC)) (bB (I cI)) (H (a3 (bF (F cQ)) fx) a6))) a6))) a6)) (pR (b3 (G cA)) (bO (I cI)) (H gL a6))) a6))) (pR (bV (G cA)) (bN (F cJ)) (H gH a6))) a6))) jv) (H (q5 (bT (bQ cT)) (q5 (bV (bB cT)) (pS (bY (I b8)) (N (bW (E cK))) (H (pS (bU (I b8)) (O (bW (E cK))) (H (a3 (N (bW (E cR))) jj) a6)) a6)) (pR (bY (I b8)) (b3 (E cK)) (H jw a6))) (q6 (bX (bN cT)) (q5 (bZ (bF cT)) (pS (bY (I b8)) (N (bU (I cK))) (H (pS (bX (F cB)) (O (bU (I cK))) (H (pS (bY (F cD)) (bX (I cK)) (H ji a6)) a6)) a6)) (pR (bY (I b8)) (bY (I cK)) (H (q5 (bY (bF cT)) jx (pR (bU (I b8)) (N (bT (I cK))) (H gG a6))) a6))) (q6 (bX (bQ cT)) jy ke))) (H (q5 (bP (F cT)) (sW (bZ (bS cT)) (bU (bE cT)) iz) (pR (bY (I b5)) (bZ (F cK)) (H i2 a6))) (H jd (H iH (H iL (H (a3 (N (bV (F cR))) iH) (H js (H (a3 (bZ (F cR)) iH) (H jt (H (a3 (O (bW (F cR))) iH) (H iM (H iK (H (a3 (N (bW (F cR))) iH) (H iI (H (a3 (b3 (F cR)) iH) (H iY (H je a6))))))))))))))))))))))) o1235
lemma kf:RF nx nr 13 [pZ,od,ob,oo,oi,63]:=q6 (bY (bH cT)) (q5 (bZ (bC cT)) (c5 (bV (bC cT)) fT) (pR (bV (I b5)) (bC (F cH)) (H (q5 (bY (bC cT)) (pS (b3 (I b8)) (bH (E cI)) (H (pS (bV (G cA)) (bC (F cI)) (H (pS (b3 (G cA)) (bQ (F cI)) (H (q5 (bU (bC cT)) (q5 (bX (bC cT)) (a3 (bP (F cO)) (sW (bT (bC cT)) (bZ (bH cS)) dZ)) (pR (bW (G cA)) (bH (F cI)) (H hP a6))) (pR (bW (G cA)) (bM (F cI)) (H (a3 (bK (F cO)) eQ) a6))) a6)) a6)) a6)) (pR (b3 (I b8)) (bQ (E cI)) (H hJ a6))) a6))) (q6 (bU (bH cT)) (q5 (bT (bK cT)) (c5 (bP (E cT)) gY) (pR (bV (I b5)) (bB (E cJ)) (H (q5 (bU (bG cT)) (q5 (b3 (bC cT)) (pS (bY (F b8)) (bS (F cI)) (H hW a6)) (pR (bY (F b8)) (bB (G cJ)) (H hV a6))) q876) a6))) (q6 (bP (F cT)) (q5 (bZ (bK cT)) (c5 (bV (bK cT)) gD) (pR (bV (I b5)) (bP (E cH)) (H iz a6))) (q6 (bZ (bH cT)) (q5 (bO (I cT)) (c5 (bZ (bD cT)) gY) (pR (bV (I b5)) (bB (E cJ)) (H (q5 (bV (bD cT)) (q5 (bY (bD cT)) (pS (bY (F b8)) (bS (F cI)) (H (pS (bU (F b8)) (bN (F cI)) (H (pS (bZ (E b5)) (bI (F cI)) (H (a3 (bN (F cM)) (sW (bT (bK cS)) (b3 (bQ cS)) eg)) a6)) a6)) a6)) (pR (bY (F b8)) (bB (G cJ)) (H (q5 (bU (bD cT)) (c5 (bX (bD cT)) hV) (pR (bV (E cC)) (bI (E cJ)) (H (a3 (bQ (F cP)) (a3 (bJ (G cM)) ee)) a6))) a6))) (pR (bY (F b8)) (bN (E cJ)) (H iF a6))) a6))) (q6 (bV (bH cT)) (sW (bT (bN cT)) (bX (bK cS)) s454) q1235))))
lemma s1247 : SF nx nr 13 := i6 (q6 (bV (bM cT)) fT (q6 (bQ (I cT)) gf (q6 (bT (bQ cT)) gD (q6 (bX (bN cT)) (q5 (bZ (bF cT)) (c5 (bV (bF cT)) fT) (pR (bV (I b5)) (bC (F cH)) (H (q5 (bY (bF cT)) (q5 (bU (bF cT)) (pS (b3 (I b8)) (bH (E cI)) (H gP a6)) (pR (b3 (I b8)) (bM (E cI)) (H gO a6))) (pR (b3 (I b8)) (bQ (E cI)) (H gK a6))) a6))) (q6 (bX (bQ cT)) gY (q6 (bZ (bM cT)) (q5 (bS (G cT)) (c5 (bZ (bO cT)) gf) (pR (bV (I b5)) (bM (G cI)) (H (q5 (bV (bO cT)) (q5 (bY (bO cT)) (pS (b3 (E b5)) (bD (G cI)) (H (pS (bV (G cA)) (bC (F cI)) (H (pS (b3 (G cA)) (bO (F cI)) (H (a3 (bK (I cO)) (sW (bT (bS cS)) (b3 (bQ cS)) dX)) a6)) a6)) a6)) (pR (b3 (E b5)) (bG (F cI)) (H (q5 (bU (bO cT)) (pS (bY (E b5)) (bF (F cI)) (H (pS (bW (F cB)) (bB (F cI)) (H (a3 (bG (I cO)) (sW (bT (bQ cS)) (bX (bO cT)) en)) a6)) a6)) (pR (bY (E b5)) (bJ (F cI)) (H hI a6))) a6))) (pR (b3 (E b5)) (bK (F cI)) (H hH a6))) a6))) kf))))))
set_option maxHeartbeats 0 in
lemma s_dup2_13 : U 33814345695 kh 13 := a3 (f:=nx) (g:=B nr) (e:=[(3,5),(9,11),(15,17),(21,23),(27,29),(33,35)]) (by decide +kernel) s1247
set_option maxHeartbeats 0 in
lemma s_full_aone : U oN kg 14 := i6 (c4 8726282760 (d:=B 1535) (by decide +kernel) (o8 [] (pS (bS cD) (O (bW (F cK))) (H (c5 (bS (F cT)) s454) a6))) (pR (bS cD) (N (bW (F cK))) (H (c5 (c:=B nr) (by decide +kernel) s1247) a6)))
set_option maxHeartbeats 0 in
lemma s_full_all : U oN kh 14 := i6 (c4 py (d:=B ns) (by decide +kernel) (o8 [] s_full_aone) (pR (bS cD) (b3 (F cK)) (H s_dup2_13 a6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY : d0 c9 14 := d6 (c5 (c:=B nr) (by decide +kernel) s_full_all)
end Cert
lemma lU:y8 (Mq.map (fun p=>(i0:ℕ).testBit (6*p.1.val+p.2.val)))=i0:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Dz g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19023446394:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j4 c9 (M5 c9) (h7 C3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp oD i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h7 C3 i=0
      . exact Or.inl hx0
      . by_cases hx1:h7 C3 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (nC Mt (Nat.le_of_not_lt h))
 have hfin:h7 (Q0 C.gates C3) C.output=i0:=by
  rw [← lU,h7,nJ,List.map_map]
  congr 1;unfold C3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O5 (nu2:=1) (nK i0 C.gates hF Lo.1 Lo.2.1 12 C3 (M5 c9) Mt oW hinv C.output hfin) hs (by rw [jK];exact hN)
 rw [← Lo.2.2] at hb
 exact mY hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem pT (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19023446394:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124963__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ec:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[1,7]⟩,⟨.or,[4,10]⟩,⟨.or,[9,11]⟩,⟨.or,[12,3]⟩,⟨.or,[12,8]⟩,⟨.and,[13,17]⟩,⟨.or,[18,14]⟩,⟨.or,[19,2]⟩,⟨.or,[15,5]⟩,⟨.or,[19,21]⟩,⟨.and,[16,22]⟩,⟨.or,[21,8]⟩,⟨.and,[20,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem pN:PEqualNP.MetaComplexity.FanInTwo Ec:=by
 intro g hg
 simp only [Ec,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124963__k15_aux
open PEqualNP.Outside.V_meta_124963__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124963__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19023446394 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19023446394 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ec, pN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => pT C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
