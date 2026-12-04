import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124896__k15_aux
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
def i0:ℕ:=11566281994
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

section Cert
abbrev SF (M a K:ℕ):=U M (B a) K
abbrev RF (M a K:ℕ) (r:W ℕ):=a4 M (B a) K r
set_option maxHeartbeats 0 in
lemma pS {M a K t n m g b:ℕ} {ln:W (ℕ×ℕ)} (hi:i5 M t n m=AC) (ha:a9 M g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K [] M (l5 M t ln (B a))).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC:=by decide +kernel):U M (B a) K:=d9 (b4 hi ha) hl hr
set_option maxHeartbeats 0 in
lemma pR {M a K t n m g b:ℕ} {req:W ℕ} {ln:W (ℕ×ℕ)} (hi:i5 M t n m=AC) (ha:a9 M g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K req M (l5 M t ln (B a))).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC:=by decide +kernel):a4 M (B a) K req:=b6 (b4 hi ha) hl hr
lemma pSL {M t n m g b K:ℕ} {ln:W (ℕ×ℕ)} {a:ℕ} {inpw:W J} (hI:inpw=l5 M t ln (B a)) (hc:d8 M t n m g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K [] M inpw).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC):U M (B a) K:=i6 (lL (hI ▸ Cx hc) hl hr)
lemma pRL {M t n m g b K:ℕ} {ln:W (ℕ×ℕ)} {a:ℕ} {req:W ℕ} {inpw:W J} (hI:inpw=l5 M t ln (B a)) (hc:d8 M t n m g b K ln=AC) (hl:∀ p∈ln,U p.1 (B a) (p.2-1)) (hr:(u4 m g b K req M inpw).all (fun s=>!l8 M t n m g K AC s.ls s.pz s.ws)=AC):a4 M (B a) K req:=lL (hI ▸ Cx hc) hl hr
lemma sM {M K a':ℕ} (a:ℕ) (hc:(B a).all (fun x=>(B a').contains x)=AC) (h:U M (B a') K):U M (B a) K:=c5 hc h
lemma sW {M a' k1 k2:ℕ} (a:ℕ) (hA:(B a).all (fun x=>(B a').contains x)=AC) (hk:Nat.ble k1 k2=AC) (h:U M (B a') k2):U M (B a) k1:=Kc (Nat.ble_eq.mp hk) (c5 hA h)
lemma rSp {M K a w a':ℕ} {req:W ℕ} (hA:(B a).all (fun x=>x==w||(B a').contains x)=AC) (h1:U M (B a') K) (h2:a4 M (B a) K (w::req)):a4 M (B a) K req:=c4 w hA (o8 req h1) h2
lemma sSp {M K a w a':ℕ} (hA:(B a).all (fun x=>x==w||(B a').contains x)=AC) (h1:U M (B a') K) (h2:a4 M (B a) K [w]):U M (B a) K:=i6 (c4 w hA (o8 [] h1) h2)
abbrev aA:=68719476672
abbrev aB:=19327353984
abbrev aC:=1056964608
abbrev aD:=16515072
abbrev aE:=67628437376
abbrev aG:=1090785345
abbrev aH:=17452565520
abbrev aI:=4363141380
abbrev aJ:=33294251968
abbrev aK:=2181570690
abbrev aL:=68719218624
abbrev aM:=45801971712
abbrev aO:=67628691328
abbrev aP:=3222011904
abbrev aQ:=34905131040
abbrev aR:=11998593024
abbrev aS:=26843649600
abbrev aT:=67645734912
abbrev aU:=65446874880
abbrev aV:=16361780160
abbrev aW:=68719472640
abbrev aX:=20719862976
abbrev aY:=67612438400
abbrev aZ:=8726282760
abbrev bA:=50175937408
abbrev bB:=9814671360
abbrev bC:=63265549952
abbrev bD:=54539059200
abbrev bE:=42540468672
abbrev bF:=50164067200
abbrev bG:=33294124992
abbrev bH:=34359738367
abbrev bI:=11811205120
abbrev bJ:=16361779200
abbrev bK:=45812809728
abbrev bM:=16110120960
abbrev bN:=68719476735
abbrev bO:=51266718656
abbrev bP:=28353601536
abbrev bQ:=3728256
abbrev bS:=68719214592
abbrev bT:=7518028224
abbrev bU:=67628687360
abbrev bV:=37077647360
abbrev bW:=51266911168
abbrev bX:=16110121920
abbrev bY:=51266908160
abbrev bZ:=67628433408
abbrev b3:=11998638080
abbrev b5:=528220160
abbrev b8:=3271557120
abbrev cA:=603982080
abbrev cB:=38177341440
abbrev cC:=58902187392
abbrev cD:=29444126400
abbrev cE:=50478186496
abbrev cF:=63265308672
abbrev cG:=0x20820
abbrev cH:=58888031616
abbrev cI:=31632774976
abbrev cJ:=32723560320
abbrev cK:=63250345600
abbrev cL:=0x820820
abbrev cM:=1311040
abbrev cN:=45812981760
abbrev cO:=14176801600
abbrev cP:=13962052416
abbrev cQ:=32723437440
abbrev cR:=788532160
abbrev cS:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cT:=67662249984
abbrev cU:=68702699520
abbrev cV:=45108338688
abbrev cW:=13962105664
abbrev cX:=31625054016
abbrev cY:=16357847040
abbrev cZ:=43620761600
abbrev c6:=0x7fffffffffffffff
abbrev c8:=16110060480
abbrev da:=32220243840
abbrev db:=67612180480
abbrev dc:=63265546240
abbrev dd:=32715696000
abbrev de:=27924104832
abbrev df:=19332071424
abbrev dg:=61083746304
abbrev dh:=46903767040
abbrev di:=59992968640
abbrev dj:=46182170624
abbrev dk:=50163875840
abbrev dl:=24702092736
abbrev dm:=16357848000
abbrev dn:=66588503936
abbrev dp:=11995710144
abbrev dq:=15036112896
abbrev dr:=41439725952
abbrev ds:=12884902656
abbrev dt:=54525955200
abbrev du:=25769805312
abbrev dv:=9663713280
abbrev dw:=681574400
abbrev dx:=11566281984
abbrev dy:=0x7ffffffffffffffffffffffff
abbrev dz:=11814088704
abbrev dB:=63265312384
abbrev dC:=14176748352
abbrev dD:=19629342720
abbrev dE:=68702703552
abbrev dF:=46182346752
abbrev dG:=50164064256
abbrev dH:=15036056448
abbrev dI:=61083749888
abbrev dJ:=14180209472
abbrev dK:=14417920
abbrev dL:=50176125824
abbrev dM:=33294249984
abbrev dN:=32220120960
abbrev dP:=32723558400
abbrev dQ:=20406076608
abbrev dR:=0x20820820
abbrev dS:=26172456960
abbrev dT:=12884951040
abbrev dU:=6442451328
abbrev dV:=0x20820820820820
abbrev dW:=67645738944
abbrev dX:=57153194688
abbrev dY:=33814218688
abbrev dZ:=50176122880
abbrev d4:=46903590912
abbrev d7:=67662254016
abbrev ea:=66588499968
abbrev eb:=32220241920
abbrev ec:=26850203200
abbrev ed:=28360417280
abbrev ee:=11998638784
abbrev ef:=15032442880
abbrev eg:=27917395584
abbrev eh:=0xffffffffffffffff
abbrev ei:=0xffffffffffffffffffffffff
abbrev ej:=51266715648
abbrev ek:=7518056896
abbrev el:=47982840576
abbrev em:=14176800768
abbrev en:=42949836800
abbrev eo:=23628088704
abbrev ep:=30534534912
abbrev er:=13958697792
abbrev es:=15032443776
abbrev et:=47244823296
abbrev eu:=83886400
abbrev ev:=30072112896
abbrev ew:=10649600
abbrev ex:=0x820820820820820820820
abbrev ey:=66571997056
abbrev ez:=66588246016
abbrev eA:=49085337600
abbrev eB:=65446871040
abbrev eC:=27262977600
abbrev eD:=7633633728
abbrev eE:=47983017984
abbrev eF:=44722028544
abbrev eG:=23991420288
abbrev eH:=0x20820820820
abbrev eI:=0x820820820820820
abbrev eJ:=60129775104
abbrev eK:=1040441344
abbrev eL:=68702957568
abbrev eM:=0xfffffffffffffffffffffffff
abbrev eN:=16361718720
abbrev eO:=56720624896
abbrev eP:=62292233856
abbrev eQ:=72057594037927935
abbrev eR:=55629843648
abbrev eS:=50478382016
abbrev eT:=251719680
abbrev eU:=16361717760
abbrev eV:=255652800
abbrev eW:=66572251008
abbrev eX:=67662512064
abbrev eY:=33285998528
abbrev eZ:=28998219456
abbrev fa:=33814345664
abbrev fb:=67612434432
abbrev fc:=11998593728
abbrev fd:=54526160000
abbrev fe:=61069069824
abbrev ff:=13962104832
abbrev fg:=0x20820820820820820820
abbrev fh:=65447120640
abbrev fi:=11029185792
abbrev fj:=11549017344
abbrev fk:=18014398509481983
abbrev fl:=28998108864
abbrev fm:=16106189760
abbrev fo:=7633662400
abbrev fp:=15270994816
abbrev fq:=32723435520
abbrev fr:=65431146240
abbrev fs:=28360310784
abbrev ft:=11995754496
abbrev fu:=25769902080
abbrev fv:=30534647808
abbrev fw:=25081939392
abbrev fx:=27924211328
abbrev fy:=15267324800
abbrev fz:=65447116800
abbrev fB:=1022365440
abbrev fC:=62292467712
abbrev fD:=66572247040
abbrev fE:=29451093696
abbrev fF:=22785032896
abbrev fG:=56079420032
abbrev fH:=37590138880
abbrev fI:=48330178560
abbrev fJ:=15270993920
abbrev fK:=27924209664
abbrev fL:=0x820820820820820820
abbrev fM:=0x2c644c7588de
abbrev fN:=1152921504606846975
abbrev fP:=0x6476886c970a74b44e3902c820a
abbrev fQ:=0x50780938a68b28d58d70f8917d56578db44f
abbrev fR:=0x48d60e78f6547d581b
abbrev fS:=0xffffffffffffffffffffffffffffffffffff
abbrev fT:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fU:=0x2468c77c878680b5525d34d46d82d91da19821d858
abbrev fV:=0x8488c97ca20d24f2913d445535651955b59d81b662
abbrev fW:=0x6c62478483c754a1cc28e4cc61218c79430e4967da88e694214394
abbrev fX:=0x68680750938a1cc4cf61278f1894953165957c989b6cf849255
abbrev fY:=0x2462c75525d36d88d981a7987dd858
abbrev fZ:=0x1c678660828930918b2c964e70f74880e7db38f88985b6cf8cf3c9
abbrev f7:=0x50780938a68b54d88f7117cd3566575978db
abbrev f8:=0x28780938768b50d54758f5d11cd7cd34f6517118db88f
abbrev f9:=0xe0e0701e0380f0380e01c01e03c038038000004082010042200978f
abbrev ga:=0xe0e0701e0380f0380e01c01e03c03803ffffe040820100422009870
abbrev gb:=0xe0e0701e0380f0380e01c01e03c0380380000040820100422009000
abbrev gc:=0x1ffffffffffffff8000000000000001ffff000
abbrev ge:=0x100802004010000100000000000000000202080000000804892000
abbrev gf:=0x1ffffffffffffff8000000000000001b76d000
abbrev gg:=0x10080200401000011ffffffffffffff8020208000000081b76d000
abbrev gh:=0x100802004010000100000000000000000202080000000800000000
abbrev gi:=0x7ffffffe00000000000000000000000000fffe0000000
abbrev gj:=0x7060301c038000000000600e00c00c01c01c0c0010400771c8120010
abbrev gk:=0x7ffffffe0000000000000000000000000088e20000000
abbrev gl:=0x7060301c0387ffffffe0600e00c00c01c01c0c001040088e28120010
abbrev gm:=0x7060301c038000000000600e00c00c01c01c0c001040000008120010
abbrev gn:=0x1fffffff8000000000000000000000000000007fff00000000000
abbrev gp:=0x1818000000000e00c0e0380700300300e00e03010238ee08000240020
abbrev gq:=0x1fffffff800000000000000000000000000000471100000000000
abbrev gr:=0x18181fffffff8e00c0e0380700300300e00e030102471108000240020
abbrev gt:=0x1818000000000e00c0e0380700300300e00e030102000008000240020
abbrev gu:=0x1ff800007fe000000000007ff80000000001f003e0007000
abbrev gv:=0x2024120200101108004048024044080010040204001100220005081
abbrev gw:=0x1ff800007fe000000000007ff80000000000e001c0002000
abbrev gx:=0x20241203ff90110ffe40480240440fff90040204000e001c0002081
abbrev gy:=0x2024120200101108004048024044080010040204000000000000081
abbrev gz:=0x1fe000000000000000000000003ff8000000003f800000000078000
abbrev gA:=0x94001204408822050220a81241480002482414003882211040068102
abbrev gB:=0x1fe000000000000000000000003ff8000000003c000000000010000
abbrev gC:=0x95fe1204408822050220a812414bff8248241403c082211040010102
abbrev gD:=0x94001204408822050220a81241480002482414000082211040000102
abbrev gE:=0x1ffc00000001fe00000000000078007f
abbrev gF:=0x120a0a048050240281409412400009414824800408104422080700070
abbrev gG:=0x1ffc00000001fe00000000000008000f
abbrev gH:=0x120a0a04805024028140941241ffc94148249fe40810442208008000f
abbrev gI:=0x120a0a048050240281409412400009414824800408104422080000000
abbrev gJ:=0x1fe000000000000ff8000000000000000000001fc000000fc00000000
abbrev gK:=0x1140c028050940009421040821021081082221c0208808c04892204
abbrev gL:=0x1fe000000000000ff8000000000000000000001e00000007000000000
abbrev gM:=0x1ff140c02805094ff8942104082102108108223e00208807004892204
abbrev gN:=0x1140c02805094000942104082102108108222000208800004892204
abbrev gO:=0xffe007ff00000003ffe000000007fe0000001e0f0001800f80
abbrev gP:=0x10000080000402010000008010020000080810010080001000800
abbrev gQ:=0xffe007ff00000003ffe000000007fe0000000e070000800780
abbrev gR:=0x100ffe807ff40201003ffe801002007fe8081000e070000800780
abbrev gS:=0x10000080000402010000008010020000080810000000000000000
abbrev gT:=0x1ff0000000000001ffc00000000000000000007e000001e000000
abbrev gU:=0x48480091122408824080020910a20a4124110902046004411a000408
abbrev gV:=0x1ff0000000000001ffc0000000000000000000380000004000000
abbrev gW:=0x4849ff9112240882409ffe0910a20a41241109020380044104000408
abbrev gX:=0x48480091122408824080020910a20a41241109020000044100000408
abbrev l_0:=[(b3,9)]
abbrev l_1:=[(bG,11)]
abbrev l_2:=[(bX,11)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI0:((((((i5 ey 10737419520 55834577536 16777215&&i5 dW 10737419520 56908319424 4294967295)&&i5 dE 11559503104 57143200448 0x1fffffffffffffffffff)&&i5 aL 11566056704 57153161920 0xfffffffffffffffffffffffffffffffffff)&&(((i5 aA dx dX cS&&i5 fD 10737639424 55834607616 16777215)&&i5 67645992960 10737643520 56908349440 bH)&&i5 eL 11559727104 57143230464 0xffffffffffffffffffff))&&(((i5 aW 11566280704 57153191936 0x7fffffffffffffffffffffffffffffffffff&&i5 ez 10743709696 55844536320 16777215)&&i5 cT 10743971840 56918278144 bH)&&i5 bS 11566055424 57153159168 0xffffffffffffffffffff))&&(((i5 cU 11559501824 57143197696 bH&&i5 aR 10756554752 1242038272 1048575)&&i5 aX 2432697344 18287165632 1048575)&&i5 fE 11029185536 18421908160 eh))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI1:((((((i5 bT 2147746048 5370282176 262143&&i5 bB 8606711808 1207959552 15)&&i5 dY fi fF dy)&&i5 aD 6553600 9961472 511)&&(((i5 dz 10739789824 1074298880 262143&&i5 cV 10739654656 34368684032 1048575)&&i5 aP 2147745792 1074266112 15)&&i5 bI 10737430528 1073774592 255))&&(((i5 dF 10739920896 35442425856 bH&&i5 dG 11274444800 38889619456 bN)&&i5 aM 11274428416 34527543296 1048575)&&i5 cN 11276525568 34536456192 bN))&&(((i5 dZ 11276541952 38899580928 c6&&i5 cB 2701393920 35475947520 1048575)&&i5 bY 11293585408 39973322752 eM)&&i5 aT 10737418240 56908316672 255))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI2:((((((i5 dH 10739515648 4296540800 1048575&&i5 bA 11276386560 38899550848 36028797018963967)&&i5 49085156160 9145942272 39939213888 fN)&&i5 bE 2701394176 39839074496 36028797018963967)&&(((i5 eN 10756555008 5605163712 fN&&i5 bO 11293425920 39973292736 0x7ffffffffffffffffffffff)&&i5 eA 9146093568 39939244032 eh)&&i5 dh 11293569024 35610198016 c6))&&(((i5 dI 9401533440 51682216448 bN&&i5 dB 11549017088 51716295296 c6)&&i5 cH 2952791296 55935240320 bH)&&i5 cC 2956985600 55945201792 fN))&&(((i5 eO 809501952 55911122944 bH&&i5 aU 9401533696 56045341184 c6)&&i5 aE fj fG ei)&&i5 eP 10743710720 51548523136 bH))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI3:((((((i5 cD 11022709760 18421416640 eh&&i5 aS 8590005248 18253644352 1048575)&&i5 bP 11005927424 17347674112 1048575)&&i5 aB 2147484672 17179869312 15)&&(((i5 cI 8881788160 22750986816 dy&&i5 cW 8592314624 5369791040 bN)&&i5 dJ 8609091840 5571117632 eQ)&&i5 31625172800 8875234560 22749938240 eh))&&(((i5 31146115072 8596488192 22549626880 65535&&i5 31632654336 8881700864 22750953472 bN)&&i5 31632773120 8881786880 22750986240 c6)&&i5 cX 8875148544 22749905472 bH))&&(((i5 cO 8606732544 5570069056 bH&&i5 dK 4456448 9961472 63)&&i5 59070218240 2151940096 56918278144 2097151)&&i5 59992965120 2974023680 57018941440 fk))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI4:((((((i5 di 2974024960 57018943680 ei&&i5 eR 2974024704 52655818944 c6)&&i5 b3 10756567040 1242071040 bH)&&i5 bJ 10756583424 5605195776 eh)&&(((i5 45108166656 10739515392 34368651264 511&&i5 bK 11276386304 34536423424 1048575)&&i5 44034162688 8592293888 35441868800 511)&&i5 46170898432 10737418240 35433480192 15))&&(((i5 fH 2147745792 35442393088 255&&i5 dj 10739777536 35442393088 65535)&&i5 d4 11293425664 35610165248 bN)&&i5 45801799680 11274289152 34527510528 511))&&(((i5 41439723520 2684354560 38755368960 255&&i5 15267266560 10737418240 4529848320 255)&&i5 dk 11274289152 38889586688 32767)&&i5 bF 11274445056 38889622144 c6))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI5:((((((i5 bX 10739806464 5370315456 eh&&i5 50478189504 10739777792 39738411712 1125899906842623)&&i5 eS 10739937536 39738444480 dy)&&i5 bW 11293585664 39973325504 0x3ffffffffffffffffffffffffffffffffffffff)&&(((i5 cP 8592294144 5369758272 1048575&&i5 65514495808 8596706560 56917789248 eM)&&i5 cE 10739777536 39738408960 16777215)&&i5 ej 11293425664 39973289984 fk))&&(((i5 fl 10743972864 18254136000 bN&&i5 dl 2151941376 22550151360 bH)&&i5 bG 10743973120 22550151872 eQ)&&i5 d7 10743973120 56918280896 0x1fffffffffffffffffff))&&(((i5 257920 222464 35456 16777215&&i5 262080 226560 35520 bH)&&i5 67645996992 10737644800 56908352192 0x1ffffffffffffffffffff)&&i5 68702961600 11559728384 57143233216 fS))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI6:((((((i5 bM 10739806208 5370314752 bH&&i5 eT 16805888 234913792 65535)&&i5 cY 10754224128 5603622912 bN)&&i5 62400 28928 33472 65535)&&(((i5 fm 10737447168 5368742592 bN&&i5 dm 10754224384 5603623616 c6)&&i5 aV 10756583680 5605196480 dy)&&i5 ek 2147774720 5370282176 bN))&&(((i5 16357785600 10754195456 5603590144 32767&&i5 eU 10756554752 5605163008 bH)&&i5 fo 2164289792 5469372608 bN)&&i5 eV 19165440 236487360 c6))&&(((i5 117469632 16806144 100663488 1048575&&i5 dL 11276542208 38899583616 ei)&&i5 fI 8592293888 39737884672 32767)&&i5 ea 10743930880 55844569088 eQ))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI7:((((((i5 eW 10737640704 55834610304 eQ&&i5 dn 10743932160 55844571776 eM)&&i5 eX 10744198400 56918313664 fS)&&i5 1057222656 822308864 234913792 4294967295)&&(((i5 3933120 2359552 1573568 32767&&i5 c8 10739777792 5370282688 bH)&&i5 eY 10737419520 22548579008 16777215)&&i5 aJ 10744067328 22550184640 dy))&&(((i5 7987200 6381568 1605632 32767&&i5 8253440 6647808 1605632 2097151)&&i5 dM 10744066048 22550183936 fk)&&i5 32220119040 10743709696 21476409344 65535))&&(((i5 eb 10743799808 21476442112 bH&&i5 da 10743801088 21476442752 c6)&&i5 ec 8596558848 18253644352 bH)&&i5 7722816 6640896 1081920 4294967295))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI8:((((((i5 31146235712 8596575488 22549660224 c6&&i5 eZ 10744050688 18254168768 c6)&&i5 dN 10743710976 21476409984 bN)&&i5 7989120 6382848 1606272 bH)&&(((i5 511180800 274726912 236453888 32767&&i5 494141440 291766272 202375168 32767)&&i5 391905280 289669120 102236160 65535)&&i5 b5 291766272 236453888 33554431))&&(((i5 33814216704 11029184512 22785032192 eQ&&i5 33814343680 11029278720 22785064960 dy)&&i5 fa 11029280000 22785065664 fT)&&i5 fb 11542945792 56069488640 eQ))&&(((i5 bU 11549237248 56079450112 eM&&i5 aO 11549238528 56079452800 fT)&&i5 fJ 10739539968 4531453952 bH)&&i5 fp 10739540224 4531454592 fk))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI9:((((((i5 db 11542724608 56069455872 16777215&&i5 bZ 11549016064 56079417344 fk)&&i5 ed 11012218880 17348198400 bH)&&i5 dc 11549220864 51716325376 c6)&&(((i5 eB 9401532416 56045338624 bH&&i5 dd 11005945088 21709750912 eh)&&i5 fq 11012145152 21711290368 bH)&&i5 dP 11012235264 21711323136 eh))&&(((i5 cJ 11012236544 21711323776 eM&&i5 32715571200 11005853696 21709717504 32767)&&i5 cQ 11012146432 21711291008 c6)&&i5 bQ 2121984 1606272 1048575))&&(((i5 cK 11542930432 51707415168 eh&&i5 aY 11542947072 56069491328 eM)&&i5 754977600 553648384 201329216 32767)&&i5 721423040 553648128 167774912 4095))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI10:((((((i5 251659200 16777472 234881728 4095&&i5 cR 553648384 234883776 2097151)&&i5 51254397888 11291066624 39963331264 1125899906842623)&&i5 11814089408 10739789824 1074299584 bN)&&(((i5 184550080 16777216 167772864 31&&i5 9814671936 8606711808 1207960128 255)&&i5 dp 10754195456 1241514688 262143)&&i5 fc 10756554752 1242038976 bH))&&(((i5 ee 10756567040 1242071744 eQ&&i5 67612184448 11542725888 56069458560 fk)&&i5 fd 2952995840 51573164160 bH)&&i5 bC 11549221888 51716328064 eM))&&(((i5 cF 11549016064 51716292608 bN&&i5 fK 10743783424 17180426240 262143)&&i5 15204352 6291456 8912896 15)&&i5 62292230144 10743709696 51548520448 65535))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI11:(i5 33294123008 10743971840 22550151168 33554431&&i5 bN 11566281994 57153194741 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA0:(((((((a9 ey 0 0 14 []&&a9 dW 0x20 0x1f 14 [(ey,15)])&&(a9 dE 0x20 0x1f 14 [(dW,15)]&&a9 aL 0x20 0x1f 14 [(dE,15)]))&&(a9 aA 0x20 0x1f 14 [(aL,15)]&&a9 fD 0 0 14 []))&&(a9 67645992960 0x20 0x1f 14 [(fD,15)]&&a9 eL 0x20 0x1f 14 [(67645992960,15)]))&&((((a9 aW 0x20 0x1f 14 [(eL,15)]&&a9 aA 0x20 0x1f 14 [(aW,15)])&&(a9 ez 0 0 14 []&&a9 cT 0x20 0x1f 14 [(ez,15)]))&&(a9 bS 0x20 0x1f 14 [(cT,15)]&&a9 aW 0x20 0x1f 14 [(bS,15)]))&&(a9 cU 0x20 0x1f 14 [(db,15)]&&a9 bS 0x20 0x1f 14 [(cU,15)])))&&((((a9 aR 0 0 7 []&&a9 aX 0 0 6 [])&&(a9 fE cL 0x8e38e2 10 [(aR,8),(aX,7),(dQ,7),(eC,7)]&&a9 bT 0 0 7 []))&&(a9 bB 0 0 3 []&&a9 aD 0 0 13 []))&&(a9 cT 0x20 0x1f 13 [(aD,14)]&&a9 bS 0x20 0x1f 13 [(cT,14)])))&&((((a9 aL 0x20 0x1f 13 [(bS,14)]&&a9 aL 0x20 0x20 13 [(dY,13)])&&(a9 aA 0x20 0x20 14 [(aL,14)]&&a9 dz 0 0 7 []))&&(a9 cV 0 0 6 []&&a9 aP 0 0 3 []))&&(a9 bI 0 0 4 []&&a9 dF cL 0x9258a1 9 [(dz,8),(cV,7),(aP,4),(bI,5)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA1:(((((((a9 dG 0x20 0x23 8 [(ef,5)]&&a9 aM 0 0 6 [])&&(a9 cN 0x20 0x21 8 [(aM,7)]&&a9 dZ dR 0x268e3861 10 [(dG,9),(cN,9),(dq,7),(cV,7),(bV,4)]))&&(a9 cB 0 0 7 []&&a9 aR 0 0 6 []))&&(a9 bY 0x820820820820 0xa289639218a2 12 [(dF,10),(bM,10),(dZ,11),(cB,8),(cY,9),(aR,7),(b8,4),(bV,4)]&&a9 aT 0 0 13 []))&&((((a9 cU 0x20 0x1f 13 [(aT,14)]&&a9 bS 0x20 0x1f 13 [(cU,14)])&&(a9 aW 0x20 0x1f 13 [(bS,14)]&&a9 aW 0x20 0x20 13 [(bY,13)]))&&(a9 aA 0x20 0x20 14 [(aW,14)]&&a9 dH 0 0 6 []))&&(a9 bA cL 0x9a38a2 10 [(el,8),(dr,8),(dH,7),(ds,4)]&&a9 49085156160 cG 0x238a2 10 [(el,8),(dC,8),(cP,7)])))&&((((a9 bE cG 0x228a2 10 [(dr,8),(eD,8),(bT,8)]&&a9 eN 0x820 0x8a2 10 [(bT,8),(dC,8)])&&(a9 bO 0x820820820820 0xa25924861861 12 [(bA,11),(49085156160,11),(bE,11),(eN,11),(dC,8),(bT,8),(cP,7),(ds,4)]&&a9 cU 0x20 0x1f 13 [(aC,14)]))&&(a9 aL 0x20 0x20 13 [(bO,13)]&&a9 eA cG 0x238a2 10 [(eE,8),(em,8),(eF,7)]))&&(a9 dh cG 0x238e2 10 [(dz,8),(aM,7),(eF,7)]&&a9 bY fL 0xa28a25965964924861 12 [(eA,11),(dh,11),(dz,8),(em,8),(eE,8),(aR,7),(cV,7),(44034330624,7),(dq,7),(en,4),(bB,4),(cZ,4)])))&&((((a9 dI 0 0 8 []&&a9 dB cG 0x23862 10 [(de,8),(dI,9),(bD,7)])&&(a9 cH 0x20 0x21 8 [(dt,7)]&&a9 cC 0x820820820 0x9a38e38e1 10 [(cH,9),(bD,7),(dt,7),(eG,7),(eo,7),(df,4)]))&&(a9 eO 0 0 7 []&&a9 aU dR 0x268a1861 10 [(30541874944,9),(fr,9),(dI,9),(eO,8),(du,4)]))&&(a9 aE eH 0x23924861861 12 [(dB,11),(cC,11),(cQ,11),(aU,11),(fs,8),(de,8),(cH,9)]&&a9 aL 0x20 0x20 13 [(aE,13)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA2:(((((((a9 aU cG 0x268e2 10 [(el,8),(fe,7),(cZ,4)]&&a9 cC cG 0x238e2 10 [(dr,8),(bD,7),(dt,7)])&&(a9 bA cL 0x9a38a2 10 [(el,8),(dr,8),(bK,7),(cZ,4)]&&a9 eP 0 0 7 []))&&(a9 cD cG 0x23862 10 [(aX,8),(28991141568,9),(ft,7)]&&a9 cD cG 0x238a2 10 [(eg,8),(bP,8),(aX,7)]))&&(a9 aS 0 0 6 []&&a9 bP 0 0 6 []))&&((((a9 aB 0 0 3 []&&a9 cD eI 0x9a69a68e38e38e3 10 [(aS,7),(bP,7),(ft,7),(eC,7),(aX,7),(eg,7),(aB,4),(dS,4),(dD,4),(bB,4)])&&(a9 cI dR 0x279e48a2 11 [(cX,9),(30541987840,9),(aS,7),(fu,4),(du,4)]&&a9 cW 0 0 8 []))&&(a9 dJ cG 0x21862 10 [(dC,8),(cW,9),(14180208640,9)]&&a9 cI 0x20 0x20 11 [(dJ,11)]))&&(a9 31625172800 cG 0x268e2 10 [(dC,8),(fv,7),(dT,4)]&&a9 31146115072 0 0 11 [])))&&((((a9 31632654336 0x20 0x1f 11 [(31146115072,12)]&&a9 31632773120 0x20 0x1f 11 [(31632654336,12)])&&(a9 cI 0x20 0x1f 11 [(31632773120,12)]&&a9 cI 0x20 0x20 11 [(31625172800,11)]))&&(a9 cX cG 0x24861 8 [(eC,7),(ep,7),(du,4)]&&a9 cO cG 0x24861 8 [(em,7),(er,7),(dT,4)]))&&(a9 cI eH 0x279249248a2 11 [(cX,9),(cO,9),(fv,7),(er,7),(aS,7),(em,7),(dv,4)]&&a9 dK 0 0 11 [])))&&((((a9 59070218240 0x20 0x1f 11 [(dK,12)]&&a9 59992965120 0x20 0x1f 11 [(59070218240,12)])&&(a9 di 0x20 0x1f 11 [(59992965120,12)]&&a9 di 0x20 0x20 11 [(cC,11)]))&&(a9 eR cL 0x8a28a2 9 [(aX,7),(bD,7),(cB,7),(dQ,7)]&&a9 bE cL 0x965962 9 [(cB,7),(aP,4),(bV,4),(dU,4)]))&&(a9 di fL 0x9e79e49249218628a2 11 [(dl,9),(fw,9),(cH,9),(eR,10),(bE,10),(cB,7),(dQ,7),(aX,7),(bD,7),(aB,4),(aP,4),(b8,4)]&&a9 b3 0x820 0x921 8 [(aR,7),(dv,4)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA3:(((((((a9 bJ 0x820 0x862 9 [(em,7),(eU,8)]&&a9 bJ 0x20 0x20 9 l_0)&&(a9 45108166656 0 0 8 []&&a9 bK 0x20 0x1f 8 [(45108166656,9)]))&&(a9 cN 0x20 0x1f 8 [(bK,9)]&&a9 cN 0x20 0x20 8 [(aM,8)]))&&(a9 44034162688 0 0 8 []&&a9 46170898432 0 0 8 []))&&((((a9 fH 0 0 8 []&&a9 dj 0 0 9 [])&&(a9 dj 0x20 0x20 9 [(fH,9)]&&a9 dj 0x20 0x20 9 [(46170898432,9)]))&&(a9 dj 0x20 0x20 9 [(44034162688,9)]&&a9 d4 0x20 0x1f 9 [(dj,10)]))&&(a9 dh 0x20 0x1f 9 [(d4,10)]&&a9 dh 0x20 0x20 9 [(cN,9)])))&&((((a9 dh 0x20 0x20 9 l_0&&a9 45801799680 0 0 8 [])&&(a9 41439723520 0 0 8 []&&a9 15267266560 0 0 8 []))&&(a9 dk 0 0 9 []&&a9 dk 0x20 0x20 9 [(15267266560,9)]))&&(a9 dk 0x20 0x20 9 [(41439723520,9)]&&a9 dk 0x20 0x20 9 [(45801799680,9)])))&&((((a9 dG 0x20 0x1f 9 [(dk,10)]&&a9 bF 0x20 0x1f 9 [(dG,10)])&&(a9 bF 0x20 0x20 9 [(49392315264,9)]&&a9 bF 0x20 0x20 9 [(47983020800,9)]))&&(a9 bX cL 0x9658a2 9 [(es,7),(er,7),(dU,4),(aP,4)]&&a9 dF 0 0 7 []))&&(a9 50478189504 0 0 8 []&&a9 eS cG 0x218a3 10 [(et,7),(dF,8),(50478189504,9)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA4:(((((((a9 eS 0x20 0x20 10 [(bX,10)]&&a9 bW dV 0x259618a28a28e3 12 [(cO,9),(47983020800,9),(bE,10),(bJ,10),(dh,10),(bF,10),(eS,11),(cB,7),(aM,7)])&&(a9 cP 0 0 5 []&&a9 65514495808 eI 0x9269a69a68e38e3 10 [(eJ,7),(et,7),(aS,7),(er,7),(ds,4),(en,4),(fu,4),(dT,4),(dv,4),(cP,6)]))&&(a9 cE 0x20 0x1f 11 [(12320768,12)]&&a9 ej 0x20 0x1f 11 [(cE,12)]))&&(a9 bO 0x20 0x1f 11 [(ej,12)]&&a9 bO 0x20 0x20 11 [(bE,11)]))&&((((a9 bO 0x20 0x20 11 [(bA,11)]&&a9 bE cL 0x965962 9 [(630458688,7),(cM,4),(cA,4),(dU,4)])&&(a9 bO fL 0x9e79e79e79248618a2 11 [(766774080,9),(c8,9),(bE,10),(bA,10),(221512512,7),(cP,7),(eu,4),(dU,4),(ds,4),(cM,4),(cA,4),(3146496,4)]&&a9 fl 0 0 8 []))&&(a9 dl 0 0 7 []&&a9 bG eH 0x269a28e3861 10 [(31146116928,9),(fl,9),(ev,7),(de,7),(dl,8),(aB,4),(du,4)]))&&(a9 cT 0x20 0x1f 11 [(aD,12)]&&a9 d7 0x20 0x1f 11 [(cT,12)])))&&((((a9 d7 0x20 0x20 11 l_1&&a9 dE 0x20 0x1f 12 [(1056968640,13)])&&(a9 aL 0x20 0x1f 12 [(dE,13)]&&a9 aL 0x20 0x20 12 [(d7,12)]))&&(a9 aL 0x20 0x20 12 [(bO,12)]&&a9 257920 0 0 13 []))&&(a9 262080 0x20 0x1f 13 [(257920,14)]&&a9 67645996992 0x20 0x1f 13 [(262080,14)])))&&((((a9 68702961600 0x20 0x1f 13 [(67645996992,14)]&&a9 aA 0x20 0x1f 13 [(68702961600,14)])&&(a9 aA 0x20 0x20 13 [(aL,13)]&&a9 bM cG 0x24961 9 [(dz,8),(2662400,4),(ef,5)]))&&(a9 eT 0 0 10 []&&a9 cY 0x20 0x1f 10 [(eT,11)]))&&(a9 bJ 0x20 0x1f 10 [(cY,11)]&&a9 bJ 0x20 0x20 10 [(bM,10)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA5:(((((((a9 62400 0 0 11 []&&a9 fm 0x20 0x1f 11 [(62400,12)])&&(a9 dm 0x20 0x1f 11 [(fm,12)]&&a9 aV 0x20 0x1f 11 [(dm,12)]))&&(a9 aV 0x20 0x20 11 [(bJ,11)]&&a9 ek 0 0 8 []))&&(a9 bM 0x20 0x21 8 [(ff,7)]&&a9 bX cL 0x8e3861 10 [(ek,9),(bM,9),(3461952,7),(es,7)]))&&((((a9 cY 0x20 0x1f 11 [(eT,12)]&&a9 bJ 0x20 0x1f 11 [(cY,12)])&&(a9 aV 0x20 0x1f 11 [(bJ,12)]&&a9 aV 0x20 0x20 11 l_2))&&(a9 16357785600 0 0 10 []&&a9 eU 0x20 0x1f 10 [(16357785600,11)]))&&(a9 bJ 0x20 0x1f 10 [(eU,11)]&&a9 bJ 0x20 0x20 10 [(b3,10)])))&&((((a9 bM cG 0x24861 8 [(ff,7),(dq,7),(2662400,4)]&&a9 cO 0 0 7 [])&&(a9 dJ cL 0x965862 9 [(ff,7),(cO,8),(dT,4),(dv,4)]&&a9 fo 0 0 7 []))&&(a9 bI 0x20 0x20 4 [(dv,4)]&&a9 dm cL 0x924861 9 [(fo,8),(cO,8),(bI,5),(ef,5)]))&&(a9 eV 0x20 0x24 8 [(3194880,4)]&&a9 117469632 0 0 5 [])))&&((((a9 aV 0x20820820820820820 0x259a79e78a3921862 11 [(bM,9),(dJ,10),(dm,10),(dq,7),(ek,8),(eV,9),(dT,4),(2662400,4),(3194880,4),(2928640,5),(117469632,6)]&&a9 dZ 0x820 0x8a2 9 [(aM,7),(cV,7)])&&(a9 dL dR 0x278e4862 11 [(41439881600,9),(dZ,10),(cV,7),(749914880,8),(ew,4)]&&a9 fI 0 0 11 []))&&(a9 cE 0x20 0x20 12 [(50465865728,12)]&&a9 cE 0x20 0x20 12 [(fI,12)]))&&(a9 cE 0x20 0x20 12 [(12320768,12)]&&a9 ej 0x20 0x1f 12 [(cE,13)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA6:(((((((a9 bY 0x20 0x1f 12 [(ej,13)]&&a9 bW 0x20 0x1f 12 [(bY,13)])&&(a9 bW 0x20 0x20 12 [(dL,12)]&&a9 bW 0x20 0x20 12 [(aV,12)]))&&(a9 ea 0x20 0x1f 10 [(ez,11)]&&a9 ea 0x20 0x20 10 [(eb,10)]))&&(a9 eW 0x20 0x1f 11 [(257920,12)]&&a9 dn 0x20 0x1f 11 [(eW,12)]))&&((((a9 dn 0x20 0x20 11 [(ea,11)]&&a9 dW 0x20 0x1f 12 [(4032,13)])&&(a9 d7 0x20 0x1f 12 [(dW,13)]&&a9 eX 0x20 0x1f 12 [(d7,13)]))&&(a9 eX 0x20 0x20 12 [(dn,12)]&&a9 1057222656 0x20 0x1f 13 [(eK,14)]))&&(a9 eL 0x20 0x1f 13 [(1057222656,14)]&&a9 aW 0x20 0x1f 13 [(eL,14)])))&&((((a9 aA 0x20 0x1f 13 [(aW,14)]&&a9 aA 0x20 0x20 13 [(eX,13)])&&(a9 aA 0x20 0x20 13 [(bW,13)]&&a9 3933120 0 0 10 []))&&(a9 c8 0x20 0x1f 10 [(3933120,11)]&&a9 bX 0x20 0x1f 10 [(c8,11)]))&&(a9 bX 0x20 0x20 10 [(bM,10)]&&a9 eY 0x20 0x1f 11 [(1984,12)])))&&((((a9 bG 0x20 0x1f 11 [(eY,12)]&&a9 aJ 0x20 0x1f 11 [(bG,12)])&&(a9 aJ 0x20 0x20 11 l_2&&a9 7987200 0 0 11 []))&&(a9 8253440 0x20 0x1f 11 [(7987200,12)]&&a9 dM 0x20 0x1f 11 [(8253440,12)]))&&(a9 aJ 0x20 0x1f 11 [(dM,12)]&&a9 aJ 0x20 0x20 11 l_1)))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA7:(((((((a9 32220119040 0 0 10 []&&a9 eb 0x20 0x1f 10 [(32220119040,11)])&&(a9 da 0x20 0x1f 10 [(eb,11)]&&a9 da 0x20 0x20 10 [(fx,10)]))&&(a9 aJ 0x20 0x20 11 [(da,11)]&&a9 ec 0 0 7 []))&&(a9 7722816 0 0 7 []&&a9 7722816 0x20 0x20 7 [(3461952,7)]))&&((((a9 31146235712 dV 0x24924965961862 9 [(3461952,7),(ec,8),(7722816,8),(cM,4),(3146496,4),(3194880,4),(5506368,5),(7341824,5),(3461120,5)]&&a9 eZ dR 0x24965961 9 [(ec,8),(aP,4),(df,4),(2662400,4),(2928640,5)])&&(a9 dN 0 0 7 []&&a9 7989120 0x20 0x20 7 [(bQ,7)]))&&(a9 da dR 0x25961862 9 [(bQ,7),(dN,8),(7989120,8),(2662400,4),(df,4)]&&a9 bX cL 0x9658a2 9 [(bQ,7),(3461952,7),(cM,4),(aP,4)]))&&(a9 aJ fg 0x269e79e79e78e4861861 11 [(31146235712,10),(eZ,10),(da,10),(bX,10),(bQ,7),(dN,8),(df,4),(3194880,4),(2662400,4),(cM,4),(aP,4),(3146496,4),(27924103168,5)]&&a9 511180800 0 0 11 [])))&&((((a9 494141440 0 0 11 []&&a9 391905280 0 0 11 [])&&(a9 b5 0 0 12 []&&a9 b5 0x20 0x20 12 [(255590400,12)]))&&(a9 b5 0x20 0x20 12 [(391905280,12)]&&a9 b5 0x20 0x20 12 [(460062720,12)]))&&(a9 b5 0x20 0x20 12 [(494141440,12)]&&a9 b5 0x20 0x20 12 [(511180800,12)])))&&((((a9 33814216704 0x20 0x1f 12 [(b5,13)]&&a9 33814343680 0x20 0x1f 12 [(33814216704,13)])&&(a9 fa 0x20 0x1f 12 [(33814343680,13)]&&a9 fa 0x20 0x20 12 [(aJ,12)]))&&(a9 dZ 0x820 0x8a2 9 [(bK,7),(749912064,7)]&&a9 bY 0x820820820 0x9e3924862 11 [(d4,9),(dZ,10),(749912064,7),(bK,7),(dF,8),(ew,4)]))&&(a9 cT 0x20 0x1f 12 [(aD,13)]&&a9 bS 0x20 0x1f 12 [(cT,13)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA8:(((((((a9 aW 0x20 0x1f 12 [(bS,13)]&&a9 aW 0x20 0x20 12 [(bY,12)])&&(a9 aA 0x20 0x20 13 [(aW,13)]&&a9 aA 0x20 0x20 13 [(fa,13)]))&&(a9 aE 0x20 0x20 11 [(bA,11)]&&a9 fb 0x20 0x1f 12 [(eK,13)]))&&(a9 bU 0x20 0x1f 12 [(fb,13)]&&a9 aO 0x20 0x1f 12 [(bU,13)]))&&((((a9 aO 0x20 0x20 12 [(aE,12)]&&a9 aE 0x820820820 0x9e79e38a3 11 [(bK,8),(dI,9),(eO,8),(dw,4),(cA,4),(bV,4)])&&(a9 fJ 0 0 7 []&&a9 fp 0x820 0x861 9 [(fJ,8),(fy,8)]))&&(a9 dL dR 0x259e18a3 11 [(dr,8),(cN,9),(fp,10),(bV,4),(715825152,6)]&&a9 db 0x20 0x20 12 [(1040187392,12)]))&&(a9 bZ 0x20 0x1f 12 [(db,13)]&&a9 bU 0x20 0x1f 12 [(bZ,13)])))&&((((a9 aO 0x20 0x20 12 [(dL,12)]&&a9 ed 0 0 7 [])&&(a9 dc dR 0x259618a2 9 [(dg,7),(bK,7),(ed,8),(dD,4),(bV,4)]&&a9 eB 0x20 0x20 7 [(dg,7)]))&&(a9 aU dR 0x25965862 9 [(dg,7),(eB,8),(dS,4),(cA,4),(dw,4)]&&a9 dd 0x820 0x8e1 9 [(fy,8),(ep,6)]))&&(a9 fq 0x20 0x1f 10 [(511180800,11)]&&a9 dP 0x20 0x1f 10 [(fq,11)])))&&((((a9 cJ 0x20 0x1f 10 [(dP,11)]&&a9 cJ 0x20 0x20 10 [(dd,10)])&&(a9 32715571200 0 0 10 []&&a9 fq 0x20 0x1f 10 [(32715571200,11)]))&&(a9 cJ 0x20 0x20 10 [(fp,10)]&&a9 dP 0 0 8 []))&&(a9 dP 0x20 0x20 8 [(ed,8)]&&a9 cQ 0x20 0x24 8 [(dS,4)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA9:(((((((a9 dd 0 0 8 []&&a9 bQ 0 0 5 [])&&(a9 cJ eH 0x249a6861862 10 [(ed,8),(dP,9),(cQ,9),(dd,9),(dD,4),(dS,4),(bQ,6)]&&a9 cK 0x20 0x24 8 [(cZ,4)]))&&(a9 bF 0 0 8 []&&a9 aY dV 0x259a69a69a1861 10 [(cK,9),(bF,9),(dd,9),(cA,4),(dS,4),(dD,4),(bV,4),(cZ,4),(872418560,5)]))&&(a9 cC 0x20 0x24 8 [(cA,4)]&&a9 aO 0x20820820820820820820820 0x28a28a238e38e59618628a2 12 [(dc,10),(bA,10),(aU,10),(cJ,11),(aY,11),(dg,7),(bK,7),(bF,9),(cK,9),(cC,9),(cQ,9),(bV,4),(cA,4),(dD,4),(dw,4)]))&&((((a9 bY eH 0x278e39248a2 11 [(b3,9),(cY,9),(eF,7),(aR,7),(732868608,8),(766955520,8),(b8,4)]&&a9 754977600 0 0 11 [])&&(a9 721423040 0 0 11 []&&a9 251659200 0 0 11 []))&&(a9 cR 0 0 12 []&&a9 cR 0x20 0x20 12 [(251659200,12)]))&&(a9 cR 0x20 0x20 12 [(654313920,12)]&&a9 cR 0x20 0x20 12 [(721423040,12)])))&&((((a9 cR 0x20 0x20 12 [(754977600,12)]&&a9 51254397888 0x20 0x1f 12 [(cR,13)])&&(a9 bO 0x20 0x1f 12 [(51254397888,13)]&&a9 bW 0x20 0x1f 12 [(bO,13)]))&&(a9 bW 0x20 0x20 12 [(bY,12)]&&a9 dW 0x20 0x1f 13 [(4032,14)]))&&(a9 dE 0x20 0x1f 13 [(dW,14)]&&a9 aL 0x20 0x1f 13 [(dE,14)])))&&((((a9 aA 0x20 0x1f 13 [(aL,14)]&&a9 aA 0x20 0x20 13 [(aO,13)])&&(a9 aV eH 0x279e78e48a2 11 [(cY,9),(b3,9),(aR,7),(251720640,8),(eu,4),(b8,4),(bB,4)]&&a9 c8 0x20 0x1f 11 [(3933120,12)]))&&(a9 eN 0x20 0x1f 11 [(c8,12)]&&a9 aV 0x20 0x1f 11 [(eN,12)]))&&(a9 11814089408 0 0 8 []&&a9 184550080 0 0 8 [])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA10:(((((((a9 9814671936 0 0 8 []&&a9 dp 0 0 9 [])&&(a9 dp 0x20 0x20 9 [(3271557312,9)]&&a9 dp 0x20 0x20 9 [(9814671936,9)]))&&(a9 dp 0x20 0x20 9 [(184550080,9)]&&a9 fc 0x20 0x1f 9 [(dp,10)]))&&(a9 ee 0x20 0x1f 9 [(fc,10)]&&a9 ee 0x20 0x20 9 [(11814089408,9)]))&&((((a9 ee 0x20 0x20 9 l_0&&a9 bX cL 0x965961 9 [(cW,8),(dv,4),(cM,4),(aP,4)])&&(a9 eV 0x20 0x24 8 [(cM,4)]&&a9 aV 0x20820820820820820820820 0x269a79e79e78a38e4861862 11 [(b3,9),(ee,10),(dm,10),(bX,10),(aR,7),(fc,8),(cW,8),(eV,9),(eu,4),(b8,4),(bB,4),(cM,4),(dv,4),(1331520,5),(83906880,5)]))&&(a9 cC 0x820 0x8a2 9 [(eo,7),(bD,7)]&&a9 cC 0x20 0x20 9 [(cH,9)]))&&(a9 eR cL 0x8a28a2 9 [(dQ,7),(aX,7),(bD,7),(cB,7)]&&a9 di dV 0x279e49218618a2 11 [(dl,9),(fw,9),(cC,10),(eR,10),(bE,10),(dQ,7),(bD,7),(df,4),(b8,4)])))&&((((a9 aL 0x20 0x1f 12 [(bS,13)]&&a9 aL 0x20 0x20 12 [(di,12)])&&(a9 bO fL 0x9e79e79e49218628a2 11 [(766774080,9),(c8,9),(14180156224,9),(bA,10),(bE,10),(cP,7),(221512512,7),(cM,4),(3146496,4),(cA,4),(dU,4),(ds,4)]&&a9 cU 0x20 0x1f 12 [(aC,13)]))&&(a9 bS 0x20 0x1f 12 [(cU,13)]&&a9 bU 0x20 0x1f 11 [(bZ,12)]))&&(a9 bU 0x20 0x20 11 [(fz,11)]&&a9 cU 0x20 0x1f 12 [(aT,13)])))&&((((a9 aW 0x20 0x20 12 [(bU,12)]&&a9 aU dR 0x259638e1 10 [(fB,9),(ev,7),(dg,7),(26178748416,5),(954204160,5)])&&(a9 db 0x20 0x1f 11 [(66571993088,12)]&&a9 bZ 0x20 0x1f 11 [(db,12)]))&&(a9 aE 0x20 0x1f 11 [(bZ,12)]&&a9 aE 0x20 0x20 11 [(aU,11)]))&&(a9 aE 0x20820820820820820 0x259679e79e38e4921 11 [(aU,10),(de,7),(fs,7),(fB,8),(cH,8),(du,4),(df,4),(dD,4),(aB,4),(477103872,6),(886050048,6)]&&a9 aL 0x20 0x20 12 [(aE,12)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA11:(((((((a9 aY 0x20 0x1f 12 [(eW,13)]&&a9 aO 0x20 0x1f 12 [(aY,13)])&&(a9 ea 0x20 0x1f 12 [(16506880,13)]&&a9 bU 0x20 0x1f 12 [(ea,13)]))&&(a9 dc dR 0x259618a2 9 [(aM,7),(bK,7),(fC,8),(ew,4),(cZ,4)]&&a9 aO ex 0xa28a288e38e59618628a2 12 [(dc,10),(bA,10),(bF,10),(fh,11),(dn,11),(aM,7),(bK,7),(aU,9),(784001920,9),(fz,9),(bV,4),(dw,4),(cA,4),(en,4)]))&&(a9 dd 0x820 0x862 9 [(bP,7),(23991510400,8)]&&a9 67612184448 0x20 0x1f 10 [(ey,11)]))&&((((a9 aY 0x20 0x1f 10 [(67612184448,11)]&&a9 aY 0x20 0x20 10 [(dd,10)])&&(a9 aY 0x20 0x20 10 [(bF,10)]&&a9 aY 0x20 0x1f 10 [(cK,11)]))&&(a9 aM 0 0 5 []&&a9 cK cL 0x8a28a2 8 [(aM,6),(eg,6),(eJ,6),(dt,6)]))&&(a9 bF cG 0x228a2 8 [(eE,6),(aM,6),(es,6)]&&a9 fd 0x20 0x20 6 [(dt,6)])))&&((((a9 aY dV 0x23924924921861 10 [(cK,9),(bF,9),(dd,9),(eE,6),(ep,6),(eG,6),(eJ,6),(et,6),(fd,7)]&&a9 bC 0x20 0x20 10 [(dc,10)])&&(a9 dc 0x20 0x20 9 [(fC,9)]&&a9 cF 0x820 0x861 7 [(dg,6),(bD,6)]))&&(a9 fK 0 0 5 []&&a9 bC eH 0x249249218a2 10 [(cF,8),(cN,8),(cK,9),(715825152,6),(eJ,6),(fK,6),(dt,6)]))&&(a9 dB cL 0x9658a2 9 [(dg,7),(bK,7),(bV,4),(dS,4)]&&a9 aE 0x20 0x20 10 [(dB,10)])))&&((((a9 aE 0x20 0x20 10 [(cQ,10)]&&a9 aU cG 0x24965 9 [(dw,4),(3146496,4),(7341824,5)])&&(a9 bZ 0x20 0x20 9 [(cF,9)]&&a9 aE 0x20 0x20 10 [(bZ,10)]))&&(a9 aE 0x20 0x20 10 [(aU,10)]&&a9 aU 0x20 0x20 9 [(fr,9)]))&&(a9 15204352 0 0 8 []&&a9 62292230144 0x20 0x1f 8 [(15204352,9)])))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA12:(((((((a9 cF 0x20 0x1f 8 [(62292230144,9)]&&a9 cF 0x20 0x20 8 [(bD,8)])&&(a9 bZ 0x20 0x1f 9 [(db,10)]&&a9 cQ 0x20 0x20 8 [(dN,8)]))&&a9 aE fL 0x9249249249218618a2 10 [(dN,8),(cF,8),(cQ,9),(dB,9),(aU,9),(eo,6),(fe,6),(de,6),(ev,6),(eG,6),(dg,6),(bD,6)])&&a9 bG 0x20 0x1f 10 [(eY,11)])&&((((a9 aJ 0x20 0x1f 10 l_1&&a9 aJ 0x20 0x20 10 [(bX,10)])&&(a9 aJ 0x20 0x20 10 [(da,10)]&&a9 bG 0x20 0x20 9 [(c8,9)]))&&a9 aJ 0x20 0x1f 10 l_2)&&a9 aJ 0x20 0x20 10 [(bG,10)]))&&((((a9 bG 0x20 0x20 9 [(dl,9)]&&a9 33294123008 0x20 0x1f 10 [(33285996544,11)])&&a9 dM 0x20 0x1f 10 [(33294123008,11)])&&a9 dM 0x20 0x20 10 [(eb,10)])&&a9 aJ 0x20 0x1f 10 [(dM,11)]))&&((((a9 eZ cL 0x8a28a2 8 [(dz,6),(de,6),(eg,6),(aS,6)]&&a9 aJ eH 0x249248628a2 10 [(dN,8),(cW,8),(15036113792,8),(eZ,9),(dq,6),(bQ,6),(er,6)])&&a9 bN 0x20 0x1f 14 [(aA,15)])&&a9 bN 0x20 0x20 14 [(aA,14)])&&a9 bN 0x20 0x20 14 [(1073741823,14)]))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV0:(((((((V (Z 0x6476886c970a74b2c820a8e0822) db ey (B 4047) (B 4061)&&V (Z 0x612653716) dQ aX (B 3999) (B 3999))&&(V (Z 0x2476d985f) eC aX (B 3999) (B 3999)&&V (Z 0x2476126936d451385f) dC bT (B 3999) (B 3999)))&&(V (Z 0x612653694) eD bT (B 3999) (B 3999)&&V (Z 0x6d985f) b8 bB (B 3999) (B 3999)))&&(V (Z 0x6126d385f) aP bB (B 3999) (B 3999)&&V (Z 0x44e5d48e0) bM dF (B 3935) (B 3935)))&&((((V (Z 0x38c81e) ef bI (B 3935) (B 3935)&&V (Z 0x44e5d48e0) dq cV (B 3935) (B 3935))&&(V (Z 0x6527534d28de) bV aP (B 3935) (B 3935)&&V (Z 0x44c7588de) cY dG (B 3935) (B 3935)))&&(V (Z 0x612653) b8 aP (B 3935) (B 3935)&&V (Z 0x2462c74884c65076886c67471881c885e8df7a07e0) el bT (B 3807) (B 3999)))&&(V (Z 0x2c64c74885066486877461c81888de7a0) dr bT (B 3807) (B 3999)&&V (Z 0x6086c981e) ds bB (B 3807) (B 3999))))&&((((V (Z 0x5062474884c76086876c618781e85f) dC bT (B 3807) (B 3999)&&V (Z 0x1c62067c664924a29289471549851819e81e621) cP aX (B 3807) (B 3999))&&(V (Z 0x5064c748860864768681e) eD bT (B 3807) (B 3999)&&V (Z 0x6866c76081c92122531944d481e85f) bT dC (B 3807) (B 3999)))&&(V (Z 0x6126536946d57167575525d4512496) aC aD (B 2815) (B 1983)&&V (Z 0x74e64f6113923d34576976d381e85f8de) eE cB (B 3551) (B 3935)))&&(V (Z 0x60c74e64f3123933d76974db81f8df7e1) em cB (B 3551) (B 3935)&&V (Z 0x5525d38526d34987597936198df7d9) eF aR (B 3551) (B 3935))))&&((((V (Z 0x54d4cf4913517586d98de85f) aM aR (B 3551) (B 3935)&&V (Z 0x48d4cf55144d7586d98de85f) aR aM (B 3551) (B 3935))&&(V (Z 0x44d8cf74d3d38556d74d95575cd35f) cV aM (B 3551) (B 3935)&&V (Z 0x48c78f61154c3138536d73d14594d98df7d9) 44034330624 aR (B 3551) (B 3935)))&&(V (Z 0x44d74e8cf38d3d36d48554d954d35f660) dq aM (B 3551) (B 3935)&&V (Z 0x4cf4913d185e8df7de) en aP (B 3551) (B 3935)))&&(V (Z 0x6126d385f) bB aP (B 3551) (B 3935)&&V (Z 0x6d27534d285e8df7de) cZ aP (B 3551) (B 3935))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV1:(((((((V (Z 0x6476c960a1d249624a29689e) de aR (B 3039) (B 3999)&&V (Z 0x5875c86491d37147557d34c88548a08d4) bD dH (B 3039) (B 3807))&&(V (Z 0x2882c97c84c96497147558548a08d4) dt dH (B 3039) (B 3807)&&V (Z 0x2475482878476536947081d34d47c85208a0) eG dH (B 3039) (B 3807)))&&(V (Z 0x2475482878471d34d45887c85208a0) eo dH (B 3039) (B 3807)&&V (Z 0x6d36164d67de85e89e) df bB (B 3039) (B 3999)))&&(V (Z 0x6477486c970a20b5d42da8e0) cQ dB (B 3039) (B 3039)&&V (Z 0x7486c970a20b5d42da8e0) 30541874944 dI (B 3039) (B 3039)))&&((((V (Z 0x2476d985f) fr cH (B 3039) (B 3039)&&V (Z 0x6c960a24a89e) du bB (B 3039) (B 3999))&&(V (Z 0x59271889e) fs aR (B 3039) (B 3999)&&V (Z 0x2462c71c66926d375451285e8df7de) el bT (B 2015) (B 3999)))&&(V (Z 0x2462c71c66d875965885e8df7de) fe aX (B 2015) (B 3999)&&V (Z 0x7588de) cZ bB (B 2015) (B 3999)))&&(V (Z 0x2c66526937544d25128de) dr bT (B 2015) (B 3999)&&V (Z 0x4c65875ca1c62867588de) bD aX (B 2015) (B 3999))))&&((((V (Z 0x2c67588de) dt aX (B 2015) (B 3999)&&V (Z 0x5c76486c97545071c88e0) bK dH (B 2015) (B 3807))&&(V (Z 0x24748c54d4cf59034f6d985f) cD fE (B 3999) (B 3999)&&V (Z 0x5c64c748a18a75861c8de7a2) aX cB (B 3935) (B 3935)))&&(V (Z 0x6866476c974a38c18c4501d025028c31081e8e2) 28991141568 dG (B 3935) (B 3935)&&V (Z 0x44c7588de) ft aM (B 3935) (B 3935)))&&(V (Z 0x68650780938a60c48d18a78f3101d124d2913554177575d96518db45c6cf55f3e2) cD eA (B 3551) (B 3551)&&V (Z 0x6c764960a54d4cf4901d024f28d89e85f) eg aR (B 3039) (B 3999))))&&((((V (Z 0x54d4cf4903507186d989e85f) bP aR (B 3039) (B 3999)&&V (Z 0x4c61882897c960865471554825484851e21e7a08a0) aX dH (B 3039) (B 3807))&&(V (Z 0x40c71889e) ft bP (B 4063) (B 4063)&&V (Z 0x60c6cf710) eC aS (B 4063) (B 4063)))&&(V (Z 0x24760c64f71085f) aX aS (B 4063) (B 4063)&&V (Z 0x6476c970a) eg bP (B 4063) (B 4063)))&&(V (Z 0x6c770a85f) dS aB (B 4063) (B 4063)&&V (Z 0x64770a) dD aB (B 4063) (B 4063))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV2:(((((((V (Z 0x6076ca28789e79f7e1) bB aB (B 4063) (B 4063)&&V (Z fM) cK cD (B 4063) (B 4063))&&(V (Z 0x2c61871c975861965b8de79f7e1) cX cH (B 3039) (B 3039)&&V (Z 0x3893ca40b7496ca70b5d42da24a29a8e0) 30541987840 dI (B 3039) (B 3039)))&&(V (Z 0x6cf6103d089e) fu bB (B 3039) (B 3999)&&V (Z 0x30938a3cb70974a6cb5925d42982da25a61a89e8e0) 14180208640 dI (B 3999) (B 3039)))&&(V (Z 0x3863c740a60664770a6866c781e85f) fv aX (B 3807) (B 3999)&&V (Z 0x60e6cf81e) dT bB (B 3807) (B 3999)))&&((((V (Z 0x2063063c940a6866c970a81e) ep aS (B 4063) (B 4063)&&V (Z 0x24785f) du aB (B 4063) (B 4063))&&(V (Z 0x38660968a40c3066c628918989e7a0) em aS (B 4063) (B 4063)&&V (Z 0x28840e8a0) er aS (B 4063) (B 4063)))&&(V (Z 0x3873ca28781f89f7e1) dT aB (B 4063) (B 4063)&&V (Z 0x3866896ca70c30618924a81e) fv aS (B 4063) (B 4063)))&&(V (Z 0x3073ca28789e79f7e1) dv aB (B 4063) (B 4063)&&V (Z 0x2476126d36947164d485f) dl cX (B 4063) (B 4063))))&&((((V (Z 0x2476d985f) fw cX (B 4063) (B 4063)&&V (Z 0x1c62462c66586d87587de85e8de) cH cX (B 4063) (B 4063))&&(V (Z 0x4c65895ca64c70f7502462863cc40c7de85e8de) bD aS (B 4063) (B 4063)&&V (Z 0x4864c95ca60c64f75028640c89e85f8de) cB aS (B 4063) (B 4063)))&&(V (Z 0x24748c4cf59085f) dQ aS (B 4063) (B 4063)&&V (Z 0x4874ca28789e) aP aB (B 4063) (B 4063)))&&(V (Z 0x64774a8e2) bV aB (B 4063) (B 4063)&&V (Z 0x2888a0) dU aB (B 4063) (B 4063))))&&((((V (Z 0x60764a28789e) b8 aB (B 4063) (B 4063)&&V (Z fM) 47983020800 cO (B 4063) (B 4063))&&(V (Z 0x48d4cf55040d7186d989e85f) aR bP (B 4063) (B 4063)&&V (Z 0x48750960a64b5875c96876c91cb89e8e0) eU eP (B 3807) (B 2015)))&&(V (Z 0x54d4cf4913517586d98de85f) aM aR (B 2015) (B 3999)&&V (Z 0x6477486c968b44e20b8e0) 49392315264 dG (B 3935) (B 3935)))&&(V (Z 0x6477086c940e1ce20e8a0) es bP (B 4063) (B 4063)&&V (Z 0x2062472862c670e64f61139181e85f89e8de) et aX (B 2015) (B 3999))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV3:(((((((V (Z 0x45075c8e2) aM bP (B 4063) (B 4063)&&V (Z 0x6476c960a1cc31025249689e) fx b3 (B 4063) (B 4063))&&(V (Z 0x40c59271889e) ed b3 (B 4063) (B 4063)&&V (Z 0x2c644c8de) eJ aS (B 4063) (B 4063)))&&(V (Z 0x2062862c638c40c44c81e89e8de) et aS (B 4063) (B 4063)&&V (Z 0x2072871c981f89f7e1) ds aB (B 4063) (B 4063)))&&(V (Z 0x3c744a85f8e2) en aB (B 4063) (B 4063)&&V (Z 0x3c740a85f) fu aB (B 4063) (B 4063)))&&((((V (Z 0x2c67877c88066526937541921d32148d34944d4) dr bT (B 3965) (B 3999)&&V (Z 0x8067877c86126536942121931d4) eD bT (B 3965) (B 3999))&&(V (Z 0x8067878481c92121932544984da51b69b61f) bT dC (B 3965) (B 3999)&&V (Z 0x5925d34d4495) 12320768 dK (B 3455) (B 1983)))&&(V (Z fU) bA bE (B 2045) (B 3807)&&V (Z 0x595) 12320768 dK (B 1983) (B 1983)))&&(V (Z 0x8868488092ca78a2922542151977186da49861d51d55d5dd) 766774080 cX (B 4093) (B 4063)&&V (Z 0x8067878488891ca2121932542954984da51b55c69c61f6dc71f) c8 cX (B 4093) (B 4063))))&&((((V (Z 0x8868482092ca78a48c50f5d028c24f1904183da31d61d) 630458688 aS (B 4093) (B 4063)&&V (Z 0x8861877c820a2921d4) cM aB (B 4093) (B 4063))&&(V (Z 0x2077c72ca88a1da29d) cA aB (B 4093) (B 4063)&&V (Z 0x8877c820a1e0) dU aB (B 4093) (B 4063)))&&(V (Z fU) bA bE (B 4093) (B 4063)&&V (Z 0x88684878920a48c50f55040c29825a19b61a) 221512512 aS (B 4093) (B 4063)))&&(V (Z 0x78684888920a48c50f550260) cP aS (B 4093) (B 4063)&&V (Z 0x8861877c820a2981da) eu aB (B 4093) (B 4063))))&&((((V (Z 0x2077c788924a8072a1) ds aB (B 4093) (B 4063)&&V (Z 0x2077c788924a1d4295) 3146496 aB (B 4093) (B 4063))&&(V (Z 0x8068488c97ca18d20e24f2913923d445535649951a55b59d69e79b6dd759662) 31146116928 dG (B 3069) (B 3935)&&V (Z fV) ev aM (B 3069) (B 3935)))&&(V (Z 0x6474c97ca1d26c985625829259889e612) de aR (B 3069) (B 3935)&&V (Z 0x7877ca1d2293892493) aB aP (B 3069) (B 3935)))&&(V (Z 0x7897ca252293852893) du aP (B 3069) (B 3935)&&V (Z 0x6126536d4755716697517557) aD aC (B 1023) (B 2815))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV4:(((((((V (Z 0x7868077c88c984a88b1921d32142552962d74985194da5db55c59d6dd71d) 1056968640 cT (B 3053) (B 4055)&&V (Z 0x7cd78f352495) 2662400 aP (B 3963) (B 3935))&&(V (Z 0x38c7cd84c78f80f) ef bI (B 3963) (B 3935)&&V (Z 0x84c7ce78f5523134d43983d951b6d9818658) ff aR (B 3835) (B 3935)))&&(V (Z 0x3c68486c934c18c7ce64c2114528d475524c395495515) 3461952 aM (B 3835) (B 3935)&&V (Z 0x3c78486c97ce6471d121139d45d8e0) es aM (B 3835) (B 3935)))&&(V (Z 0x6066476886c938c30d206187) eT 62400 (B 3819) (B 3961)&&V (Z 0x34c7cc60e4cf31278f65449581451b855) b3 bM (B 4027) (B 3963)))&&((((V (Z 0x6866476086c938c18881e) fm cY (B 4025) (B 3819)&&V (Z 0x7cc30d84e88f3903523d441549951b55c65e6e0) ff bP (B 4091) (B 4063))&&(V (Z 0x7cd84e88f3906536d47153e0) dq bP (B 4091) (B 4063)&&V (Z 0x3473ca7c788a1d3295) 2662400 aB (B 4091) (B 4063)))&&(V (Z 0x3873ca7c788a8072a1) dT aB (B 4091) (B 4063)&&V (Z 0x3073ca7c788a1de2a1) dv aB (B 4091) (B 4063)))&&(V (Z 0x84c7cd30e80f3de) bI ef (B 3963) (B 3935)&&V (Z 0x38c81e) ef bI (B 4091) (B 4091))))&&((((V (Z 0x612653694) ek fo (B 4091) (B 4091)&&V (Z 0x3873ca7c788a1d4295) 3194880 aB (B 4091) (B 4063))&&(V (Z 0x34c7d2793855493) 2928640 bI (B 4091) (B 4091)&&V (Z 0x2c64c748850644c30e6486877461c81888de7a0) 41439881600 ek (B 2043) (B 3835)))&&(V (Z 0x54d6cf8513523d34527584d97d88de498) aM aR (B 2043) (B 3551)&&V (Z 0x84d78f7d13526d36156573d54575d38d5553) cV aR (B 2043) (B 3935)))&&(V (Z 0x2462c748878638a18758a88f2913c84534d47d55541d751a81b21d) 749914880 dl (B 2043) (B 3069)&&V (Z 0x78f7d13d24534954d7) ew aP (B 2043) (B 3935))))&&((((V (Z 0x7927d38148568d74d2) 50465865728 dK (B 1823) (B 1983)&&V (Z 0x59289e) cE ez (B 1815) (B 4055))&&(V (Z 0x40c30d5927938148557d2893) eb bM (B 3067) (B 3963)&&V (Z 0x59289e) ez cE (B 1023) (B 1983)))&&(V (Z 0x8867878488097ca8cb1871ca209) 4032 aT (B 3007) (B 2911)&&V (Z fP) eK 257920 (B 3051) (B 4089)))&&(V (Z 0x34c44e7d27938d48555175e0) bM dF (B 4023) (B 3935)&&V (Z 0x5c64c758850948a18a209) 1984 dK (B 3007) (B 1983))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV5:(((((((V (Z fW) bG dJ (B 3831) (B 3999)&&V (Z 0x50780938a1cc48d24a78f31028d7d535658f88f) fx bM (B 3063) (B 3963))&&(V (Z fX) bG dJ (B 3959) (B 3999)&&V (Z 0x6467086c934c18c40e20e7d289485524c515) 3461952 bP (B 4087) (B 4063)))&&(V (Z 0x1c62887d2894) cM aB (B 4087) (B 4063)&&V (Z 0x2072871c98947d5515) 3146496 aB (B 4087) (B 4063)))&&(V (Z 0x3873ca2878947d5515) 3194880 aB (B 4087) (B 4063)&&V (Z 0x7868487ca18c20d28f3123d4356) 5506368 bI (B 4087) (B 4091)))&&((((V (Z 0x8487897ca20c24d28f3d4315356516556) 7341824 bI (B 4087) (B 4091)&&V (Z 0x7cc38d84d78f3523d4315494515) 3461120 bI (B 4087) (B 4091))&&(V (Z 0x4874ca7c788a1de29e) aP aB (B 4087) (B 4063)&&V (Z 0x4c758a8877ca) df aB (B 4087) (B 4063)))&&(V (Z 0x3473ca2878937d54d5) 2662400 aB (B 4087) (B 4063)&&V (Z 0x7cc84d78f3523d33154934d5) 2928640 bI (B 4087) (B 4091)))&&(V (Z 0x1c628834c40e793894855515) bQ aS (B 4087) (B 4063)&&V (Z 0x1c630878948a28d40e88f58e2533d485554e393) 7989120 ec (B 3063) (B 4087))))&&((((V (Z 0x4cc54d58f3cc89e85f) 27924103168 bI (B 4087) (B 4091)&&V (Z 0x513699) 460062720 494141440 (B 3879) (B 4007))&&(V (Z 0x5525135d38588198da79b61b69b) 255590400 fI (B 3111) (B 1951)&&V (Z 0x4c65c860964c6ce74f7d43157885493ce84e5088e0) d4 cW (B 2039) (B 3999)))&&(V (Z 0x4c65475ca60778a6c71d975c7dc84a29c8e2) bK aX (B 2039) (B 3999)&&V (Z 0x3873c84495472488485d32078134da1db7dd69d6dd) 749912064 dH (B 2039) (B 3807)))&&(V (Z 0x6cf6118557973d1557) ew bB (B 2039) (B 3999)&&V (Z 0x6126536d4755716697517557) aD aC (B 1015) (B 2815))))&&((((V (Z fY) bA bE (B 3823) (B 3807)&&V (Z fQ) aE dL (B 2799) (B 2043))&&(V (Z fP) eK 257920 (B 3819) (B 4089)&&V (Z 0x5525d36d88d97987dd858) bK cB (B 2031) (B 3935)))&&(V (Z 0x2c65c778948a6ca71385555624788a59329d7478df7d34c7) dI fl (B 2031) (B 3069)&&V (Z 0x5525d379b7dd) dw aP (B 2031) (B 3935)))&&(V (Z 0x4884cb79a7dd) cA aP (B 2031) (B 3935)&&V (Z 0x6527537927d38d2493) bV aP (B 2031) (B 3935))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV6:(((((((V (Z fP) eK 257920 (B 2027) (B 4089)&&V (Z 0x2c61876526937547928137d48d2494513) dr bT (B 3951) (B 3999))&&(V (Z 0x3464484c95cc48664e50f5486c618974f24c78e80c84f7ce30e8ce38f) cN cW (B 3951) (B 3999)&&V (Z 0x4c75485097cd84e80f2096da) fy fJ (B 3951) (B 3951)))&&(V (Z 0x65879875b85b7d88db) bV bB (B 3951) (B 3999)&&V (Z 0x3463c84494865085494c65c820979981b85d) 715825152 cP (B 3951) (B 4063)))&&(V (Z 0x6526936d47167575d2496) 1040187392 dK (B 2927) (B 1983)&&V (Z fQ) aE dL (B 3055) (B 2043)))&&((((V (Z 0x54d58f5d040d34f75989b7dc8598dc71965b) dg bP (B 4079) (B 4063)&&V (Z 0x4c65495ca64c6cf75028978c88f8507cc8cf) bK aS (B 4079) (B 4063))&&(V (Z 0x64770a8877ca) dD aB (B 4079) (B 4063)&&V (Z 0x64774a8877ca8c7) bV aB (B 4079) (B 4063)))&&(V (Z fY) bA bE (B 4079) (B 4063)&&V (Z 0x5076896ca70b7535c75954c78c988a84b7c78072c7287247) eB eP (B 3823) (B 2015)))&&(V (Z 0x6c770a8877ca84a) dS aB (B 4079) (B 4063)&&V (Z 0x2072872c789a7dd69d) cA aB (B 4079) (B 4063))))&&((((V (Z 0x5475ca28789b7dd6dd) dw aB (B 4079) (B 4063)&&V (Z 0x4c77c81c920a34b54b84e24f38f3cb6566975d68d62db58a8a029b6e0) fy eP (B 3823) (B 2015))&&(V (Z 0x2864885095466886c9706788809846888189209) ep cP (B 3823) (B 4063)&&V (Z 0x6c774a8877ca84a8c7) cZ aB (B 4079) (B 4063)))&&(V (Z 0x8487ca78b20c28d2cf3da35c31d) 872418560 bI (B 4079) (B 4091)&&V (Z fR) b3 bM (B 4015) (B 3835)))&&(V (Z 0x3063473893ca5865474894ca60964a6876c628918789e85f7a0) cY fl (B 4015) (B 3069)&&V (Z 0x48d54f5d144f7d86198db85d65e) eF aM (B 4015) (B 3935))))&&((((V (Z 0x5525d38588d979b65d75f) aR eF (B 4015) (B 3551)&&V (Z 0x3464494ca58c28688f5d040955224685260c3c648c19979b31d65b6dd) 732868608 ec (B 4015) (B 4087))&&(V (Z 0x38644950a58c28688f5d040955224685260c3c648c19a79b31d69b6dd) 766955520 ec (B 4015) (B 4087)&&V (Z 0x6126537d2793) b8 aP (B 4015) (B 3935)))&&(V (Z 0x2476d9) 654313920 754977600 (B 3629) (B 4013)&&V (Z 0x68650780918a1cb70c58d28e88f24b30d3577585d92ce8db3993d8619) 251720640 eO (B 4015) (B 2031)))&&(V (Z 0x4c64881887d879a61a) eu aP (B 4015) (B 3935)&&V (Z 0x6126d37d2793852) bB aP (B 4015) (B 3935))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV7:(((((((V (Z fR) b3 bM (B 4023) (B 3963)&&V (Z 0x2472c76126d36947554d4) 3933120 754977600 (B 4021) (B 4013))&&(V (Z fR) b3 bM (B 4031) (B 4091)&&V (Z 0x5c68c71921d36127994d9) 3271557312 fH (B 3853) (B 1815)))&&(V (Z 0x68650780918a1cb70c58d28e88f30b3553953d77585d92d58db6156556de55f79f) dm aU (B 4031) (B 4079)&&V (Z 0x4c61877c81c930a54a84e24f59238f8943d251e488) cW dN (B 4031) (B 4087)))&&(V (Z 0x3073ca7c71ca89e78a2a1) dv aB (B 4031) (B 4063)&&V (Z 0x8861872887d21d4) cM aB (B 4031) (B 4063)))&&((((V (Z 0x4874ca7c71ca89e) aP aB (B 4031) (B 4063)&&V (Z 0x48d4cf5507cd64f3508586cf61c89e710) aR bP (B 4031) (B 4063))&&(V (Z 0x6868075097128931895951d52577588d94975db4db6de85f65555f) fc eB (B 4031) (B 4079)&&V (Z 0x8861872887d81da) eu aB (B 4031) (B 4063)))&&(V (Z 0x60764a7c71ca89e) b8 aB (B 4031) (B 4063)&&V (Z 0x6076ca7c71ca89e78a2a1) bB aB (B 4031) (B 4063)))&&(V (Z 0x3c684834c18c7ce20c312794394494) 1331520 bI (B 4031) (B 4091)&&V (Z 0x3c684834c18c7ce20c31879a39a61a) 83906880 bI (B 4031) (B 4091))))&&((((V (Z 0x7876081c930a48e4cf20e80f6943965167db85b6cf88f) dl cO (B 3967) (B 4063)&&V (Z 0x7876081c930a64e70f80e7db38f85b6cf88f) fw cO (B 3967) (B 4063))&&(V (Z fZ) cH cO (B 3967) (B 4063)&&V (Z 0x2068872867067931946164d65195998191d9) eo aX (B 3959) (B 3999)))&&(V (Z 0x4c65875ca78660718a7478992878c7) bD aX (B 3959) (B 3999)&&V (Z 0x7871c930a48a4cf59088f85f) dQ aS (B 3967) (B 4063)))&&(V (Z 0x7871c930a60a64f71088f85f) aX aS (B 3967) (B 4063)&&V (Z 0x4c65895ca64c70f75078630918a88940f28f7cf84f8cf3c9) bD aS (B 3967) (B 4063))))&&((((V (Z 0x4864c95ca60c64f75030678918a40a88f3c985f8c9) cB aS (B 3967) (B 4063)&&V (Z 0x8c62c77481895c77d21d36544958582546da61a54881e69e) bE bA (B 3967) (B 4093))&&(V (Z 0x4c758a887) df aB (B 3967) (B 4063)&&V (Z 0x60764a2878871de) b8 aB (B 3967) (B 4063)))&&(V (Z 0x6126936547157566d74d4557597) aD aC (B 3455) (B 2815)&&V (Z 0x3c68486c924b2cc48e50630e78661519739581a69521d557) 766774080 cO (B 3839) (B 4063)))&&(V (Z 0x6c62478483c71cc48e4cc60e18c79431550e55a7da68e20e) c8 cO (B 3839) (B 4063)&&V (Z 0x6c684848a70a89429579a515) 14180156224 cX (B 3839) (B 4063))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV8:(((((((V (Z 0x2464c77c86461cb5525cb8d47526d850681a69821285e798) bA bE (B 3839) (B 4063)&&V (Z 0x80668718950b7d26531cb4954d78586d724b61755d8de797) bE bA (B 3839) (B 4093))&&(V (Z 0x2468483c620a48c50655028c88619e7a0) cP aS (B 3839) (B 4063)&&V (Z 0x3c684820a48c50655040c88628c31879a19b61a) 221512512 aS (B 3839) (B 4063)))&&(V (Z 0x1c67c820a292894) cM aB (B 3839) (B 4063)&&V (Z 0x2077c71c924a894295515) 3146496 aB (B 3839) (B 4063)))&&(V (Z 0x2077c72ca1ca89a29d69d) cA aB (B 3839) (B 4063)&&V (Z 0x7c820a8a0) dU aB (B 3839) (B 4063)))&&((((V (Z 0x2077c71c924a80a88a2a1) ds aB (B 3839) (B 4063)&&V (Z 0x38644750954a58c5cd28688f7071c97c634c64c69874c19879b30960981b8c925b) fz cD (B 3583) (B 4063))&&(V (Z 0x59271889e) bZ ej (B 3455) (B 3455)&&V (Z 0x7867c780884988a8cb207289) aT 4032 (B 3519) (B 3007)))&&(V (Z 0x24628748830778b2c754d58e5c869320d80d1db35c7dd71d) fB ek (B 3063) (B 3835)&&V (Z 0x4483c934a20a5138d38557d65978174e2) ev cV (B 3063) (B 3935)))&&(V (Z 0x58d6cf7117538557cd8d7351453893) dg cV (B 3063) (B 3935)&&V (Z 0x54c58d6cf34c7cc85c71e88c31e) 26178748416 bI (B 3063) (B 3935))))&&((((V (Z 0x54c58d5cf84c7cd78f3db35c31d) 954204160 bI (B 3063) (B 3935)&&V (Z 0x7d28138548968d75945d4) 66571993088 dK (B 2943) (B 1983))&&(V (Z 0x5c77488c944a28d58e70f88d6547d534e81b38f) aE dL (B 3069) (B 2043)&&V (Z 0x2862c760878930618750754d58e5cf6477cd34e1cf70874f81b38820f8898cf3c9) aU dm (B 3071) (B 4091)))&&(V (Z 0x6c73c984a1cd2906533557d659c) de bP (B 3071) (B 4063)&&V (Z 0x4cd54f59064d34f7d06cf85c710) fs bP (B 3071) (B 4063)))&&(V (Z 0x24628760878630718b2c750d54e64d7ce3561d75885c881b39c21d6dd) fB fo (B 3071) (B 4091)&&V (Z fZ) cH cO (B 3071) (B 4091))))&&((((V (Z 0x2477ca84a) du aB (B 3071) (B 4063)&&V (Z 0x4c758a7ca) df aB (B 3071) (B 4063))&&(V (Z 0x64770a7ca) dD aB (B 3071) (B 4063)&&V (Z 0x6c784a29c71f) aB dS (B 3071) (B 4063)))&&(V (Z 0x24628760830750754d58e68720d6cd7196471cd) 477103872 117469632 (B 3071) (B 4091)&&V (Z 0x2862c760830618750758d5ce6471ce70874e388) 886050048 117469632 (B 3071) (B 4091)))&&(V (Z 0x6477086c974a68b40e44e20b28b8a08e0) eW fb (B 2041) (B 3819)&&V (Z fQ) aE dL (B 2039) (B 3951))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV9:(((((((V (Z 0x38d40d8138948557d68d74d6516) 16506880 fD (B 2035) (B 4059)&&V (Z 0x40c59271889e) bU bY (B 1019) (B 1979))&&(V (Z 0x64f4507d075c85c8e2) aM bP (B 2047) (B 4063)&&V (Z 0x4c65495ca64c6cf75030978a8507ca8e2) bK aS (B 2047) (B 4063)))&&(V (Z 0x58d88f7117d56574575db8db) fC ed (B 2047) (B 4079)&&V (Z 0x3c744a7ca295897) ew aB (B 2047) (B 4063)))&&(V (Z 0x6c774a7ca84a8e2) cZ aB (B 2047) (B 4063)&&V (Z 0x24650768680b5525d32c77528d36d84d91c66587d285e61e) bA bE (B 2047) (B 4063)))&&((((V (Z 0x5078091ca68b58d28e88f71134e3953d54575d98db55f) bF aU (B 2047) (B 4079)&&V (Z f7) fh aY (B 2047) (B 4079))&&(V (Z 0x50780938a68b58d88f7117d56572d74575db8db) dn cJ (B 2047) (B 4079)&&V (Z f8) aU bF (B 2047) (B 4079)))&&(V (Z 0x50780924a68b58d28e88f7117d56578db3913d5) 784001920 cC (B 2047) (B 4079)&&V (Z 0x38750954a58b5cd28788f7111c97c934b64b68b8db809) fz cK (B 2047) (B 4079)))&&(V (Z 0x64774a7ca8e2) bV aB (B 2047) (B 4063)&&V (Z 0x5475ca2878871db7dd6dd) dw aB (B 2047) (B 4063))))&&((((V (Z 0x2072872c78871da7dd69d) cA aB (B 2047) (B 4063)&&V (Z 0x3c744a7ca84a8e2) en aB (B 2047) (B 4063))&&(V (Z 0x5c77488c944a58d70e88f1d43556557d451581b) aY fh (B 4093) (B 2047)&&V (Z fM) bF dm (B 4091) (B 4091)))&&(V (Z 0x64f7d041185c71d8e2) bP aM (B 3067) (B 3935)&&V (Z 0x1c63c630820940a34954948e38658a64668970a2467de85e7a0) 23991510400 ec (B 3067) (B 4087)))&&(V (Z 0x2c68de) ey eY (B 1023) (B 3007)&&V (Z 0x6476c974a4501d02502908e2) eg aM (B 4095) (B 4095))))&&((((V (Z 0x2872c820740d44e38d8538948d5553) eJ bQ (B 4095) (B 4095)&&V (Z 0x2472882c764d70e74f7d38948d53cd553) dt bQ (B 4095) (B 4095))&&(V (Z 0x4476886c974d34e3878138548d51c8554) eE bQ (B 4095) (B 4095)&&V (Z 0x6477486c944e1ce20e8e0) es aM (B 4095) (B 4095)))&&(V (Z 0x6477486c970a20b44e2da8e0) dd cK (B 4095) (B 4095)&&V (Z 0x2873483c93876886c77098138548951c8248554) ep bQ (B 4095) (B 4095)))&&(V (Z 0x3c73482893896486897077d38148952481c85534d4) eG bQ (B 4095) (B 4095)&&V (Z 0x2c744d8138548d5513553) et bQ (B 4095) (B 4095))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV10:(((((((V (Z 0x1c62462c634c54c44f59048f64f70c75040c7de85e8de) fd ec (B 4091) (B 4087)&&V (Z f7) fh aY (B 4095) (B 4095))&&(V (Z 0x6472c86c970a68844e5d47488e0) bC cJ (B 4093) (B 4079)&&V (Z 0x4475c86496ca70e3877545081c924a8e0) dc da (B 4087) (B 4087)))&&(V (Z 0x40c44e5925d489e8e0) fC bM (B 4091) (B 4091)&&V (Z 0x50780938a68b58d1ca88f71124a7d565728b8db) bC bU (B 4063) (B 3583)))&&(V (Z 0x54d58f5d144d34f7198db7d985d899) dg aM (B 4095) (B 4095)&&V (Z 0x5875c864970d74e7cf2538948d52073d338d553) bD bQ (B 4095) (B 4095)))&&((((V (Z 0x54d6cf8515d374d3568d34d964f3dc7d6711462) cN cF (B 4095) (B 4095)&&V (Z 0x4475c86496ce3877545081c9) 715825152 bQ (B 4095) (B 4095))&&(V (Z fM) 33806219200 aY (B 4095) (B 4095)&&V (Z 0x6477486c970a20b5d42da8e0) cQ dB (B 4093) (B 4079)))&&(V (Z 0x5475ca7c788a1db29d) dw aB (B 4087) (B 4063)&&V (Z 0x4c65885c964c6ce70f7527867d449530818980850e38f21588984f8d554f3c9) cF cW (B 3959) (B 3999)))&&(V (Z 0x5875c870974d88e8cf6547d53471c881b3893c9) bZ fp (B 3703) (B 3951)&&V (Z 0x2c67588de) fr cX (B 4063) (B 4063))))&&((((V (Z 0x59271889e) bD cB (B 3935) (B 3935)&&V (Z 0x6466876c870974a8867878087c984a8c72891882091c9) db eY (B 3679) (B 3007))&&(V (Z 0x6477486c970a5d41d42148e0) dN cF (B 4095) (B 4095)&&V (Z 0x6472c86c970a6885d47488e0) dB cQ (B 4095) (B 4095)))&&(V (Z f8) aU bF (B 4095) (B 4095)&&V (Z 0x3c73482893895887c98072531d48955534d4) eo bQ (B 4095) (B 4095)))&&(V (Z 0x2872c82076cd70e74f8538948d53cd553) fe bQ (B 4095) (B 4095)&&V (Z 0x6c764974a1cd24f2913d335545685f8e2) de aM (B 4095) (B 4095))))&&((((V (Z fV) ev aM (B 4095) (B 4095)&&V (Z 0x5c77488c944a58d70e88f6547d521439b51b81b) dn bC (B 4095) (B 4095))&&(V (Z 0x30738948a50b40758d28988f6077113491cb7d568965744b2c98db7893c9260) bY bC (B 4095) (B 4095)&&V (Z 0x38750968a80b58d28788f7111c97d56572c98db) bU bC (B 4095) (B 4095)))&&(V (Z 0x5c77488c944a58d70e88f1ca6547d520a25429b51b6e0) da dc (B 3071) (B 4091)&&V (Z fX) bG dJ (B 2815) (B 4091)))&&(V (Z fW) bG dJ (B 3455) (B 4091)&&V (Z 0x40c59289e) eb bM (B 3963) (B 3963))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qV11:(((((V (Z 0x7927d38148568975d24934d4) 33285996544 dK (B 3903) (B 1983)&&V (Z 0x4c67c864954c84e6cf59289470c21225731738f3d749d5de51d8e075e) cW cF (B 4095) (B 4095))&&V (Z 0x4c77c864954d84e6cf5c78d474d1d621634f39c8a0520) 15036113792 cF (B 4095) (B 4095))&&(V (Z 0x40c59289e) dz fK (B 4095) (B 4095)&&V (Z 0x1c628834c40e793854895554) aS bQ (B 4095) (B 4095)))&&(V (Z 0x7cd84e8cf3916536d47553e0) dq aM (B 4095) (B 4095)&&V (Z 0x1c634c793814855) er bQ (B 4095) (B 4095)))&&(V (Z 0x59271889e) d4 cF (B 4095) (B 4095)&&V (Z 0x30738948a50b40754d28988f5c77113491cb7c964b45860b2da8db3de789260) eA cK (B 4095) (B 4095)))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL0:((((((((((B 1951).all (fun x=>(B 1983).contains x)&&(B 3999).all (fun x=>x==aQ||(B 1951).contains x))&&(B 3995).all (fun x=>(B 4059).contains x))&&(B 3999).all (fun x=>x==258048||(B 3995).contains x))&&((((B 3935).all (fun x=>x==aH||(B 2911).contains x)&&(B 3933).all (fun x=>(B 4061).contains x))&&(B 3935).all (fun x=>x==4032||(B 3933).contains x))&&(B 2783).all (fun x=>(B 2815).contains x)))&&((((B 3807).all (fun x=>x==aH||(B 2783).contains x)&&(B 3803).all (fun x=>(B 4059).contains x))&&(B 3807).all (fun x=>x==258048||(B 3803).contains x))&&(B 3551).all (fun x=>x==aH||(B 2527).contains x)))&&((((B 3549).all (fun x=>(B 4061).contains x)&&(B 3551).all (fun x=>x==4032||(B 3549).contains x))&&(B 2975).all (fun x=>(B 3999).contains x))&&(B 3039).all (fun x=>x==aG||(B 2975).contains x)))&&(((((((B 3035).all (fun x=>(B 4059).contains x)&&(B 3039).all (fun x=>x==258048||(B 3035).contains x))&&(B 2015).all (fun x=>x==aG||(B 1951).contains x))&&(B 2011).all (fun x=>(B 4059).contains x))&&((((B 2015).all (fun x=>x==258048||(B 2011).contains x)&&(B 4063).all (fun x=>x==aH||(B 3039).contains x))&&(B 4063).all (fun x=>x==aZ||(B 3551).contains x))&&(B 4063).all (fun x=>x==aK||(B 3935).contains x)))&&((((B 4063).all (fun x=>x==aG||(B 3999).contains x)&&(B 3039).all (fun x=>(B 4063).contains x))&&(B 2975).all (fun x=>(B 3039).contains x))&&(B 3999).all (fun x=>x==aH||(B 2975).contains x)))&&((((B 3807).all (fun x=>x==aD||(B 3799).contains x)&&(B 4063).all (fun x=>x==aI||(B 3807).contains x))&&(B 4063).all (fun x=>x==aQ||(B 2015).contains x))&&(B 3807).all (fun x=>(B 4063).contains x))))&&(((((((B 2015).all (fun x=>x==aD||(B 2007).contains x)&&(B 1815).all (fun x=>x==aZ||(B 1303).contains x))&&(B 1823).all (fun x=>x==aD||(B 1815).contains x))&&(B 1951).all (fun x=>x==aK||(B 1823).contains x))&&((((B 3151).all (fun x=>x==aQ||(B 1103).contains x)&&(B 3663).all (fun x=>x==aZ||(B 3151).contains x))&&(B 3919).all (fun x=>x==aI||(B 3663).contains x))&&(B 3935).all (fun x=>x==aC||(B 3919).contains x)))&&((((B 4063).all (fun x=>x==aC||(B 4047).contains x)&&(B 4063).all (fun x=>x==aD||(B 4055).contains x))&&(B 4063).all (fun x=>x==258048||(B 4059).contains x))&&(B 4063).all (fun x=>x==4032||(B 4061).contains x)))&&((((B 3453).all (fun x=>(B 3455).contains x)&&(B 3965).all (fun x=>x==aZ||(B 3453).contains x))&&(B 1981).all (fun x=>(B 1983).contains x))&&(B 2045).all (fun x=>x==aG||(B 1981).contains x))))&&(((((((B 4093).all (fun x=>x==aQ||(B 2045).contains x)&&(B 4093).all (fun x=>x==aK||(B 3965).contains x))&&(B 2815).all (fun x=>(B 2815).contains x))&&Nat.ble 11 13)&&((((B 1021).all (fun x=>(B 1023).contains x)&&(B 3069).all (fun x=>x==aQ||(B 1021).contains x))&&(B 4055).all (fun x=>(B 4055).contains x))&&Nat.ble 12 14))&&((((B 3069).all (fun x=>x==aC||(B 3053).contains x)&&(B 4093).all (fun x=>x==aH||(B 3069).contains x))&&(B 4093).all (fun x=>x==258048||(B 4089).contains x))&&(B 3963).all (fun x=>x==aC||(B 3947).contains x)))&&((((B 3963).all (fun x=>x==4032||(B 3961).contains x)&&(B 3835).all (fun x=>x==aC||(B 3819).contains x))&&(B 3771).all (fun x=>(B 3775).contains x))&&(B 4027).all (fun x=>x==aI||(B 3771).contains x))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL1:((((((((((B 4027).all (fun x=>x==4032||(B 4025).contains x)&&(B 4091).all (fun x=>x==aK||(B 3963).contains x))&&(B 4091).all (fun x=>x==aG||(B 4027).contains x))&&(B 4091).all (fun x=>x==aI||(B 3835).contains x))&&((((B 1983).all (fun x=>x==aT||(B 1951).contains x)&&(B 1979).all (fun x=>(B 1983).contains x))&&(B 2043).all (fun x=>x==aG||(B 1979).contains x))&&(B 4091).all (fun x=>x==aQ||(B 2043).contains x)))&&((((B 1983).all (fun x=>(B 1983).contains x)&&Nat.ble 10 11)&&(B 1019).all (fun x=>(B 1023).contains x))&&(B 3067).all (fun x=>x==aQ||(B 1019).contains x)))&&((((B 3065).all (fun x=>(B 4089).contains x)&&(B 3067).all (fun x=>x==4032||(B 3065).contains x))&&(B 2911).all (fun x=>(B 2911).contains x))&&Nat.ble 12 13))&&(((((((B 3003).all (fun x=>(B 3007).contains x)&&(B 3067).all (fun x=>x==aG||(B 3003).contains x))&&(B 3067).all (fun x=>x==aC||(B 3051).contains x))&&(B 4091).all (fun x=>x==aH||(B 3067).contains x))&&((((B 4023).all (fun x=>x==4032||(B 4021).contains x)&&(B 2999).all (fun x=>(B 3007).contains x))&&(B 4023).all (fun x=>x==aH||(B 2999).contains x))&&(B 3831).all (fun x=>x==258048||(B 3827).contains x)))&&((((B 3063).all (fun x=>x==aI||(B 2807).contains x)&&(B 3063).all (fun x=>x==aG||(B 2999).contains x))&&(B 3959).all (fun x=>x==258048||(B 3955).contains x))&&(B 4087).all (fun x=>x==aH||(B 3063).contains x)))&&((((B 4087).all (fun x=>x==aK||(B 3959).contains x)&&(B 4087).all (fun x=>x==aI||(B 3831).contains x))&&(B 4087).all (fun x=>x==aG||(B 4023).contains x))&&(B 3111).all (fun x=>x==aH||(B 2087).contains x))))&&(((((((B 3623).all (fun x=>x==aZ||(B 3111).contains x)&&(B 3879).all (fun x=>x==aI||(B 3623).contains x))&&(B 4007).all (fun x=>x==aK||(B 3879).contains x))&&(B 4071).all (fun x=>x==aG||(B 4007).contains x))&&((((B 4087).all (fun x=>x==aC||(B 4071).contains x)&&(B 2039).all (fun x=>x==aH||(B 1015).contains x))&&(B 2037).all (fun x=>(B 4093).contains x))&&(B 2039).all (fun x=>x==4032||(B 2037).contains x)))&&((((B 4087).all (fun x=>x==aQ||(B 2039).contains x)&&(B 3823).all (fun x=>x==aH||(B 2799).contains x))&&(B 4089).all (fun x=>(B 4089).contains x))&&(B 3823).all (fun x=>x==258048||(B 3819).contains x)))&&((((B 2031).all (fun x=>x==258048||(B 2027).contains x)&&(B 2895).all (fun x=>(B 4047).contains x))&&(B 2927).all (fun x=>x==aT||(B 2895).contains x))&&(B 3951).all (fun x=>x==aH||(B 2927).contains x))))&&(((((((B 3051).all (fun x=>(B 3051).contains x)&&(B 3055).all (fun x=>x==258048||(B 3051).contains x))&&(B 4079).all (fun x=>x==aI||(B 3823).contains x))&&(B 3815).all (fun x=>(B 4071).contains x))&&((((B 3823).all (fun x=>x==aD||(B 3815).contains x)&&(B 4079).all (fun x=>(B 4095).contains x))&&(B 4079).all (fun x=>x==aK||(B 3951).contains x))&&(B 4079).all (fun x=>x==aH||(B 3055).contains x)))&&((((B 4079).all (fun x=>x==aQ||(B 2031).contains x)&&(B 3117).all (fun x=>x==aQ||(B 1069).contains x))&&(B 3629).all (fun x=>x==aZ||(B 3117).contains x))&&(B 3885).all (fun x=>x==aI||(B 3629).contains x)))&&((((B 4013).all (fun x=>x==aK||(B 3885).contains x)&&(B 4015).all (fun x=>x==4032||(B 4013).contains x))&&(B 2991).all (fun x=>(B 3007).contains x))&&(B 4015).all (fun x=>x==aH||(B 2991).contains x))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL2:((((((((((B 4079).all (fun x=>x==aG||(B 4015).contains x)&&(B 3767).all (fun x=>(B 3775).contains x))&&(B 4023).all (fun x=>x==aI||(B 3767).contains x))&&(B 3853).all (fun x=>x==aZ||(B 3341).contains x))&&((((B 3981).all (fun x=>x==aK||(B 3853).contains x)&&(B 4013).all (fun x=>x==aT||(B 3981).contains x))&&(B 4029).all (fun x=>x==aC||(B 4013).contains x))&&(B 4031).all (fun x=>x==4032||(B 4029).contains x)))&&((((B 4031).all (fun x=>x==aD||(B 4023).contains x)&&(B 4031).all (fun x=>x==aC||(B 4015).contains x))&&(B 4031).all (fun x=>x==aQ||(B 1983).contains x))&&(B 4031).all (fun x=>x==aH||(B 3007).contains x)))&&((((B 3967).all (fun x=>x==aD||(B 3959).contains x)&&(B 3967).all (fun x=>x==aZ||(B 3455).contains x))&&(B 3963).all (fun x=>(B 4091).contains x))&&(B 3967).all (fun x=>x==258048||(B 3963).contains x)))&&(((((((B 3839).all (fun x=>x==aH||(B 2815).contains x)&&(B 3835).all (fun x=>(B 4091).contains x))&&(B 3839).all (fun x=>x==258048||(B 3835).contains x))&&(B 3583).all (fun x=>x==aK||(B 3455).contains x))&&((((B 3583).all (fun x=>x==aG||(B 3519).contains x)&&(B 3581).all (fun x=>(B 4093).contains x))&&(B 3583).all (fun x=>x==4032||(B 3581).contains x))&&(B 2935).all (fun x=>(B 2943).contains x)))&&((((B 3063).all (fun x=>x==aK||(B 2935).contains x)&&(B 3071).all (fun x=>x==4032||(B 3069).contains x))&&(B 3071).all (fun x=>x==aC||(B 3055).contains x))&&(B 3071).all (fun x=>x==aD||(B 3063).contains x)))&&((((B 3007).all (fun x=>(B 3007).contains x)&&(B 3071).all (fun x=>x==aG||(B 3007).contains x))&&(B 3071).all (fun x=>x==258048||(B 3067).contains x))&&(B 1021).all (fun x=>(B 3069).contains x))))&&(((((((B 2045).all (fun x=>x==aH||(B 1021).contains x)&&(B 2045).all (fun x=>x==258048||(B 2041).contains x))&&(B 4059).all (fun x=>(B 4059).contains x))&&(B 2039).all (fun x=>x==258048||(B 2035).contains x))&&((((B 2043).all (fun x=>x==aH||(B 1019).contains x)&&(B 2047).all (fun x=>x==258048||(B 2043).contains x))&&(B 2047).all (fun x=>x==aD||(B 2039).contains x))&&(B 2047).all (fun x=>x==aC||(B 2031).contains x)))&&((((B 2047).all (fun x=>x==4032||(B 2045).contains x)&&(B 1983).all (fun x=>(B 4031).contains x))&&(B 2047).all (fun x=>x==aG||(B 1983).contains x))&&(B 4087).all (fun x=>(B 4087).contains x)))&&(((Nat.ble 6 7&&(B 4095).all (fun x=>x==258048||(B 4091).contains x))&&(B 4095).all (fun x=>x==aT||(B 4063).contains x))&&(B 4095).all (fun x=>x==aC||(B 4079).contains x))))&&(((((((B 4095).all (fun x=>x==4032||(B 4093).contains x)&&(B 4085).all (fun x=>(B 4093).contains x))&&(B 4087).all (fun x=>x==4032||(B 4085).contains x))&&(B 4077).all (fun x=>(B 4093).contains x))&&((((B 4079).all (fun x=>x==4032||(B 4077).contains x)&&(B 4075).all (fun x=>(B 4079).contains x))&&(B 4091).all (fun x=>x==aC||(B 4075).contains x))&&(B 4089).all (fun x=>(B 4093).contains x)))&&((((B 4091).all (fun x=>x==4032||(B 4089).contains x)&&(B 3583).all (fun x=>(B 3583).contains x))&&(B 2045).all (fun x=>(B 4093).contains x))&&(B 4095).all (fun x=>x==aQ||(B 2047).contains x)))&&((((B 4095).all (fun x=>x==aD||(B 4087).contains x)&&(B 3823).all (fun x=>(B 3823).contains x))&&(B 2045).all (fun x=>(B 2045).contains x))&&(B 3959).all (fun x=>x==aI||(B 3703).contains x))))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL3:((((((((B 3957).all (fun x=>(B 4093).contains x)&&(B 3959).all (fun x=>x==4032||(B 3957).contains x))&&(B 4055).all (fun x=>(B 4087).contains x))&&(B 3423).all (fun x=>(B 3455).contains x))&&(B 3935).all (fun x=>x==aZ||(B 3423).contains x))&&((((Nat.ble 9 11&&(B 3935).all (fun x=>x==aI||(B 3679).contains x))&&(B 3933).all (fun x=>(B 4093).contains x))&&(B 3899).all (fun x=>(B 3903).contains x))&&(B 3963).all (fun x=>x==aG||(B 3899).contains x)))&&((((B 4095).all (fun x=>x==aK||(B 3967).contains x)&&(B 4095).all (fun x=>x==aI||(B 3839).contains x))&&(B 4095).all (fun x=>x==aH||(B 3071).contains x))&&(B 4095).all (fun x=>x==aG||(B 4031).contains x)))&&((((B 4095).all (fun x=>x==aZ||(B 3583).contains x)&&(B 4063).all (fun x=>(B 4063).contains x))&&Nat.ble 13 14)&&(B 4062).all (fun x=>(B 4063).contains x)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma s10:SF ey 4061 14:=pS (G (G qI0)) (O (G (G qA0))) a6
set_option maxHeartbeats 0 in
lemma s11:SF dW 4061 14:=pS (E (G qI0)) (N (G (G qA0))) (H s10 a6)
set_option maxHeartbeats 0 in
lemma s12:SF dE 4061 14:=pS (I (G qI0)) (O (E (G qA0))) (H s11 a6)
set_option maxHeartbeats 0 in
lemma s13:SF aL 4061 14:=pS (F (G qI0)) (N (E (G qA0))) (H s12 a6)
set_option maxHeartbeats 0 in
lemma s14:SF aA 4061 14:=pS (G (E qI0)) (O (I (G qA0))) (H s13 a6)
set_option maxHeartbeats 0 in
lemma s15:SF fD 4059 14:=pS (E (E qI0)) (N (I (G qA0))) a6
set_option maxHeartbeats 0 in
lemma s16:SF 67645992960 4059 14:=pS (I (E qI0)) (O (F (G qA0))) (H s15 a6)
set_option maxHeartbeats 0 in
lemma s17:SF eL 4059 14:=pS (F (E qI0)) (N (F (G qA0))) (H s16 a6)
set_option maxHeartbeats 0 in
lemma s18:SF aW 4059 14:=pS (G (I qI0)) (O (G (E qA0))) (H s17 a6)
set_option maxHeartbeats 0 in
lemma s19:SF aA 4059 14:=pS (G (E qI0)) (N (G (E qA0))) (H s18 a6)
set_option maxHeartbeats 0 in
lemma s20:SF ez 4055 14:=pS (E (I qI0)) (O (E (E qA0))) a6
set_option maxHeartbeats 0 in
lemma s21:SF cT 4055 14:=pS (I (I qI0)) (N (E (E qA0))) (H s20 a6)
set_option maxHeartbeats 0 in
lemma s22:SF bS 4055 14:=pS (F (I qI0)) (O (I (E qA0))) (H s21 a6)
set_option maxHeartbeats 0 in
lemma s23:SF aW 4055 14:=pS (G (I qI0)) (N (I (E qA0))) (H s22 a6)
set_option maxHeartbeats 0 in
lemma s24:SF aA 4055 14:=pS (G (E qI0)) (N (G (E qA0))) (H s23 a6)
lemma s25:SF db 4047 14:=a3 (O (G (G qV0))) s10
set_option maxHeartbeats 0 in
lemma s26:SF cU 4047 14:=pS (G (F qI0)) (O (F (E qA0))) (H s25 a6)
set_option maxHeartbeats 0 in
lemma s27:SF bS 4047 14:=pS (F (I qI0)) (N (F (E qA0))) (H s26 a6)
set_option maxHeartbeats 0 in
lemma s28:SF aW 4047 14:=pS (G (I qI0)) (N (I (E qA0))) (H s27 a6)
set_option maxHeartbeats 0 in
lemma s29:SF aA 4047 14:=pS (G (E qI0)) (N (G (E qA0))) (H s28 a6)
set_option maxHeartbeats 0 in
lemma s30:SF aR 3999 7:=pS (E (F qI0)) (O (G (I qA0))) a6
set_option maxHeartbeats 0 in
lemma s31:SF aX 3999 6:=pS (I (F qI0)) (N (G (I qA0))) a6
lemma s32:SF dQ 3999 6:=a3 (N (G (G qV0))) s31
lemma s33:SF eC 3999 6:=a3 (O (E (G qV0))) s31
set_option maxHeartbeats 0 in
lemma s34:SF fE 3999 10:=pS (F (F qI0)) (O (E (I qA0))) (H s30 (H s31 (H s32 (H s33 a6))))
set_option maxHeartbeats 0 in
lemma s35:SF bT 3999 7:=pS (G (G qI1)) (N (E (I qA0))) a6
lemma s36:SF dC 3999 7:=a3 (N (E (G qV0))) s35
lemma s37:SF eD 3999 7:=a3 (O (I (G qV0))) s35
set_option maxHeartbeats 0 in
lemma s38:SF bB 3999 3:=pS (E (G qI1)) (O (I (I qA0))) a6
lemma s39:SF b8 3999 3:=a3 (N (I (G qV0))) s38
lemma s40:SF aP 3999 3:=a3 (O (F (G qV0))) s38
abbrev L41:W (ℕ×ℕ):=[(fE,11),(bT,8),(dC,8),(eD,8),(aR,8),(eC,7),(bB,4),(b8,4),(aP,4)]
def I41:W J:=[⟨1984,0x1ffe00000003ff,0x630e183830600010402045c7,0x1ffe0000000238,0x630e1838307ffe1040204638,0x630e18383060001040204400,0x1041001000000,0,0x1041001000000,0x40041041⟩,⟨8126464,0x7ffffe00000001ffc00,0x1843060000000c200800d9808,0x7ffffe0000000126400,0x1843067ffffe0c20080126408,0x1843060000000c20080000008,0x41040041000,0,0x41040041000,0x1000001000041⟩,⟨520093696,0xfff800000000003fe00000,0x6180001c0c3870c211dc20010,0xfff8000000000022200000,0x618fff9c0c3870c2122220010,0x6180001c0c3870c2100020010,0x1000000000040,0,0x1000000000040,0x41041041001⟩,⟨2181562496,0x1f0000000000000fc0000000,0x2c014285060a14601c4448882,0x1f0000000000000e00000000,0x2df14285060a1460e04448882,0x2c014285060a1460004448882,0x1040001000,0,0x1040001000,0x1040001040041⟩,⟨4363124992,0x3e000000003f,0x50ca0c4828512808408891038,0x3e0000000007,0x50ca0c4828512be8408891007,0x50ca0c4828512808408891000,0x1041041000001,0,0x1041041000001,266304⟩,⟨8726249984,0x7e0000007f00001f00003c000,0x120811200244083011024104,0x7e0000007f00001c000018000,0x7f2081127f24409c011018104,0x120811200244080011000104,0x1040000040040,0,0x1040000040040,0x1041001001⟩,⟨17452499968,0xfe07f8001fc0003c1c03c0,0x100040800210820100200,0xfe07f8001fc0001c0c01c0,0xff07fc081fe1081c0c01c0,0x100040800210800000000,0x1041001041040,0,0x1041001041040,0x40000001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI41:I41=l5 dY fi L41 (B 3999):=by rfl
abbrev f41 (k:ℕ) (q:aa×g7):aa:=!l8 dY fi fF dy dV k q.1 q.2.ls q.2.pz q.2.ws
abbrev r41:W g7:=u4 dy dV 0x28a28964924921 12 [] dY I41
lemma c41:d8 dY fi fF dy dV 0x28a28964924921 12 L41=AC:=b4 (I (G qI1)) (by decide +kernel)
abbrev o41k:W (aa×g7):=(r41).flatMap (fun s=>t6 dY dy dV 11 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41s_0:((o41k).take 23).all (f41 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41s_d1:((o41k).drop 23).all (f41 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41s:(o41k).all (f41 11)=AC:=U1 o41s_0 o41s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41:(r41).all (fun s=>!l8 dY fi fF dy dV 12 AC s.ls s.pz s.ws)=AC:=N7 dY fi fF dy dV 9 r41 (by decide +kernel) o41s
lemma s41:SF dY 3999 12:=pSL hI41 c41 (H s34 (H s35 (H s36 (H s37 (H s30 (H s33 (H s38 (H s39 (H s40 a6))))))))) o41
set_option maxHeartbeats 0 in
lemma s42:SF aD 1983 13:=pS (F (G qI1)) (N (I (I qA0))) a6
set_option maxHeartbeats 0 in
lemma s43:SF cT 1951 13:=pS (I (I qI0)) (O (F (I qA0))) (H (sM 1951 (G (G (G qL0))) s42) a6)
set_option maxHeartbeats 0 in
lemma s44:SF bS 1951 13:=pS (F (I qI0)) (N (F (I qA0))) (H s43 a6)
set_option maxHeartbeats 0 in
lemma s45:SF aL 1951 13:=pS (F (G qI0)) (O (G (F qA0))) (H s44 a6)
set_option maxHeartbeats 0 in
lemma q46:RF aL 3999 13 [aQ]:=pR (F (G qI0)) (N (G (F qA0))) (H s41 a6)
lemma s47:SF aL 3999 13:=sSp (E (G (G qL0))) s45 q46
set_option maxHeartbeats 0 in
lemma q48:RF aA 3999 14 [258048]:=pR (G (E qI0)) (O (E (F qA0))) (H s47 a6)
lemma s49:SF aA 3999 14:=sSp (F (G (G qL0))) (sM 3995 (I (G (G qL0))) s19) q48
set_option maxHeartbeats 0 in
lemma s50:SF dz 3935 7:=pS (G (E qI1)) (N (E (F qA0))) a6
set_option maxHeartbeats 0 in
lemma s51:SF cV 3935 6:=pS (E (E qI1)) (O (I (F qA0))) a6
set_option maxHeartbeats 0 in
lemma s52:SF aP 3935 3:=pS (I (E qI1)) (N (I (F qA0))) a6
set_option maxHeartbeats 0 in
lemma s53:SF bI 3935 4:=pS (F (E qI1)) (O (F (F qA0))) a6
set_option maxHeartbeats 0 in
lemma s54:SF dF 3935 9:=pS (G (I qI1)) (N (F (F qA0))) (H s50 (H s51 (H s52 (H s53 a6))))
lemma s55:SF bM 3935 9:=a3 (N (F (G qV0))) s54
lemma s56:SF ef 3935 4:=a3 (O (G (E qV0))) s53
set_option maxHeartbeats 0 in
lemma s57:SF dG 3935 8:=pS (E (I qI1)) (O (G (G qA1))) (H s56 a6)
set_option maxHeartbeats 0 in
lemma s58:SF aM 3935 6:=pS (I (I qI1)) (N (G (G qA1))) a6
set_option maxHeartbeats 0 in
lemma s59:SF cN 3935 8:=pS (F (I qI1)) (O (E (G qA1))) (H s58 a6)
lemma s60:SF dq 3935 6:=a3 (N (G (E qV0))) s51
lemma s61:SF bV 3935 3:=a3 (O (E (E qV0))) s52
set_option maxHeartbeats 0 in
lemma s62:SF dZ 3935 10:=pS (G (F qI1)) (N (E (G qA1))) (H s57 (H s59 (H s60 (H s51 (H s61 a6)))))
set_option maxHeartbeats 0 in
lemma s63:SF cB 3935 7:=pS (E (F qI1)) (O (I (G qA1))) a6
lemma s64:SF cY 3935 8:=a3 (N (E (E qV0))) s57
set_option maxHeartbeats 0 in
lemma s65:SF aR 3935 6:=pS (E (F qI0)) (N (I (G qA1))) a6
lemma s66:SF b8 3935 3:=a3 (O (I (E qV0))) s52
set_option maxHeartbeats 0 in
lemma s67:SF bY 3935 12:=pS (I (F qI1)) (O (F (G qA1))) (H s54 (H s55 (H s62 (H s63 (H s64 (H s65 (H s66 (H s61 a6))))))))
set_option maxHeartbeats 0 in
lemma s68:SF aT 2911 13:=pS (F (F qI1)) (N (F (G qA1))) a6
set_option maxHeartbeats 0 in
lemma s69:SF cU 2911 13:=pS (G (F qI0)) (O (G (E qA1))) (H s68 a6)
set_option maxHeartbeats 0 in
lemma s70:SF bS 2911 13:=pS (F (I qI0)) (N (G (E qA1))) (H s69 a6)
set_option maxHeartbeats 0 in
lemma s71:SF aW 2911 13:=pS (G (I qI0)) (O (E (E qA1))) (H s70 a6)
set_option maxHeartbeats 0 in
lemma q72:RF aW 3935 13 [aH]:=pR (G (I qI0)) (N (E (E qA1))) (H s67 a6)
lemma s73:SF aW 3935 13:=sSp (G (E (G qL0))) s71 q72
set_option maxHeartbeats 0 in
lemma q74:RF aA 3935 14 [4032]:=pR (G (E qI0)) (O (I (E qA1))) (H s73 a6)
lemma s75:SF aA 3935 14:=sSp (I (E (G qL0))) (sM 3933 (E (E (G qL0))) s14) q74
lemma s76:SF el 3807 7:=a3 (N (I (E qV0))) s35
lemma s77:SF dr 3807 7:=a3 (O (F (E qV0))) s35
set_option maxHeartbeats 0 in
lemma s78:SF dH 3807 6:=pS (G (G qI2)) (N (I (E qA1))) a6
lemma s79:SF ds 3807 3:=a3 (N (F (E qV0))) s38
set_option maxHeartbeats 0 in
lemma s80:SF bA 3807 10:=pS (E (G qI2)) (O (F (E qA1))) (H s76 (H s77 (H s78 (H s79 a6))))
lemma s81:SF dC 3807 7:=a3 (O (G (I qV0))) s35
lemma s82:SF cP 3807 6:=a3 (N (G (I qV0))) s31
set_option maxHeartbeats 0 in
lemma s83:SF 49085156160 3807 10:=pS (I (G qI2)) (N (F (E qA1))) (H s76 (H s81 (H s82 a6)))
lemma s84:SF eD 3807 7:=a3 (O (E (I qV0))) s35
lemma s85:SF bT 3807 7:=a3 (N (E (I qV0))) s36
set_option maxHeartbeats 0 in
lemma s86:SF bE 3807 10:=pS (F (G qI2)) (O (G (I qA1))) (H s77 (H s84 (H s85 a6)))
set_option maxHeartbeats 0 in
lemma s87:SF eN 3807 10:=pS (G (E qI2)) (N (G (I qA1))) (H s85 (H s81 a6))
set_option maxHeartbeats 0 in
lemma s88:SF bO 3807 12:=pS (E (E qI2)) (O (E (I qA1))) (H s80 (H s83 (H s86 (H s87 (H s81 (H s85 (H s82 (H s79 a6))))))))
lemma s89:SF aC 2815 13:=a3 (O (I (I qV0))) s42
set_option maxHeartbeats 0 in
lemma s90:SF cU 2783 13:=pS (G (F qI0)) (N (E (I qA1))) (H (sM 2783 (F (E (G qL0))) s89) a6)
set_option maxHeartbeats 0 in
lemma s91:SF bS 2783 13:=pS (F (I qI0)) (N (G (E qA1))) (H s90 a6)
set_option maxHeartbeats 0 in
lemma s92:SF aL 2783 13:=pS (F (G qI0)) (O (G (F qA0))) (H s91 a6)
set_option maxHeartbeats 0 in
lemma q93:RF aL 3807 13 [aH]:=pR (F (G qI0)) (O (I (I qA1))) (H s88 a6)
lemma s94:SF aL 3807 13:=sSp (G (I (G qL0))) s92 q93
set_option maxHeartbeats 0 in
lemma q95:RF aA 3807 14 [258048]:=pR (G (E qI0)) (O (E (F qA0))) (H s94 a6)
lemma s96:SF aA 3807 14:=sSp (I (I (G qL0))) (sM 3803 (E (I (G qL0))) s19) q95
lemma s97:SF eE 3551 7:=a3 (N (I (I qV0))) s63
lemma s98:SF em 3551 7:=a3 (O (F (I qV0))) s63
lemma s99:SF eF 3551 6:=a3 (N (F (I qV0))) s65
set_option maxHeartbeats 0 in
lemma s100:SF eA 3551 10:=pS (I (E qI2)) (N (I (I qA1))) (H s97 (H s98 (H s99 a6)))
set_option maxHeartbeats 0 in
lemma s101:SF dz 3551 7:=pS (G (E qI1)) (N (E (F qA0))) a6
lemma s102:SF aM 3551 6:=a3 (O (G (F qV0))) s65
set_option maxHeartbeats 0 in
lemma s103:SF dh 3551 10:=pS (F (E qI2)) (O (F (I qA1))) (H s101 (H s102 (H s99 a6)))
lemma s104:SF aR 3551 6:=a3 (N (G (F qV0))) s58
lemma s105:SF cV 3551 6:=a3 (O (E (F qV0))) s58
lemma s106:SF 44034330624 3551 6:=a3 (N (E (F qV0))) s65
lemma s107:SF dq 3551 6:=a3 (O (I (F qV0))) s58
lemma s108:SF en 3551 3:=a3 (N (I (F qV0))) s52
lemma s109:SF bB 3551 3:=a3 (O (F (F qV0))) s52
lemma s110:SF cZ 3551 3:=a3 (N (F (F qV0))) s52
set_option maxHeartbeats 0 in
lemma s111:SF bY 3551 12:=pS (I (F qI1)) (N (F (I qA1))) (H s100 (H s103 (H s101 (H s98 (H s97 (H s104 (H s105 (H s106 (H s107 (H s108 (H s109 (H s110 a6))))))))))))
set_option maxHeartbeats 0 in
lemma s112:SF aT 2527 13:=pS (F (F qI1)) (N (F (G qA1))) a6
set_option maxHeartbeats 0 in
lemma s113:SF cU 2527 13:=pS (G (F qI0)) (O (G (E qA1))) (H s112 a6)
set_option maxHeartbeats 0 in
lemma s114:SF bS 2527 13:=pS (F (I qI0)) (N (G (E qA1))) (H s113 a6)
set_option maxHeartbeats 0 in
lemma s115:SF aW 2527 13:=pS (G (I qI0)) (O (E (E qA1))) (H s114 a6)
set_option maxHeartbeats 0 in
lemma q116:RF aW 3551 13 [aH]:=pR (G (I qI0)) (N (E (E qA1))) (H s111 a6)
lemma s117:SF aW 3551 13:=sSp (F (I (G qL0))) s115 q116
set_option maxHeartbeats 0 in
lemma q118:RF aA 3551 14 [4032]:=pR (G (E qI0)) (O (I (E qA1))) (H s117 a6)
lemma s119:SF aA 3551 14:=sSp (E (F (G qL0))) (sM 3549 (G (F (G qL0))) s14) q118
lemma s120:SF de 3039 7:=a3 (O (G (G qV1))) s30
set_option maxHeartbeats 0 in
lemma s121:SF dI 3039 8:=pS (G (I qI2)) (O (G (F qA1))) a6
lemma s122:SF bD 3039 6:=a3 (N (G (G qV1))) s78
set_option maxHeartbeats 0 in
lemma s123:SF dB 3039 10:=pS (E (I qI2)) (N (G (F qA1))) (H s120 (H s121 (H s122 a6)))
lemma s124:SF dt 3039 6:=a3 (O (E (G qV1))) s78
set_option maxHeartbeats 0 in
lemma s125:SF cH 3039 8:=pS (I (I qI2)) (O (E (F qA1))) (H s124 a6)
lemma s126:SF eG 3039 6:=a3 (N (E (G qV1))) s78
lemma s127:SF eo 3039 6:=a3 (O (I (G qV1))) s78
lemma s128:SF df 3039 3:=a3 (N (I (G qV1))) s38
set_option maxHeartbeats 0 in
lemma s129:SF cC 3039 10:=pS (F (I qI2)) (N (E (F qA1))) (H s125 (H s122 (H s124 (H s126 (H s127 (H s128 a6))))))
lemma s130:SF cQ 3039 10:=a3 (O (F (G qV1))) s123
lemma s131:SF 30541874944 3039 8:=a3 (N (F (G qV1))) s121
lemma s132:SF fr 3039 8:=a3 (O (G (E qV1))) s125
set_option maxHeartbeats 0 in
lemma s133:SF eO 3039 7:=pS (G (F qI2)) (O (I (F qA1))) a6
lemma s134:SF du 3039 3:=a3 (N (G (E qV1))) s38
set_option maxHeartbeats 0 in
lemma s135:SF aU 3039 10:=pS (E (F qI2)) (N (I (F qA1))) (H s131 (H s132 (H s121 (H s133 (H s134 a6)))))
lemma s136:SF fs 3039 7:=a3 (O (E (E qV1))) s30
set_option maxHeartbeats 0 in
lemma s137:SF aE 3039 12:=pS (I (F qI2)) (O (F (F qA1))) (H s123 (H s129 (H s130 (H s135 (H s136 (H s120 (H s125 a6)))))))
set_option maxHeartbeats 0 in
lemma q138:RF aL 3039 13 [aG]:=pR (F (G qI0)) (N (F (F qA1))) (H s137 a6)
lemma s139:SF aL 3039 13:=sSp (F (F (G qL0))) (sM 2975 (I (F (G qL0))) s47) q138
set_option maxHeartbeats 0 in
lemma q140:RF aA 3039 14 [258048]:=pR (G (E qI0)) (O (E (F qA0))) (H s139 a6)
lemma s141:SF aA 3039 14:=sSp (E (G (E qL0))) (sM 3035 (G (G (E qL0))) s19) q140
lemma s142:SF el 2015 7:=a3 (N (E (E qV1))) s35
lemma s143:SF fe 2015 6:=a3 (O (I (E qV1))) s31
lemma s144:SF cZ 2015 3:=a3 (N (I (E qV1))) s38
set_option maxHeartbeats 0 in
lemma s145:SF aU 2015 10:=pS (E (F qI2)) (O (G (G qA2))) (H s142 (H s143 (H s144 a6)))
lemma s146:SF dr 2015 7:=a3 (O (F (E qV1))) s35
lemma s147:SF bD 2015 6:=a3 (N (F (E qV1))) s31
lemma s148:SF dt 2015 6:=a3 (O (G (I qV1))) s31
set_option maxHeartbeats 0 in
lemma s149:SF cC 2015 10:=pS (F (I qI2)) (N (G (G qA2))) (H s146 (H s147 (H s148 a6)))
lemma s150:SF bK 2015 6:=a3 (N (G (I qV1))) s78
set_option maxHeartbeats 0 in
lemma s151:SF bA 2015 10:=pS (E (G qI2)) (O (E (G qA2))) (H s142 (H s146 (H s150 (H s144 a6))))
set_option maxHeartbeats 0 in
lemma s152:SF eP 2015 7:=pS (F (F qI2)) (N (E (G qA2))) a6
abbrev L153:W (ℕ×ℕ):=[(aU,11),(cC,11),(bA,11),(el,8),(bK,7),(dt,7),(fe,7),(bD,7),(eP,8),(cZ,4)]
def I153:W J:=[⟨3968,0x3fff00000003ff,0x61860e0e0c00008208005c7,0x3fff0000000238,0x61860e0e0ffff0820800638,0x61860e0e0c0000820800400,0x40040001000000,0,0x40040001000000,0x1001040041041⟩,⟨16252928,0x1fffc000000007fc00,0x386187000001c3004103b808,0x1fffc0000000044400,0x3861871fffc1c30041044408,0x386187000001c30041000008,0x40001040040000,0,0x40001040040000,0x1040001001041⟩,⟨1040187392,0x7ffe0000000001ff80000,0xc1800007030e0c108e384010,0x7ffe00000000011c00000,0xc187ffe7030e0c1091c04010,0xc1800007030e0c1080004010,0x1000000000000,0,0x1000000000000,0x40041041041041⟩,⟨2181562496,0x1f8000000000007e0000000,0x4a00a12121424500e2088841,0x1f800000000000700000000,0x4bf8a1212142450702088841,0x4a00a1212142450002088841,0x40001000040001,0,0x40001000040001,0x1040041001040⟩,⟨4363124992,0x3f000000003f,0x90a30a0a0614802104111038,0x3f0000000007,0x90a30a0a0614bf2104111007,0x90a30a0a0614802104111000,0x41041041000000,0,0x41041041000000,266305⟩,⟨8726249984,0xfe0000001fc000f800007c00,0x10840444008081808204482,0xfe0000001fc000e000003800,0xff0840445fc808e008203882,0x10840444008080008200082,0x40040000040,0,0x40040000040,0x41001001041001⟩,⟨17452499968,0x1fffe03fc000007f83c0,0x400000800104200440200,0x1fffe03fc000003b81c0,0x41fffe83fd042003b81c0,0x400000800104200000000,0x40000001041000,0,0x40000001041000,0x1041040000041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI153:I153=l5 aE fj L153 (B 2015):=by rfl
abbrev f153 (k:ℕ) (q:aa×g7):aa:=!l8 aE fj fG ei eI k q.1 q.2.ls q.2.pz q.2.ws
abbrev r153:W g7:=u4 ei eI 0xa24965965921861 12 [] aE I153
lemma c153:d8 aE fj fG ei eI 0xa24965965921861 12 L153=AC:=b4 (I (F qI2)) (by decide +kernel)
abbrev o153k:W (aa×g7):=(r153).flatMap (fun s=>t6 aE ei eI 11 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153s_0:((o153k).take 11).all (f153 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153s_d1:((o153k).drop 11).all (f153 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153s:(o153k).all (f153 11)=AC:=U1 o153s_0 o153s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153:(r153).all (fun s=>!l8 aE fj fG ei eI 12 AC s.ls s.pz s.ws)=AC:=N7 aE fj fG ei eI 9 r153 (by decide +kernel) o153s
lemma s153:SF aE 2015 12:=pSL hI153 c153 (H s145 (H s149 (H s151 (H s142 (H s150 (H s148 (H s143 (H s147 (H s152 (H s144 a6)))))))))) o153
set_option maxHeartbeats 0 in
lemma q154:RF aL 2015 13 [aG]:=pR (F (G qI0)) (N (F (F qA1))) (H s153 a6)
lemma s155:SF aL 2015 13:=sSp (I (G (E qL0))) s45 q154
set_option maxHeartbeats 0 in
lemma q156:RF aA 2015 14 [258048]:=pR (G (E qI0)) (O (E (F qA0))) (H s155 a6)
lemma s157:SF aA 2015 14:=sSp (G (E (E qL0))) (sM 2011 (F (G (E qL0))) s19) q156
lemma s158:SF cD 3999 10:=a3 (O (E (I qV1))) s34
lemma s159:SF aX 3935 7:=a3 (N (E (I qV1))) s63
lemma s160:SF 28991141568 3935 8:=a3 (O (I (I qV1))) s57
lemma s161:SF ft 3935 6:=a3 (N (I (I qV1))) s58
set_option maxHeartbeats 0 in
lemma s162:SF cD 3935 10:=pS (G (G qI3)) (O (I (G qA2))) (H s159 (H s160 (H s161 a6)))
lemma s163:SF cD 3551 10:=a3 (O (F (I qV1))) s100
lemma s164:SF eg 3039 7:=a3 (N (F (I qV1))) s30
lemma s165:SF bP 3039 7:=a3 (O (G (F qV1))) s30
lemma s166:SF aX 3039 6:=a3 (N (G (F qV1))) s78
set_option maxHeartbeats 0 in
lemma s167:SF cD 3039 10:=pS (G (G qI3)) (N (I (G qA2))) (H s164 (H s165 (H s166 a6)))
set_option maxHeartbeats 0 in
lemma s168:SF aS 4063 6:=pS (E (G qI3)) (O (F (G qA2))) a6
set_option maxHeartbeats 0 in
lemma s169:SF bP 4063 6:=pS (I (G qI3)) (N (F (G qA2))) a6
lemma s170:SF ft 4063 6:=a3 (O (E (F qV1))) s169
lemma s171:SF eC 4063 6:=a3 (N (E (F qV1))) s168
lemma s172:SF aX 4063 6:=a3 (O (I (F qV1))) s168
lemma s173:SF eg 4063 6:=a3 (N (I (F qV1))) s169
set_option maxHeartbeats 0 in
lemma s174:SF aB 4063 3:=pS (F (G qI3)) (O (G (E qA2))) a6
lemma s175:SF dS 4063 3:=a3 (O (F (F qV1))) s174
lemma s176:SF dD 4063 3:=a3 (N (F (F qV1))) s174
lemma s177:SF bB 4063 3:=a3 (O (G (G qV2))) s174
set_option maxHeartbeats 0 in
lemma q178:RF cD 4063 10 [aH,aZ,aK,aG]:=pR (G (G qI3)) (N (G (E qA2))) (H s168 (H s169 (H s170 (H s171 (H s172 (H s173 (H s174 (H s175 (H s176 (H s177 a6))))))))))
lemma q179:RF cD 4063 10 [aZ,aK,aG]:=rSp (E (E (E qL0))) s167 q178
lemma q180:RF cD 4063 10 [aK,aG]:=rSp (I (E (E qL0))) s163 q179
lemma q181:RF cD 4063 10 [aG]:=rSp (F (E (E qL0))) s162 q180
lemma s182:SF cD 4063 10:=sSp (G (I (E qL0))) s158 q181
lemma s183:SF cK 4063 10:=a3 (N (G (G qV2))) s182
lemma s184:SF cX 3039 8:=a3 (O (E (G qV2))) s125
lemma s185:SF 30541987840 3039 8:=a3 (N (E (G qV2))) s121
lemma s186:SF fu 3039 3:=a3 (O (I (G qV2))) s38
set_option maxHeartbeats 0 in
lemma s187:SF cI 3039 11:=pS (G (E qI3)) (O (E (E qA2))) (H s184 (H s185 (H (sM 3039 (E (I (E qL0))) s168) (H s186 (H s134 a6)))))
set_option maxHeartbeats 0 in
lemma s188:SF cW 3999 8:=pS (E (E qI3)) (N (E (E qA2))) a6
lemma s189:SF 14180208640 3999 8:=a3 (N (I (G qV2))) s121
set_option maxHeartbeats 0 in
lemma s190:SF dJ 3999 10:=pS (I (E qI3)) (O (I (E qA2))) (H s36 (H s188 (H s189 a6)))
set_option maxHeartbeats 0 in
lemma q191:RF cI 3999 11 [aH]:=pR (G (E qI3)) (N (I (E qA2))) (H s190 a6)
lemma s192:SF cI 3999 11:=sSp (F (I (E qL0))) (sM 2975 (I (I (E qL0))) s187) q191
lemma s193:SF fv 3807 6:=a3 (O (F (G qV2))) s31
lemma s194:SF dT 3807 3:=a3 (N (F (G qV2))) s38
set_option maxHeartbeats 0 in
lemma s195:SF 31625172800 3807 10:=pS (F (E qI3)) (O (F (E qA2))) (H s81 (H s193 (H s194 a6)))
set_option maxHeartbeats 0 in
lemma s196:SF 31146115072 3799 11:=pS (G (I qI3)) (N (F (E qA2))) a6
set_option maxHeartbeats 0 in
lemma s197:SF 31632654336 3799 11:=pS (E (I qI3)) (O (G (I qA2))) (H s196 a6)
set_option maxHeartbeats 0 in
lemma s198:SF 31632773120 3799 11:=pS (I (I qI3)) (N (G (I qA2))) (H s197 a6)
set_option maxHeartbeats 0 in
lemma s199:SF cI 3799 11:=pS (G (E qI3)) (O (E (I qA2))) (H s198 a6)
set_option maxHeartbeats 0 in
lemma q200:RF cI 3807 11 [aD]:=pR (G (E qI3)) (N (E (I qA2))) (H s195 a6)
lemma s201:SF cI 3807 11:=sSp (G (F (E qL0))) s199 q200
lemma s202:SF ep 4063 6:=a3 (O (G (E qV2))) s168
lemma s203:SF du 4063 3:=a3 (N (G (E qV2))) s174
set_option maxHeartbeats 0 in
lemma s204:SF cX 4063 8:=pS (F (I qI3)) (O (I (I qA2))) (H s171 (H s202 (H s203 a6)))
lemma s205:SF em 4063 6:=a3 (O (E (E qV2))) s168
lemma s206:SF er 4063 6:=a3 (N (E (E qV2))) s168
lemma s207:SF dT 4063 3:=a3 (O (I (E qV2))) s174
set_option maxHeartbeats 0 in
lemma s208:SF cO 4063 8:=pS (G (F qI3)) (N (I (I qA2))) (H s205 (H s206 (H s207 a6)))
lemma s209:SF fv 4063 6:=a3 (N (I (E qV2))) s168
lemma s210:SF dv 4063 3:=a3 (O (F (E qV2))) s174
set_option maxHeartbeats 0 in
lemma q211:RF cI 4063 11 [aI,aG,aH]:=pR (G (E qI3)) (O (F (I qA2))) (H s204 (H s208 (H s209 (H s206 (H s168 (H s205 (H s210 a6)))))))
lemma q212:RF cI 4063 11 [aG,aH]:=rSp (E (F (E qL0))) s201 q211
lemma q213:RF cI 4063 11 [aH]:=rSp (G (I (E qL0))) s192 q212
lemma s214:SF cI 4063 11:=sSp (E (E (E qL0))) s187 q213
set_option maxHeartbeats 0 in
lemma s215:SF dK 1983 11:=pS (E (F qI3)) (N (F (I qA2))) a6
set_option maxHeartbeats 0 in
lemma s216:SF 59070218240 1951 11:=pS (I (F qI3)) (O (G (F qA2))) (H (sM 1951 (G (G (G qL0))) s215) a6)
set_option maxHeartbeats 0 in
lemma s217:SF 59992965120 1951 11:=pS (F (F qI3)) (N (G (F qA2))) (H s216 a6)
set_option maxHeartbeats 0 in
lemma s218:SF di 1951 11:=pS (G (G qI4)) (O (E (F qA2))) (H s217 a6)
set_option maxHeartbeats 0 in
lemma q219:RF di 2015 11 [aG]:=pR (G (G qI4)) (N (E (F qA2))) (H s149 a6)
lemma s220:SF di 2015 11:=sSp (I (G (E qL0))) s218 q219
lemma s221:SF dl 4063 8:=a3 (N (F (E qV2))) s204
lemma s222:SF fw 4063 8:=a3 (O (G (I qV2))) s204
lemma s223:SF cH 4063 8:=a3 (N (G (I qV2))) s204
lemma s224:SF bD 4063 6:=a3 (O (E (I qV2))) s168
lemma s225:SF cB 4063 6:=a3 (N (E (I qV2))) s168
lemma s226:SF dQ 4063 6:=a3 (O (I (I qV2))) s168
set_option maxHeartbeats 0 in
lemma s227:SF eR 4063 9:=pS (E (G qI4)) (O (I (F qA2))) (H s172 (H s224 (H s225 (H s226 a6))))
lemma s228:SF aP 4063 3:=a3 (N (I (I qV2))) s174
lemma s229:SF bV 4063 3:=a3 (O (F (I qV2))) s174
lemma s230:SF dU 4063 3:=a3 (N (F (I qV2))) s174
set_option maxHeartbeats 0 in
lemma s231:SF bE 4063 9:=pS (F (G qI2)) (N (I (F qA2))) (H s225 (H s228 (H s229 (H s230 a6))))
lemma s232:SF b8 4063 3:=a3 (O (G (F qV2))) s174
set_option maxHeartbeats 0 in
lemma q233:RF di 4063 11 [aQ]:=pR (G (G qI4)) (O (F (F qA2))) (H s221 (H s222 (H s223 (H s227 (H s231 (H s225 (H s226 (H s172 (H s224 (H s174 (H s228 (H s232 a6))))))))))))
lemma s234:SF di 4063 11:=sSp (I (F (E qL0))) s220 q233
lemma s235:SF 47983020800 4063 8:=a3 (N (G (F qV2))) s208
lemma s236:SF aR 4063 6:=a3 (O (E (F qV2))) s169
set_option maxHeartbeats 0 in
lemma s237:SF b3 4063 8:=pS (I (G qI4)) (N (F (F qA2))) (H s236 (H s210 a6))
lemma s238:SF eU 3807 7:=a3 (N (E (F qV2))) s152
set_option maxHeartbeats 0 in
lemma s239:SF bJ 3807 9:=pS (F (G qI4)) (O (G (G qA3))) (H (sM 3807 (F (F (E qL0))) s205) (H s238 a6))
set_option maxHeartbeats 0 in
lemma q240:RF bJ 4063 9 [aI]:=pR (F (G qI4)) (N (G (G qA3))) (H s237 a6)
lemma s241:SF bJ 4063 9:=sSp (E (F (E qL0))) s239 q240
lemma s242:SF aM 2015 7:=a3 (O (I (F qV2))) s30
set_option maxHeartbeats 0 in
lemma s243:SF 45108166656 2007 8:=pS (G (E qI4)) (O (E (G qA3))) a6
set_option maxHeartbeats 0 in
lemma s244:SF bK 2007 8:=pS (E (E qI4)) (N (E (G qA3))) (H s243 a6)
set_option maxHeartbeats 0 in
lemma s245:SF cN 2007 8:=pS (F (I qI1)) (O (I (G qA3))) (H s244 a6)
set_option maxHeartbeats 0 in
lemma q246:RF cN 2015 8 [aD]:=pR (F (I qI1)) (N (I (G qA3))) (H s242 a6)
lemma s247:SF cN 2015 8:=sSp (G (G (I qL0))) s245 q246
set_option maxHeartbeats 0 in
lemma s248:SF 44034162688 1951 8:=pS (I (E qI4)) (O (F (G qA3))) a6
set_option maxHeartbeats 0 in
lemma s249:SF 46170898432 1823 8:=pS (F (E qI4)) (N (F (G qA3))) a6
set_option maxHeartbeats 0 in
lemma s250:SF fH 1815 8:=pS (G (I qI4)) (O (G (E qA3))) a6
set_option maxHeartbeats 0 in
lemma s251:SF dj 1303 9:=pS (E (I qI4)) (N (G (E qA3))) a6
set_option maxHeartbeats 0 in
lemma q252:RF dj 1815 9 [aZ]:=pR (E (I qI4)) (O (E (E qA3))) (H s250 a6)
lemma s253:SF dj 1815 9:=sSp (E (G (I qL0))) s251 q252
set_option maxHeartbeats 0 in
lemma q254:RF dj 1823 9 [aD]:=pR (E (I qI4)) (N (E (E qA3))) (H s249 a6)
lemma s255:SF dj 1823 9:=sSp (I (G (I qL0))) s253 q254
set_option maxHeartbeats 0 in
lemma q256:RF dj 1951 9 [aK]:=pR (E (I qI4)) (O (I (E qA3))) (H s248 a6)
lemma s257:SF dj 1951 9:=sSp (F (G (I qL0))) s255 q256
set_option maxHeartbeats 0 in
lemma s258:SF d4 1951 9:=pS (I (I qI4)) (N (I (E qA3))) (H s257 a6)
set_option maxHeartbeats 0 in
lemma s259:SF dh 1951 9:=pS (F (E qI2)) (O (F (E qA3))) (H s258 a6)
set_option maxHeartbeats 0 in
lemma q260:RF dh 2015 9 [aG]:=pR (F (E qI2)) (N (F (E qA3))) (H s247 a6)
lemma s261:SF dh 2015 9:=sSp (I (G (E qL0))) s259 q260
set_option maxHeartbeats 0 in
lemma q262:RF dh 4063 9 [aQ]:=pR (F (E qI2)) (O (G (I qA3))) (H s237 a6)
lemma s263:SF dh 4063 9:=sSp (I (F (E qL0))) s261 q262
lemma s264:SF 49392315264 3935 8:=a3 (N (I (F qV2))) s57
set_option maxHeartbeats 0 in
lemma s265:SF 45801799680 3919 8:=pS (F (I qI4)) (N (G (I qA3))) a6
set_option maxHeartbeats 0 in
lemma s266:SF 41439723520 3663 8:=pS (G (F qI4)) (O (E (I qA3))) a6
set_option maxHeartbeats 0 in
lemma s267:SF 15267266560 3151 8:=pS (E (F qI4)) (N (E (I qA3))) a6
set_option maxHeartbeats 0 in
lemma s268:SF dk 1103 9:=pS (I (F qI4)) (O (I (I qA3))) a6
set_option maxHeartbeats 0 in
lemma q269:RF dk 3151 9 [aQ]:=pR (I (F qI4)) (N (I (I qA3))) (H s267 a6)
lemma s270:SF dk 3151 9:=sSp (G (E (I qL0))) s268 q269
set_option maxHeartbeats 0 in
lemma q271:RF dk 3663 9 [aZ]:=pR (I (F qI4)) (O (F (I qA3))) (H s266 a6)
lemma s272:SF dk 3663 9:=sSp (E (E (I qL0))) s270 q271
set_option maxHeartbeats 0 in
lemma q273:RF dk 3919 9 [aI]:=pR (I (F qI4)) (N (F (I qA3))) (H s265 a6)
lemma s274:SF dk 3919 9:=sSp (I (E (I qL0))) s272 q273
set_option maxHeartbeats 0 in
lemma s275:SF dG 3919 9:=pS (E (I qI1)) (O (G (F qA3))) (H s274 a6)
set_option maxHeartbeats 0 in
lemma s276:SF bF 3919 9:=pS (F (F qI4)) (N (G (F qA3))) (H s275 a6)
set_option maxHeartbeats 0 in
lemma q277:RF bF 3935 9 [aC]:=pR (F (F qI4)) (O (E (F qA3))) (H s264 a6)
lemma s278:SF bF 3935 9:=sSp (F (E (I qL0))) s276 q277
set_option maxHeartbeats 0 in
lemma q279:RF bF 4063 9 [aK]:=pR (F (F qI4)) (N (E (F qA3))) (H s235 a6)
lemma s280:SF bF 4063 9:=sSp (F (E (E qL0))) s278 q279
lemma s281:SF es 4063 6:=a3 (O (F (F qV2))) s169
set_option maxHeartbeats 0 in
lemma s282:SF bX 4063 9:=pS (G (G qI5)) (O (I (F qA3))) (H s281 (H s206 (H s230 (H s228 a6))))
lemma s283:SF et 2015 6:=a3 (N (F (F qV2))) s31
set_option maxHeartbeats 0 in
lemma s284:SF dF 2015 7:=pS (G (I qI1)) (N (I (F qA3))) a6
set_option maxHeartbeats 0 in
lemma s285:SF 50478189504 2015 8:=pS (E (G qI5)) (O (F (F qA3))) a6
set_option maxHeartbeats 0 in
lemma s286:SF eS 2015 10:=pS (I (G qI5)) (N (F (F qA3))) (H s283 (H s284 (H s285 a6)))
set_option maxHeartbeats 0 in
lemma q287:RF eS 4063 10 [aQ]:=pR (I (G qI5)) (O (G (G qA4))) (H s282 a6)
lemma s288:SF eS 4063 10:=sSp (I (F (E qL0))) s286 q287
lemma s289:SF aM 4063 6:=a3 (O (G (G qV3))) s169
set_option maxHeartbeats 0 in
lemma s290:SF bW 4063 12:=pS (F (G qI5)) (N (G (G qA4))) (H s208 (H s235 (H s231 (H s241 (H s263 (H s280 (H s288 (H s225 (H s289 a6)))))))))
lemma s291:SF fx 4063 8:=a3 (N (G (G qV3))) s237
lemma s292:SF ed 4063 8:=a3 (O (E (G qV3))) s237
lemma s293:SF eJ 4063 6:=a3 (N (E (G qV3))) s168
lemma s294:SF et 4063 6:=a3 (O (I (G qV3))) s168
lemma s295:SF ds 4063 3:=a3 (N (I (G qV3))) s174
lemma s296:SF en 4063 3:=a3 (O (F (G qV3))) s174
lemma s297:SF fu 4063 3:=a3 (N (F (G qV3))) s174
set_option maxHeartbeats 0 in
lemma s298:SF cP 4063 5:=pS (G (E qI5)) (O (E (G qA4))) a6
set_option maxHeartbeats 0 in
lemma s299:SF 65514495808 4063 10:=pS (E (E qI5)) (N (E (G qA4))) (H s293 (H s294 (H s168 (H s206 (H s295 (H s296 (H s297 (H s207 (H s210 (H s298 a6))))))))))
abbrev L300:W (ℕ×ℕ):=[(cD,11),(cK,11),(cI,12),(di,12),(bW,13),(cH,9),(fx,9),(b3,9),(cX,9),(ed,9),(dl,9),(bX,10),(65514495808,11)]
def I300:W J:=[⟨4032,0x7fffe000000000000000fff,f9,0x7fffe000000000000000870,ga,gb,0x40040000000000,0,0x40040000000000,0x1041001001041041041⟩,⟨258048,gc,ge,gf,gg,gh,0x1001000040040000,0,0x1001000040040000,0x1040040041001001041⟩,⟨aD,gi,gj,gk,gl,gm,0x1000040000041,0,0x1000040000041,0x1041040041001041000⟩,⟨aC,gn,gp,gq,gr,gt,0x1041000001000000000,0,0x1041000001000000000,0x41040041041041⟩,⟨1090785344,gu,gv,gw,gx,gy,0x40001040000040,0,0x40001040000040,0x1041001040001041001⟩,⟨2181570688,gz,gA,gB,gC,gD,0x1000001000000001000,0,0x1000001000000001000,0x41040041041040041⟩,⟨4363141376,gE,gF,gG,gH,gI,0x40041000000041,0,0x40041000000041,0x1041001000041041000⟩,⟨8726282752,gJ,gK,gL,gM,gN,0x1000000040040000,0,0x1000000040040000,0x1040041041001001041⟩,⟨17452565504,gO,gP,gQ,gR,gS,0x40000040001000000,0,0x40000040001000000,0x1001041001040041041⟩,⟨34905131008,gT,gU,gV,gW,gX,0x41041041000001001,0,0x41041041000001001,0x1000000000041040040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI300:I300=l5 aA dx L300 (B 4063):=by rfl
abbrev f300 (k:ℕ) (q:aa×g7):aa:=!l8 aA dx dX cS fg k q.1 q.2.ls q.2.pz q.2.ws
abbrev r300:W g7:=u4 cS fg 0x239259659659618a28e3 14 [aQ,aH,aZ,aI,aK,aG,aC,aD,258048,4032] aA I300
lemma c300:d8 aA dx dX cS fg 0x239259659659618a28e3 14 L300=AC:=b4 (G (E qI0)) (by decide +kernel)
abbrev o300k:W (aa×g7):=(r300).flatMap (fun s=>t6 aA cS fg 13 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_0:((o300k).take 1).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_1:(((o300k).drop 1).take 1).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_2:(((o300k).drop 2).take 2).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_3:(((o300k).drop 4).take 3).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_4:(((o300k).drop 7).take 7).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_5:(((o300k).drop 14).take 1).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s_d6:((o300k).drop 15).all (f300 13)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300s:(o300k).all (f300 13)=AC:=U1 o300s_0 (C8 o300s_1 (C8 o300s_2 (C8 o300s_3 (C8 o300s_4 (C8 o300s_5 o300s_d6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o300:(r300).all (fun s=>!l8 aA dx dX cS fg 14 AC s.ls s.pz s.ws)=AC:=N7 aA dx dX cS fg 11 r300 (by decide +kernel) o300s
lemma q300:RF aA 4063 14 [aQ,aH,aZ,aI,aK,aG,aC,aD,258048,4032]:=pRL hI300 c300 (H s182 (H s183 (H s214 (H s234 (H s290 (H s223 (H s291 (H s237 (H s204 (H s292 (H s221 (H s282 (H s299 a6))))))))))))) o300
lemma q301:RF aA 4063 14 [aH,aZ,aI,aK,aG,aC,aD,258048,4032]:=rSp (I (F (E qL0))) s157 q300
lemma q302:RF aA 4063 14 [aZ,aI,aK,aG,aC,aD,258048,4032]:=rSp (E (E (E qL0))) s141 q301
lemma q303:RF aA 4063 14 [aI,aK,aG,aC,aD,258048,4032]:=rSp (I (E (E qL0))) s119 q302
lemma q304:RF aA 4063 14 [aK,aG,aC,aD,258048,4032]:=rSp (E (F (E qL0))) s96 q303
lemma q305:RF aA 4063 14 [aG,aC,aD,258048,4032]:=rSp (F (E (E qL0))) s75 q304
lemma q306:RF aA 4063 14 [aC,aD,258048,4032]:=rSp (G (I (E qL0))) s49 q305
lemma q307:RF aA 4063 14 [aD,258048,4032]:=rSp (G (I (I qL0))) s29 q306
lemma q308:RF aA 4063 14 [258048,4032]:=rSp (E (I (I qL0))) s24 q307
lemma q309:RF aA 4063 14 [4032]:=rSp (I (I (I qL0))) s19 q308
lemma q310:RF aA 4063 14 []:=rSp (F (I (I qL0))) s14 q309
lemma s311 : SF aA 4063 14 :=i6 q310
lemma s312:SF dr 3965 7:=a3 (O (G (E qV3))) s35
lemma s313:SF eD 3965 7:=a3 (N (G (E qV3))) s35
lemma s314:SF bT 3965 7:=a3 (O (E (E qV3))) s36
set_option maxHeartbeats 0 in
lemma s315:SF bE 3965 10:=pS (F (G qI2)) (O (G (I qA1))) (H s312 (H s313 (H s314 a6)))
lemma s316:SF 12320768 3455 11:=a3 (N (E (E qV3))) s215
set_option maxHeartbeats 0 in
lemma s317:SF cE 3455 11:=pS (I (E qI5)) (O (I (G qA4))) (H s316 a6)
set_option maxHeartbeats 0 in
lemma s318:SF ej 3455 11:=pS (F (E qI5)) (N (I (G qA4))) (H s317 a6)
set_option maxHeartbeats 0 in
lemma s319:SF bO 3453 11:=pS (E (E qI2)) (O (F (G qA4))) (H (sM 3453 (G (F (I qL0))) s318) a6)
set_option maxHeartbeats 0 in
lemma q320:RF bO 3965 11 [aZ]:=pR (E (E qI2)) (N (F (G qA4))) (H s315 a6)
lemma s321:SF bO 3965 11:=sSp (E (F (I qL0))) s319 q320
lemma s322:SF bA 2045 10:=a3 (O (I (E qV3))) s86
lemma s323:SF 12320768 1983 11:=a3 (N (I (E qV3))) s215
set_option maxHeartbeats 0 in
lemma s324:SF cE 1983 11:=pS (I (E qI5)) (O (I (G qA4))) (H s323 a6)
set_option maxHeartbeats 0 in
lemma s325:SF ej 1983 11:=pS (F (E qI5)) (N (I (G qA4))) (H s324 a6)
set_option maxHeartbeats 0 in
lemma s326:SF bO 1981 11:=pS (E (E qI2)) (O (F (G qA4))) (H (sM 1981 (I (F (I qL0))) s325) a6)
set_option maxHeartbeats 0 in
lemma q327:RF bO 2045 11 [aG]:=pR (E (E qI2)) (O (G (E qA4))) (H s322 a6)
lemma s328:SF bO 2045 11:=sSp (F (F (I qL0))) s326 q327
lemma s329:SF 766774080 4093 8:=a3 (O (F (E qV3))) s204
lemma s330:SF c8 4093 8:=a3 (N (F (E qV3))) s204
lemma s331:SF 630458688 4093 6:=a3 (O (G (I qV3))) s168
lemma s332:SF cM 4093 3:=a3 (N (G (I qV3))) s174
lemma s333:SF cA 4093 3:=a3 (O (E (I qV3))) s174
lemma s334:SF dU 4093 3:=a3 (N (E (I qV3))) s174
set_option maxHeartbeats 0 in
lemma s335:SF bE 4093 9:=pS (F (G qI2)) (N (G (E qA4))) (H s331 (H s332 (H s333 (H s334 a6))))
lemma s336:SF bA 4093 9:=a3 (O (I (I qV3))) s231
lemma s337:SF 221512512 4093 6:=a3 (N (I (I qV3))) s168
lemma s338:SF cP 4093 6:=a3 (O (F (I qV3))) s168
lemma s339:SF eu 4093 3:=a3 (N (F (I qV3))) s174
lemma s340:SF ds 4093 3:=a3 (O (G (F qV3))) s174
lemma s341:SF 3146496 4093 3:=a3 (N (G (F qV3))) s174
set_option maxHeartbeats 0 in
lemma q342:RF bO 4093 11 [aQ,aK]:=pR (E (E qI2)) (O (E (E qA4))) (H s329 (H s330 (H s335 (H s336 (H s337 (H s338 (H s339 (H s334 (H s340 (H s332 (H s333 (H s341 a6))))))))))))
lemma q343:RF bO 4093 11 [aK]:=rSp (G (G (F qL0))) s328 q342
lemma s344:SF bO 4093 11:=sSp (E (G (F qL0))) s321 q343
lemma s345:SF 31146116928 3069 8:=a3 (O (E (F qV3))) s57
set_option maxHeartbeats 0 in
lemma s346:SF fl 3069 8:=pS (G (I qI5)) (N (E (E qA4))) a6
lemma s347:SF ev 3069 6:=a3 (N (E (F qV3))) s58
lemma s348:SF de 3069 6:=a3 (O (I (F qV3))) s65
set_option maxHeartbeats 0 in
lemma s349:SF dl 3069 7:=pS (E (I qI5)) (O (I (E qA4))) a6
lemma s350:SF aB 3069 3:=a3 (N (I (F qV3))) s52
lemma s351:SF du 3069 3:=a3 (O (F (F qV3))) s52
set_option maxHeartbeats 0 in
lemma s352:SF bG 3069 10:=pS (I (I qI5)) (N (I (E qA4))) (H s345 (H s346 (H s347 (H s348 (H s349 (H s350 (H s351 a6)))))))
lemma s353:SF aD 1023 11:=a3 (N (F (F qV3))) (sW 2815 (I (G (F qL0))) (F (G (F qL0))) s89)
set_option maxHeartbeats 0 in
lemma s354:SF cT 1023 11:=pS (I (I qI0)) (O (F (E qA4))) (H s353 a6)
set_option maxHeartbeats 0 in
lemma s355:SF d7 1021 11:=pS (F (I qI5)) (N (F (E qA4))) (H (sM 1021 (G (E (F qL0))) s354) a6)
set_option maxHeartbeats 0 in
lemma q356:RF d7 3069 11 [aQ]:=pR (F (I qI5)) (O (G (I qA4))) (H s352 a6)
lemma s357:SF d7 3069 11:=sSp (E (E (F qL0))) s355 q356
lemma s358:SF 1056968640 3053 12:=a3 (O (G (G qV4))) (sW 4055 (I (E (F qL0))) (F (E (F qL0))) s21)
set_option maxHeartbeats 0 in
lemma s359:SF dE 3053 12:=pS (I (G qI0)) (N (G (I qA4))) (H s358 a6)
set_option maxHeartbeats 0 in
lemma s360:SF aL 3053 12:=pS (F (G qI0)) (O (E (I qA4))) (H s359 a6)
set_option maxHeartbeats 0 in
lemma q361:RF aL 3069 12 [aC]:=pR (F (G qI0)) (N (E (I qA4))) (H s357 a6)
lemma s362:SF aL 3069 12:=sSp (G (I (F qL0))) s360 q361
set_option maxHeartbeats 0 in
lemma q363:RF aL 4093 12 [aH]:=pR (F (G qI0)) (O (I (I qA4))) (H s344 a6)
lemma s364:SF aL 4093 12:=sSp (E (I (F qL0))) s362 q363
set_option maxHeartbeats 0 in
lemma s365:SF 257920 4089 13:=pS (G (F qI5)) (N (I (I qA4))) a6
set_option maxHeartbeats 0 in
lemma s366:SF 262080 4089 13:=pS (E (F qI5)) (O (F (I qA4))) (H s365 a6)
set_option maxHeartbeats 0 in
lemma s367:SF 67645996992 4089 13:=pS (I (F qI5)) (N (F (I qA4))) (H s366 a6)
set_option maxHeartbeats 0 in
lemma s368:SF 68702961600 4089 13:=pS (F (F qI5)) (O (G (F qA4))) (H s367 a6)
set_option maxHeartbeats 0 in
lemma s369:SF aA 4089 13:=pS (G (E qI0)) (N (G (F qA4))) (H s368 a6)
set_option maxHeartbeats 0 in
lemma q370:RF aA 4093 13 [258048]:=pR (G (E qI0)) (O (E (F qA4))) (H s364 a6)
lemma s371:SF aA 4093 13:=sSp (I (I (F qL0))) s369 q370
set_option maxHeartbeats 0 in
lemma s372:SF dz 3963 7:=pS (G (E qI1)) (N (E (F qA0))) a6
lemma s373:SF 2662400 3963 3:=a3 (N (G (G qV4))) s52
lemma s374:SF ef 3963 4:=a3 (O (E (G qV4))) s53
set_option maxHeartbeats 0 in
lemma s375:SF bM 3963 9:=pS (G (G qI6)) (N (E (F qA4))) (H s372 (H s373 (H s374 a6)))
set_option maxHeartbeats 0 in
lemma s376:SF eT 3947 10:=pS (E (G qI6)) (O (I (F qA4))) a6
set_option maxHeartbeats 0 in
lemma s377:SF cY 3947 10:=pS (I (G qI6)) (N (I (F qA4))) (H s376 a6)
set_option maxHeartbeats 0 in
lemma s378:SF bJ 3947 10:=pS (F (G qI4)) (O (F (F qA4))) (H s377 a6)
set_option maxHeartbeats 0 in
lemma q379:RF bJ 3963 10 [aC]:=pR (F (G qI4)) (N (F (F qA4))) (H s375 a6)
lemma s380:SF bJ 3963 10:=sSp (F (I (F qL0))) s378 q379
set_option maxHeartbeats 0 in
lemma s381:SF 62400 3961 11:=pS (F (G qI6)) (O (G (G qA5))) a6
set_option maxHeartbeats 0 in
lemma s382:SF fm 3961 11:=pS (G (E qI6)) (N (G (G qA5))) (H s381 a6)
set_option maxHeartbeats 0 in
lemma s383:SF dm 3961 11:=pS (E (E qI6)) (O (E (G qA5))) (H s382 a6)
set_option maxHeartbeats 0 in
lemma s384:SF aV 3961 11:=pS (I (E qI6)) (N (E (G qA5))) (H s383 a6)
set_option maxHeartbeats 0 in
lemma q385:RF aV 3963 11 [4032]:=pR (I (E qI6)) (O (I (G qA5))) (H s380 a6)
lemma s386:SF aV 3963 11:=sSp (G (F (F qL0))) s384 q385
set_option maxHeartbeats 0 in
lemma s387:SF ek 3835 8:=pS (F (E qI6)) (N (I (G qA5))) a6
lemma s388:SF ff 3835 6:=a3 (N (E (G qV4))) s65
set_option maxHeartbeats 0 in
lemma s389:SF bM 3835 8:=pS (G (G qI6)) (O (F (G qA5))) (H s388 a6)
lemma s390:SF 3461952 3835 6:=a3 (O (I (G qV4))) s58
lemma s391:SF es 3835 6:=a3 (N (I (G qV4))) s58
set_option maxHeartbeats 0 in
lemma s392:SF bX 3835 10:=pS (G (G qI5)) (N (F (G qA5))) (H s387 (H s389 (H s390 (H s391 a6))))
lemma s393:SF eT 3819 11:=a3 (O (F (G qV4))) s381
set_option maxHeartbeats 0 in
lemma s394:SF cY 3819 11:=pS (I (G qI6)) (O (G (E qA5))) (H s393 a6)
set_option maxHeartbeats 0 in
lemma s395:SF bJ 3819 11:=pS (F (G qI4)) (N (G (E qA5))) (H s394 a6)
set_option maxHeartbeats 0 in
lemma s396:SF aV 3819 11:=pS (I (E qI6)) (O (E (E qA5))) (H s395 a6)
set_option maxHeartbeats 0 in
lemma q397:RF aV 3835 11 [aC]:=pR (I (E qI6)) (N (E (E qA5))) (H s392 a6)
lemma s398:SF aV 3835 11:=sSp (E (F (F qL0))) s396 q397
lemma s399:SF b3 4027 9:=a3 (N (F (G qV4))) s375
set_option maxHeartbeats 0 in
lemma s400:SF 16357785600 3775 10:=pS (G (I qI6)) (O (I (E qA5))) a6
set_option maxHeartbeats 0 in
lemma s401:SF eU 3775 10:=pS (E (I qI6)) (N (I (E qA5))) (H s400 a6)
set_option maxHeartbeats 0 in
lemma s402:SF bJ 3771 10:=pS (F (G qI4)) (O (F (E qA5))) (H (sM 3771 (I (F (F qL0))) s401) a6)
set_option maxHeartbeats 0 in
lemma q403:RF bJ 4027 10 [aI]:=pR (F (G qI4)) (N (F (E qA5))) (H s399 a6)
lemma s404:SF bJ 4027 10:=sSp (F (F (F qL0))) s402 q403
lemma s405:SF fm 4025 11:=a3 (O (G (E qV4))) s394
set_option maxHeartbeats 0 in
lemma s406:SF dm 4025 11:=pS (E (E qI6)) (O (E (G qA5))) (H s405 a6)
set_option maxHeartbeats 0 in
lemma s407:SF aV 4025 11:=pS (I (E qI6)) (N (E (G qA5))) (H s406 a6)
set_option maxHeartbeats 0 in
lemma q408:RF aV 4027 11 [4032]:=pR (I (E qI6)) (O (I (G qA5))) (H s404 a6)
lemma s409:SF aV 4027 11:=sSp (G (G (G qL1))) s407 q408
lemma s410:SF ff 4091 6:=a3 (N (G (E qV4))) s169
lemma s411:SF dq 4091 6:=a3 (O (E (E qV4))) s169
lemma s412:SF 2662400 4091 3:=a3 (N (E (E qV4))) s174
set_option maxHeartbeats 0 in
lemma s413:SF bM 4091 8:=pS (G (G qI6)) (O (G (I qA5))) (H s410 (H s411 (H s412 a6)))
set_option maxHeartbeats 0 in
lemma s414:SF cO 4091 7:=pS (G (F qI3)) (N (G (I qA5))) a6
lemma s415:SF dT 4091 3:=a3 (O (I (E qV4))) s174
lemma s416:SF dv 4091 3:=a3 (N (I (E qV4))) s174
set_option maxHeartbeats 0 in
lemma s417:SF dJ 4091 9:=pS (I (E qI3)) (O (E (I qA5))) (H s410 (H s414 (H s415 (H s416 a6))))
set_option maxHeartbeats 0 in
lemma s418:SF fo 4091 7:=pS (I (I qI6)) (N (E (I qA5))) a6
lemma s419:SF bI 3963 4:=a3 (O (F (E qV4))) s56
set_option maxHeartbeats 0 in
lemma q420:RF bI 4091 4 [aK]:=pR (F (E qI1)) (O (I (I qA5))) (H s416 a6)
lemma s421:SF bI 4091 4:=sSp (E (G (G qL1))) s419 q420
lemma s422:SF ef 4091 4:=a3 (N (F (E qV4))) s421
set_option maxHeartbeats 0 in
lemma s423:SF dm 4091 9:=pS (E (E qI6)) (N (I (I qA5))) (H s418 (H s414 (H s421 (H s422 a6))))
lemma s424:SF ek 4091 7:=a3 (O (G (I qV4))) s418
lemma s425:SF 3194880 4091 3:=a3 (N (G (I qV4))) s174
set_option maxHeartbeats 0 in
lemma s426:SF eV 4091 8:=pS (F (I qI6)) (O (F (I qA5))) (H s425 a6)
lemma s427:SF 2928640 4091 4:=a3 (O (E (I qV4))) s421
set_option maxHeartbeats 0 in
lemma s428:SF 117469632 4091 5:=pS (G (F qI6)) (N (F (I qA5))) a6
set_option maxHeartbeats 0 in
lemma q429:RF aV 4091 11 [aG,aI,aK]:=pR (I (E qI6)) (O (G (F qA5))) (H s413 (H s417 (H s423 (H s411 (H s424 (H s426 (H s415 (H s412 (H s425 (H s427 (H s428 a6)))))))))))
lemma q430:RF aV 4091 11 [aI,aK]:=rSp (I (G (G qL1))) s409 q429
lemma q431:RF aV 4091 11 [aK]:=rSp (F (G (G qL1))) s398 q430
lemma s432:SF aV 4091 11:=sSp (E (G (G qL1))) s386 q431
lemma s433:SF 41439881600 2043 8:=a3 (N (E (I qV4))) s387
lemma s434:SF aM 2043 6:=a3 (O (I (I qV4))) s104
lemma s435:SF cV 2043 6:=a3 (N (I (I qV4))) s65
set_option maxHeartbeats 0 in
lemma s436:SF dZ 2043 9:=pS (G (F qI1)) (N (G (F qA5))) (H s434 (H s435 a6))
lemma s437:SF 749914880 2043 7:=a3 (O (F (I qV4))) s349
lemma s438:SF ew 2043 3:=a3 (N (F (I qV4))) s52
set_option maxHeartbeats 0 in
lemma s439:SF dL 2043 11:=pS (E (F qI6)) (O (E (F qA5))) (H s433 (H s436 (H s435 (H s437 (H s438 a6)))))
set_option maxHeartbeats 0 in
lemma s440:SF fI 1951 11:=pS (I (F qI6)) (N (E (F qA5))) a6
lemma s441:SF 50465865728 1823 11:=a3 (O (G (F qV4))) s215
lemma s442:SF cE 1815 12:=a3 (N (G (F qV4))) (sW 4055 (I (E (F qL0))) (F (E (F qL0))) s20)
set_option maxHeartbeats 0 in
lemma q443:RF cE 1823 12 [aD]:=pR (I (E qI5)) (O (I (F qA5))) (H s441 a6)
lemma s444:SF cE 1823 12:=sSp (I (G (I qL0))) s442 q443
set_option maxHeartbeats 0 in
lemma q445:RF cE 1951 12 [aK]:=pR (I (E qI5)) (N (I (F qA5))) (H s440 a6)
lemma s446:SF cE 1951 12:=sSp (F (G (I qL0))) s444 q445
set_option maxHeartbeats 0 in
lemma q447:RF cE 1983 12 [aT]:=pR (I (E qI5)) (O (F (F qA5))) (H s323 a6)
lemma s448:SF cE 1983 12:=sSp (G (E (G qL1))) s446 q447
set_option maxHeartbeats 0 in
lemma s449:SF ej 1983 12:=pS (F (E qI5)) (N (F (F qA5))) (H s448 a6)
set_option maxHeartbeats 0 in
lemma s450:SF bY 1979 12:=pS (I (F qI1)) (O (G (G qA6))) (H (sM 1979 (E (E (G qL1))) s449) a6)
set_option maxHeartbeats 0 in
lemma s451:SF bW 1979 12:=pS (F (G qI5)) (N (G (G qA6))) (H s450 a6)
set_option maxHeartbeats 0 in
lemma q452:RF bW 2043 12 [aG]:=pR (F (G qI5)) (O (E (G qA6))) (H s439 a6)
lemma s453:SF bW 2043 12:=sSp (I (E (G qL1))) s451 q452
set_option maxHeartbeats 0 in
lemma q454:RF bW 4091 12 [aQ]:=pR (F (G qI5)) (N (E (G qA6))) (H s432 a6)
lemma s455:SF bW 4091 12:=sSp (F (E (G qL1))) s453 q454
lemma s456:SF eb 3067 9:=a3 (O (E (F qV4))) s375
lemma s457:SF ez 1023 10:=a3 (N (E (F qV4))) (sW 1983 (G (I (G qL1))) (E (I (G qL1))) s324)
set_option maxHeartbeats 0 in
lemma s458:SF ea 1019 10:=pS (F (F qI6)) (O (I (G qA6))) (H (sM 1019 (I (I (G qL1))) s457) a6)
set_option maxHeartbeats 0 in
lemma q459:RF ea 3067 10 [aQ]:=pR (F (F qI6)) (N (I (G qA6))) (H s456 a6)
lemma s460:SF ea 3067 10:=sSp (F (I (G qL1))) s458 q459
set_option maxHeartbeats 0 in
lemma s461:SF eW 3065 11:=pS (G (G qI7)) (O (F (G qA6))) (H (sW 3065 (G (F (G qL1))) (F (G (F qL0))) s365) a6)
set_option maxHeartbeats 0 in
lemma s462:SF dn 3065 11:=pS (E (G qI7)) (N (F (G qA6))) (H s461 a6)
set_option maxHeartbeats 0 in
lemma q463:RF dn 3067 11 [4032]:=pR (E (G qI7)) (O (G (E qA6))) (H s460 a6)
lemma s464:SF dn 3067 11:=sSp (E (F (G qL1))) s462 q463
lemma s465:SF 4032 3007 12:=a3 (O (I (F qV4))) (sW 2911 (I (F (G qL1))) (F (F (G qL1))) s68)
set_option maxHeartbeats 0 in
lemma s466:SF dW 3007 12:=pS (E (G qI0)) (N (G (E qA6))) (H s465 a6)
set_option maxHeartbeats 0 in
lemma s467:SF d7 3007 12:=pS (F (I qI5)) (O (E (E qA6))) (H s466 a6)
set_option maxHeartbeats 0 in
lemma s468:SF eX 3003 12:=pS (I (G qI7)) (N (E (E qA6))) (H (sM 3003 (G (G (E qL1))) s467) a6)
set_option maxHeartbeats 0 in
lemma q469:RF eX 3067 12 [aG]:=pR (I (G qI7)) (O (I (E qA6))) (H s464 a6)
lemma s470:SF eX 3067 12:=sSp (E (G (E qL1))) s468 q469
lemma s471:SF eK 3051 13:=a3 (N (I (F qV4))) s365
set_option maxHeartbeats 0 in
lemma s472:SF 1057222656 3051 13:=pS (F (G qI7)) (N (I (E qA6))) (H s471 a6)
set_option maxHeartbeats 0 in
lemma s473:SF eL 3051 13:=pS (F (E qI0)) (O (F (E qA6))) (H s472 a6)
set_option maxHeartbeats 0 in
lemma s474:SF aW 3051 13:=pS (G (I qI0)) (N (F (E qA6))) (H s473 a6)
set_option maxHeartbeats 0 in
lemma s475:SF aA 3051 13:=pS (G (E qI0)) (O (G (I qA6))) (H s474 a6)
set_option maxHeartbeats 0 in
lemma q476:RF aA 3067 13 [aC]:=pR (G (E qI0)) (N (G (I qA6))) (H s470 a6)
lemma s477:SF aA 3067 13:=sSp (I (G (E qL1))) s475 q476
set_option maxHeartbeats 0 in
lemma q478:RF aA 4091 13 [aH]:=pR (G (E qI0)) (O (E (I qA6))) (H s455 a6)
lemma s479:SF aA 4091 13:=sSp (F (G (E qL1))) s477 q478
lemma s480:SF bM 4023 9:=a3 (O (F (F qV4))) s54
set_option maxHeartbeats 0 in
lemma s481:SF 3933120 4021 10:=pS (G (E qI7)) (N (E (I qA6))) a6
set_option maxHeartbeats 0 in
lemma s482:SF c8 4021 10:=pS (E (E qI7)) (O (I (I qA6))) (H s481 a6)
set_option maxHeartbeats 0 in
lemma s483:SF bX 4021 10:=pS (G (G qI5)) (N (I (I qA6))) (H s482 a6)
set_option maxHeartbeats 0 in
lemma q484:RF bX 4023 10 [4032]:=pR (G (G qI5)) (O (F (I qA6))) (H s480 a6)
lemma s485:SF bX 4023 10:=sSp (G (E (E qL1))) s483 q484
lemma s486:SF 1984 3007 11:=a3 (N (F (F qV4))) s215
set_option maxHeartbeats 0 in
lemma s487:SF eY 3007 11:=pS (I (E qI7)) (N (F (I qA6))) (H s486 a6)
set_option maxHeartbeats 0 in
lemma s488:SF bG 2999 11:=pS (I (I qI5)) (O (G (F qA6))) (H (sM 2999 (E (E (E qL1))) s487) a6)
set_option maxHeartbeats 0 in
lemma s489:SF aJ 2999 11:=pS (F (E qI7)) (N (G (F qA6))) (H s488 a6)
set_option maxHeartbeats 0 in
lemma q490:RF aJ 4023 11 [aH]:=pR (F (E qI7)) (O (E (F qA6))) (H s485 a6)
lemma s491:SF aJ 4023 11:=sSp (I (E (E qL1))) s489 q490
lemma s492:SF bG 3831 10:=a3 (O (G (G qV5))) s190
set_option maxHeartbeats 0 in
lemma s493:SF 7987200 3827 11:=pS (G (I qI7)) (N (E (F qA6))) a6
set_option maxHeartbeats 0 in
lemma s494:SF 8253440 3827 11:=pS (E (I qI7)) (O (I (F qA6))) (H s493 a6)
set_option maxHeartbeats 0 in
lemma s495:SF dM 3827 11:=pS (I (I qI7)) (N (I (F qA6))) (H s494 a6)
set_option maxHeartbeats 0 in
lemma s496:SF aJ 3827 11:=pS (F (E qI7)) (O (F (F qA6))) (H s495 a6)
set_option maxHeartbeats 0 in
lemma q497:RF aJ 3831 11 [258048]:=pR (F (E qI7)) (N (F (F qA6))) (H s492 a6)
lemma s498:SF aJ 3831 11:=sSp (F (E (E qL1))) s496 q497
lemma s499:SF fx 3063 9:=a3 (N (G (G qV5))) s375
set_option maxHeartbeats 0 in
lemma s500:SF 32220119040 2807 10:=pS (F (I qI7)) (O (G (G qA7))) a6
set_option maxHeartbeats 0 in
lemma s501:SF eb 2807 10:=pS (G (F qI7)) (N (G (G qA7))) (H s500 a6)
set_option maxHeartbeats 0 in
lemma s502:SF da 2807 10:=pS (E (F qI7)) (O (E (G qA7))) (H s501 a6)
set_option maxHeartbeats 0 in
lemma q503:RF da 3063 10 [aI]:=pR (E (F qI7)) (N (E (G qA7))) (H s499 a6)
lemma s504:SF da 3063 10:=sSp (G (I (E qL1))) s502 q503
set_option maxHeartbeats 0 in
lemma q505:RF aJ 3063 11 [aG]:=pR (F (E qI7)) (O (I (G qA7))) (H s504 a6)
lemma s506:SF aJ 3063 11:=sSp (E (I (E qL1))) s489 q505
lemma s507:SF bG 3959 10:=a3 (O (E (G qV5))) s190
set_option maxHeartbeats 0 in
lemma s508:SF 7987200 3955 11:=pS (G (I qI7)) (N (E (F qA6))) a6
set_option maxHeartbeats 0 in
lemma s509:SF 8253440 3955 11:=pS (E (I qI7)) (O (I (F qA6))) (H s508 a6)
set_option maxHeartbeats 0 in
lemma s510:SF dM 3955 11:=pS (I (I qI7)) (N (I (F qA6))) (H s509 a6)
set_option maxHeartbeats 0 in
lemma s511:SF aJ 3955 11:=pS (F (E qI7)) (O (F (F qA6))) (H s510 a6)
set_option maxHeartbeats 0 in
lemma q512:RF aJ 3959 11 [258048]:=pR (F (E qI7)) (N (F (F qA6))) (H s507 a6)
lemma s513:SF aJ 3959 11:=sSp (I (I (E qL1))) s511 q512
lemma s514:SF 3461952 4087 6:=a3 (N (E (G qV5))) s169
set_option maxHeartbeats 0 in
lemma s515:SF ec 4087 7:=pS (I (F qI7)) (N (I (G qA7))) a6
set_option maxHeartbeats 0 in
lemma s516:SF 7722816 3063 7:=pS (F (F qI7)) (O (F (G qA7))) a6
set_option maxHeartbeats 0 in
lemma q517:RF 7722816 4087 7 [aH]:=pR (F (F qI7)) (N (F (G qA7))) (H s514 a6)
lemma s518:SF 7722816 4087 7:=sSp (F (I (E qL1))) s516 q517
lemma s519:SF cM 4087 3:=a3 (O (I (G qV5))) s174
lemma s520:SF 3146496 4087 3:=a3 (N (I (G qV5))) s174
lemma s521:SF 3194880 4087 3:=a3 (O (F (G qV5))) s174
lemma s522:SF 5506368 4087 4:=a3 (N (F (G qV5))) s421
lemma s523:SF 7341824 4087 4:=a3 (O (G (E qV5))) s421
lemma s524:SF 3461120 4087 4:=a3 (N (G (E qV5))) s421
set_option maxHeartbeats 0 in
lemma s525:SF 31146235712 4087 9:=pS (G (G qI8)) (O (G (E qA7))) (H s514 (H s515 (H s518 (H s519 (H s520 (H s521 (H s522 (H s523 (H s524 a6)))))))))
lemma s526:SF aP 4087 3:=a3 (O (E (E qV5))) s174
lemma s527:SF df 4087 3:=a3 (N (E (E qV5))) s174
lemma s528:SF 2662400 4087 3:=a3 (O (I (E qV5))) s174
lemma s529:SF 2928640 4087 4:=a3 (N (I (E qV5))) s421
set_option maxHeartbeats 0 in
lemma s530:SF eZ 4087 9:=pS (E (G qI8)) (N (G (E qA7))) (H s515 (H s526 (H s527 (H s528 (H s529 a6)))))
lemma s531:SF bQ 4087 6:=a3 (O (F (E qV5))) s168
set_option maxHeartbeats 0 in
lemma s532:SF dN 4087 7:=pS (I (G qI8)) (O (E (E qA7))) a6
lemma s533:SF 7989120 3063 7:=a3 (N (F (E qV5))) s515
set_option maxHeartbeats 0 in
lemma q534:RF 7989120 4087 7 [aH]:=pR (F (G qI8)) (N (E (E qA7))) (H s531 a6)
lemma s535:SF 7989120 4087 7:=sSp (F (I (E qL1))) s533 q534
set_option maxHeartbeats 0 in
lemma s536:SF da 4087 9:=pS (E (F qI7)) (O (I (E qA7))) (H s531 (H s532 (H s535 (H s528 (H s527 a6)))))
set_option maxHeartbeats 0 in
lemma s537:SF bX 4087 9:=pS (G (G qI5)) (N (I (E qA7))) (H s531 (H s514 (H s519 (H s526 a6))))
lemma s538:SF 27924103168 4087 4:=a3 (O (G (I qV5))) s421
set_option maxHeartbeats 0 in
lemma q539:RF aJ 4087 11 [aK,aH,aI,aG]:=pR (F (E qI7)) (O (F (E qA7))) (H s525 (H s530 (H s536 (H s537 (H s531 (H s532 (H s527 (H s521 (H s528 (H s519 (H s526 (H s520 (H s538 a6)))))))))))))
lemma q540:RF aJ 4087 11 [aH,aI,aG]:=rSp (G (F (E qL1))) s513 q539
lemma q541:RF aJ 4087 11 [aI,aG]:=rSp (F (I (E qL1))) s506 q540
lemma q542:RF aJ 4087 11 [aG]:=rSp (E (F (E qL1))) s498 q541
lemma s543:SF aJ 4087 11:=sSp (I (F (E qL1))) s491 q542
set_option maxHeartbeats 0 in
lemma s544:SF 511180800 4071 11:=pS (G (E qI8)) (N (F (E qA7))) a6
set_option maxHeartbeats 0 in
lemma s545:SF 494141440 4007 11:=pS (E (E qI8)) (O (G (I qA7))) a6
lemma s546:SF 460062720 3879 11:=a3 (N (G (I qV5))) s545
set_option maxHeartbeats 0 in
lemma s547:SF 391905280 3623 11:=pS (I (E qI8)) (N (G (I qA7))) a6
lemma s548:SF 255590400 3111 11:=a3 (O (E (I qV5))) s440
set_option maxHeartbeats 0 in
lemma s549:SF b5 2087 12:=pS (F (E qI8)) (O (E (I qA7))) a6
set_option maxHeartbeats 0 in
lemma q550:RF b5 3111 12 [aH]:=pR (F (E qI8)) (N (E (I qA7))) (H s548 a6)
lemma s551:SF b5 3111 12:=sSp (F (F (E qL1))) s549 q550
set_option maxHeartbeats 0 in
lemma q552:RF b5 3623 12 [aZ]:=pR (F (E qI8)) (O (I (I qA7))) (H s547 a6)
lemma s553:SF b5 3623 12:=sSp (G (G (I qL1))) s551 q552
set_option maxHeartbeats 0 in
lemma q554:RF b5 3879 12 [aI]:=pR (F (E qI8)) (N (I (I qA7))) (H s546 a6)
lemma s555:SF b5 3879 12:=sSp (E (G (I qL1))) s553 q554
set_option maxHeartbeats 0 in
lemma q556:RF b5 4007 12 [aK]:=pR (F (E qI8)) (O (F (I qA7))) (H s545 a6)
lemma s557:SF b5 4007 12:=sSp (I (G (I qL1))) s555 q556
set_option maxHeartbeats 0 in
lemma q558:RF b5 4071 12 [aG]:=pR (F (E qI8)) (N (F (I qA7))) (H s544 a6)
lemma s559:SF b5 4071 12:=sSp (F (G (I qL1))) s557 q558
set_option maxHeartbeats 0 in
lemma s560:SF 33814216704 4071 12:=pS (G (I qI8)) (O (G (F qA7))) (H s559 a6)
set_option maxHeartbeats 0 in
lemma s561:SF 33814343680 4071 12:=pS (E (I qI8)) (N (G (F qA7))) (H s560 a6)
set_option maxHeartbeats 0 in
lemma s562:SF fa 4071 12:=pS (I (I qI8)) (O (E (F qA7))) (H s561 a6)
set_option maxHeartbeats 0 in
lemma q563:RF fa 4087 12 [aC]:=pR (I (I qI8)) (N (E (F qA7))) (H s543 a6)
lemma s564:SF fa 4087 12:=sSp (G (E (I qL1))) s562 q563
lemma s565:SF d4 2039 8:=a3 (N (E (I qV5))) s188
lemma s566:SF bK 2039 6:=a3 (O (I (I qV5))) s31
lemma s567:SF 749912064 2039 6:=a3 (N (I (I qV5))) s78
set_option maxHeartbeats 0 in
lemma s568:SF dZ 2039 9:=pS (G (F qI1)) (O (I (F qA7))) (H s566 (H s567 a6))
set_option maxHeartbeats 0 in
lemma s569:SF dF 2039 7:=pS (G (I qI1)) (N (I (F qA3))) a6
lemma s570:SF ew 2039 3:=a3 (O (F (I qV5))) s38
set_option maxHeartbeats 0 in
lemma s571:SF bY 2039 11:=pS (I (F qI1)) (N (I (F qA7))) (H s565 (H s568 (H s567 (H s566 (H s569 (H s570 a6))))))
lemma s572:SF aD 1015 12:=a3 (N (F (I qV5))) (sW 2815 (I (G (F qL0))) (F (F (G qL1))) s89)
set_option maxHeartbeats 0 in
lemma s573:SF cT 1015 12:=pS (I (I qI0)) (O (F (F qA7))) (H s572 a6)
set_option maxHeartbeats 0 in
lemma s574:SF bS 1015 12:=pS (F (I qI0)) (N (F (F qA7))) (H s573 a6)
set_option maxHeartbeats 0 in
lemma s575:SF aW 1015 12:=pS (G (I qI0)) (O (G (G qA8))) (H s574 a6)
set_option maxHeartbeats 0 in
lemma q576:RF aW 2039 12 [aH]:=pR (G (I qI0)) (N (G (G qA8))) (H s571 a6)
lemma s577:SF aW 2039 12:=sSp (E (E (I qL1))) s575 q576
set_option maxHeartbeats 0 in
lemma q578:RF aA 2039 13 [4032]:=pR (G (E qI0)) (O (E (G qA8))) (H s577 a6)
lemma s579:SF aA 2039 13:=sSp (F (E (I qL1))) (sM 2037 (I (E (I qL1))) s371) q578
set_option maxHeartbeats 0 in
lemma q580:RF aA 4087 13 [aQ]:=pR (G (E qI0)) (N (E (G qA8))) (H s564 a6)
lemma s581:SF aA 4087 13:=sSp (G (I (I qL1))) s579 q580
lemma s582:SF bA 3823 10:=a3 (O (G (F qV5))) s86
lemma s583:SF aE 2799 11:=a3 (N (G (F qV5))) s439
set_option maxHeartbeats 0 in
lemma q584:RF aE 3823 11 [aH]:=pR (I (F qI2)) (O (I (G qA8))) (H s582 a6)
lemma s585:SF aE 3823 11:=sSp (E (I (I qL1))) s583 q584
lemma s586:SF eK 3819 12:=a3 (O (E (F qV5))) (sW 4089 (I (I (I qL1))) (F (F (G qL1))) s365)
set_option maxHeartbeats 0 in
lemma s587:SF fb 3819 12:=pS (F (I qI8)) (N (I (G qA8))) (H s586 a6)
set_option maxHeartbeats 0 in
lemma s588:SF bU 3819 12:=pS (G (F qI8)) (O (F (G qA8))) (H s587 a6)
set_option maxHeartbeats 0 in
lemma s589:SF aO 3819 12:=pS (E (F qI8)) (N (F (G qA8))) (H s588 a6)
set_option maxHeartbeats 0 in
lemma q590:RF aO 3823 12 [258048]:=pR (E (F qI8)) (O (G (E qA8))) (H s585 a6)
lemma s591:SF aO 3823 12:=sSp (F (I (I qL1))) s589 q590
lemma s592:SF bK 2031 7:=a3 (N (E (F qV5))) s63
lemma s593:SF dI 2031 8:=a3 (O (I (F qV5))) s346
set_option maxHeartbeats 0 in
lemma s594:SF eO 2031 7:=pS (G (F qI2)) (O (I (F qA1))) a6
lemma s595:SF dw 2031 3:=a3 (N (I (F qV5))) s52
lemma s596:SF cA 2031 3:=a3 (O (F (F qV5))) s52
lemma s597:SF bV 2031 3:=a3 (N (F (F qV5))) s52
set_option maxHeartbeats 0 in
lemma s598:SF aE 2031 11:=pS (I (F qI2)) (N (G (E qA8))) (H s592 (H s593 (H s594 (H s595 (H s596 (H s597 a6))))))
lemma s599:SF eK 2027 12:=a3 (O (G (G qV6))) (sW 4089 (I (I (I qL1))) (F (F (G qL1))) s365)
set_option maxHeartbeats 0 in
lemma s600:SF fb 2027 12:=pS (F (I qI8)) (N (I (G qA8))) (H s599 a6)
set_option maxHeartbeats 0 in
lemma s601:SF bU 2027 12:=pS (G (F qI8)) (O (F (G qA8))) (H s600 a6)
set_option maxHeartbeats 0 in
lemma s602:SF aO 2027 12:=pS (E (F qI8)) (N (F (G qA8))) (H s601 a6)
set_option maxHeartbeats 0 in
lemma q603:RF aO 2031 12 [258048]:=pR (E (F qI8)) (O (G (E qA8))) (H s598 a6)
lemma s604:SF aO 2031 12:=sSp (G (F (I qL1))) s602 q603
lemma s605:SF dr 3951 7:=a3 (N (G (G qV6))) s35
lemma s606:SF cN 3951 8:=a3 (O (E (G qV6))) s188
set_option maxHeartbeats 0 in
lemma s607:SF fJ 3951 7:=pS (I (F qI8)) (O (E (E qA8))) a6
lemma s608:SF fy 3951 7:=a3 (N (E (G qV6))) s607
set_option maxHeartbeats 0 in
lemma s609:SF fp 3951 9:=pS (F (F qI8)) (N (E (E qA8))) (H s607 (H s608 a6))
lemma s610:SF bV 3951 3:=a3 (O (I (G qV6))) s38
lemma s611:SF 715825152 3951 5:=a3 (N (I (G qV6))) s298
set_option maxHeartbeats 0 in
lemma s612:SF dL 3951 11:=pS (E (F qI6)) (O (I (E qA8))) (H s605 (H s606 (H s609 (H s610 (H s611 a6)))))
lemma s613:SF 1040187392 2927 11:=a3 (O (F (G qV6))) s215
set_option maxHeartbeats 0 in
lemma q614:RF db 2927 12 [aT]:=pR (G (G qI9)) (N (I (E qA8))) (H s613 a6)
lemma s615:SF db 2927 12:=sSp (I (F (I qL1))) (sW 2895 (E (F (I qL1))) (F (E (F qL0))) s25) q614
set_option maxHeartbeats 0 in
lemma s616:SF bZ 2927 12:=pS (E (G qI9)) (O (F (E qA8))) (H s615 a6)
set_option maxHeartbeats 0 in
lemma s617:SF bU 2927 12:=pS (G (F qI8)) (N (F (E qA8))) (H s616 a6)
set_option maxHeartbeats 0 in
lemma s618:SF aO 2927 12:=pS (E (F qI8)) (N (F (G qA8))) (H s617 a6)
set_option maxHeartbeats 0 in
lemma q619:RF aO 3951 12 [aH]:=pR (E (F qI8)) (O (G (I qA8))) (H s612 a6)
lemma s620:SF aO 3951 12:=sSp (F (F (I qL1))) s618 q619
lemma s621:SF aE 3055 11:=a3 (N (F (G qV6))) s439
set_option maxHeartbeats 0 in
lemma s622:SF fb 3051 12:=pS (F (I qI8)) (N (I (G qA8))) (H (sW 3051 (G (G (F qL1))) (F (F (G qL1))) s471) a6)
set_option maxHeartbeats 0 in
lemma s623:SF bU 3051 12:=pS (G (F qI8)) (O (F (G qA8))) (H s622 a6)
set_option maxHeartbeats 0 in
lemma s624:SF aO 3051 12:=pS (E (F qI8)) (N (F (G qA8))) (H s623 a6)
set_option maxHeartbeats 0 in
lemma q625:RF aO 3055 12 [258048]:=pR (E (F qI8)) (O (G (E qA8))) (H s621 a6)
lemma s626:SF aO 3055 12:=sSp (E (G (F qL1))) s624 q625
lemma s627:SF dg 4079 6:=a3 (O (G (E qV6))) s169
lemma s628:SF bK 4079 6:=a3 (N (G (E qV6))) s168
set_option maxHeartbeats 0 in
lemma s629:SF ed 4079 7:=pS (I (G qI9)) (N (G (I qA8))) a6
lemma s630:SF dD 4079 3:=a3 (O (E (E qV6))) s174
lemma s631:SF bV 4079 3:=a3 (N (E (E qV6))) s174
set_option maxHeartbeats 0 in
lemma s632:SF dc 4079 9:=pS (F (G qI9)) (O (E (I qA8))) (H s627 (H s628 (H s629 (H s630 (H s631 a6)))))
lemma s633:SF bA 4079 9:=a3 (O (I (E qV6))) s231
lemma s634:SF eB 3823 7:=a3 (N (I (E qV6))) s152
set_option maxHeartbeats 0 in
lemma q635:RF eB 4079 7 [aI]:=pR (G (E qI9)) (N (E (I qA8))) (H s627 a6)
lemma s636:SF eB 4079 7:=sSp (I (G (F qL1))) s634 q635
lemma s637:SF dS 4079 3:=a3 (O (F (E qV6))) s174
lemma s638:SF cA 4079 3:=a3 (N (F (E qV6))) s174
lemma s639:SF dw 4079 3:=a3 (O (G (I qV6))) s174
set_option maxHeartbeats 0 in
lemma s640:SF aU 4079 9:=pS (E (F qI2)) (O (I (I qA8))) (H s627 (H s636 (H s637 (H s638 (H s639 a6)))))
lemma s641:SF fy 3823 7:=a3 (N (G (I qV6))) s152
lemma s642:SF ep 3823 5:=a3 (O (E (I qV6))) s298
set_option maxHeartbeats 0 in
lemma s643:SF dd 3823 9:=pS (E (E qI9)) (N (I (I qA8))) (H s641 (H s642 a6))
set_option maxHeartbeats 0 in
lemma s644:SF fq 3815 10:=pS (I (E qI9)) (O (F (I qA8))) (H (sW 3815 (F (G (F qL1))) (E (I (G qL1))) s544) a6)
set_option maxHeartbeats 0 in
lemma s645:SF dP 3815 10:=pS (F (E qI9)) (N (F (I qA8))) (H s644 a6)
set_option maxHeartbeats 0 in
lemma s646:SF cJ 3815 10:=pS (G (I qI9)) (O (G (F qA8))) (H s645 a6)
set_option maxHeartbeats 0 in
lemma q647:RF cJ 3823 10 [aD]:=pR (G (I qI9)) (N (G (F qA8))) (H s643 a6)
lemma s648:SF cJ 3823 10:=sSp (G (E (F qL1))) s646 q647
set_option maxHeartbeats 0 in
lemma s649:SF 32715571200 2927 10:=pS (E (I qI9)) (O (E (F qA8))) a6
set_option maxHeartbeats 0 in
lemma s650:SF fq 2927 10:=pS (I (E qI9)) (N (E (F qA8))) (H s649 a6)
set_option maxHeartbeats 0 in
lemma s651:SF dP 2927 10:=pS (F (E qI9)) (N (F (I qA8))) (H s650 a6)
set_option maxHeartbeats 0 in
lemma s652:SF cJ 2927 10:=pS (G (I qI9)) (O (G (F qA8))) (H s651 a6)
set_option maxHeartbeats 0 in
lemma q653:RF cJ 3951 10 [aH]:=pR (G (I qI9)) (O (I (F qA8))) (H s609 a6)
lemma s654:SF cJ 3951 10:=sSp (F (F (I qL1))) s652 q653
set_option maxHeartbeats 0 in
lemma s655:SF dP 3823 8:=pS (F (E qI9)) (N (I (F qA8))) a6
set_option maxHeartbeats 0 in
lemma q656:RF dP 4079 8 [aI]:=pR (F (E qI9)) (O (F (F qA8))) (H s629 a6)
lemma s657:SF dP 4079 8:=sSp (I (G (F qL1))) s655 q656
set_option maxHeartbeats 0 in
lemma s658:SF cQ 4079 8:=pS (I (I qI9)) (N (F (F qA8))) (H s637 a6)
set_option maxHeartbeats 0 in
lemma s659:SF dd 4079 8:=pS (E (E qI9)) (O (G (G qA9))) a6
set_option maxHeartbeats 0 in
lemma s660:SF bQ 4095 5:=pS (F (I qI9)) (N (G (G qA9))) a6
set_option maxHeartbeats 0 in
lemma q661:RF cJ 4079 10 [aK,aI]:=pR (G (I qI9)) (O (E (G qA9))) (H s629 (H s657 (H s658 (H s659 (H s630 (H s637 (H (sM 4079 (E (E (F qL1))) s660) a6)))))))
lemma q662:RF cJ 4079 10 [aI]:=rSp (I (E (F qL1))) s654 q661
lemma s663:SF cJ 4079 10:=sSp (I (G (F qL1))) s648 q662
lemma s664:SF cZ 4079 3:=a3 (N (E (I qV6))) s174
set_option maxHeartbeats 0 in
lemma s665:SF cK 4079 8:=pS (G (F qI9)) (N (E (G qA9))) (H s664 a6)
set_option maxHeartbeats 0 in
lemma s666:SF bF 4079 8:=pS (F (F qI4)) (O (I (G qA9))) a6
lemma s667:SF 872418560 4079 4:=a3 (O (I (I qV6))) s421
set_option maxHeartbeats 0 in
lemma s668:SF aY 4079 10:=pS (E (F qI9)) (N (I (G qA9))) (H s665 (H s666 (H s659 (H s638 (H s637 (H s630 (H s631 (H s664 (H s667 a6)))))))))
set_option maxHeartbeats 0 in
lemma s669:SF cC 4079 8:=pS (F (I qI2)) (O (F (G qA9))) (H s638 a6)
set_option maxHeartbeats 0 in
lemma q670:RF aO 4079 12 [aH,aK,aQ,aI]:=pR (E (F qI8)) (N (F (G qA9))) (H s632 (H s633 (H s640 (H s663 (H s668 (H s627 (H s628 (H s666 (H s665 (H s669 (H s658 (H s631 (H s638 (H s630 (H s639 a6)))))))))))))))
lemma q671:RF aO 4079 12 [aK,aQ,aI]:=rSp (F (E (F qL1))) s626 q670
lemma q672:RF aO 4079 12 [aQ,aI]:=rSp (I (E (F qL1))) s620 q671
lemma q673:RF aO 4079 12 [aI]:=rSp (G (I (F qL1))) s604 q672
lemma s674:SF aO 4079 12:=sSp (I (G (F qL1))) s591 q673
lemma s675:SF b3 4015 8:=a3 (N (I (I qV6))) s389
lemma s676:SF cY 4015 8:=a3 (O (F (I qV6))) s346
lemma s677:SF eF 4015 6:=a3 (N (F (I qV6))) s58
lemma s678:SF aR 4015 6:=a3 (O (G (F qV6))) s99
lemma s679:SF 732868608 4015 7:=a3 (N (G (F qV6))) s515
lemma s680:SF 766955520 4015 7:=a3 (O (E (F qV6))) s515
lemma s681:SF b8 4015 3:=a3 (N (E (F qV6))) s52
set_option maxHeartbeats 0 in
lemma s682:SF bY 4015 11:=pS (I (F qI1)) (O (G (E qA9))) (H s675 (H s676 (H s677 (H s678 (H s679 (H s680 (H s681 a6)))))))
set_option maxHeartbeats 0 in
lemma s683:SF 754977600 4013 11:=pS (I (F qI9)) (N (G (E qA9))) a6
set_option maxHeartbeats 0 in
lemma s684:SF 721423040 3885 11:=pS (F (F qI9)) (O (E (E qA9))) a6
lemma s685:SF 654313920 3629 11:=a3 (O (I (F qV6))) s683
set_option maxHeartbeats 0 in
lemma s686:SF 251659200 3117 11:=pS (G (G qI10)) (N (E (E qA9))) a6
set_option maxHeartbeats 0 in
lemma s687:SF cR 1069 12:=pS (E (G qI10)) (O (I (E qA9))) a6
set_option maxHeartbeats 0 in
lemma q688:RF cR 3117 12 [aQ]:=pR (E (G qI10)) (N (I (E qA9))) (H s686 a6)
lemma s689:SF cR 3117 12:=sSp (E (I (F qL1))) s687 q688
set_option maxHeartbeats 0 in
lemma q690:RF cR 3629 12 [aZ]:=pR (E (G qI10)) (O (F (E qA9))) (H s685 a6)
lemma s691:SF cR 3629 12:=sSp (I (I (F qL1))) s689 q690
set_option maxHeartbeats 0 in
lemma q692:RF cR 3885 12 [aI]:=pR (E (G qI10)) (N (F (E qA9))) (H s684 a6)
lemma s693:SF cR 3885 12:=sSp (F (I (F qL1))) s691 q692
set_option maxHeartbeats 0 in
lemma q694:RF cR 4013 12 [aK]:=pR (E (G qI10)) (O (G (I qA9))) (H s683 a6)
lemma s695:SF cR 4013 12:=sSp (G (F (F qL1))) s693 q694
set_option maxHeartbeats 0 in
lemma s696:SF 51254397888 4013 12:=pS (I (G qI10)) (N (G (I qA9))) (H s695 a6)
set_option maxHeartbeats 0 in
lemma s697:SF bO 4013 12:=pS (E (E qI2)) (O (E (I qA9))) (H s696 a6)
set_option maxHeartbeats 0 in
lemma s698:SF bW 4013 12:=pS (F (G qI5)) (N (E (I qA9))) (H s697 a6)
set_option maxHeartbeats 0 in
lemma q699:RF bW 4015 12 [4032]:=pR (F (G qI5)) (O (I (I qA9))) (H s682 a6)
lemma s700:SF bW 4015 12:=sSp (E (F (F qL1))) s698 q699
lemma s701:SF 4032 3007 13:=a3 (O (I (F qV4))) s68
set_option maxHeartbeats 0 in
lemma s702:SF dW 3007 13:=pS (E (G qI0)) (N (I (I qA9))) (H s701 a6)
set_option maxHeartbeats 0 in
lemma s703:SF dE 2991 13:=pS (I (G qI0)) (O (F (I qA9))) (H (sM 2991 (I (F (F qL1))) s702) a6)
set_option maxHeartbeats 0 in
lemma s704:SF aL 2991 13:=pS (F (G qI0)) (N (F (I qA9))) (H s703 a6)
set_option maxHeartbeats 0 in
lemma s705:SF aA 2991 13:=pS (G (E qI0)) (O (G (F qA9))) (H s704 a6)
set_option maxHeartbeats 0 in
lemma q706:RF aA 4015 13 [aH]:=pR (G (E qI0)) (O (E (I qA6))) (H s700 a6)
lemma s707:SF aA 4015 13:=sSp (F (F (F qL1))) s705 q706
set_option maxHeartbeats 0 in
lemma q708:RF aA 4079 13 [aG]:=pR (G (E qI0)) (N (G (F qA9))) (H s674 a6)
lemma s709:SF aA 4079 13:=sSp (G (G (G qL2))) s707 q708
lemma s710:SF 251720640 4015 7:=a3 (N (I (F qV6))) s594
lemma s711:SF eu 4015 3:=a3 (O (F (F qV6))) s52
lemma s712:SF bB 4015 3:=a3 (N (F (F qV6))) s52
set_option maxHeartbeats 0 in
lemma s713:SF aV 4015 11:=pS (I (E qI6)) (O (E (F qA9))) (H s676 (H s675 (H s678 (H s710 (H s711 (H s681 (H s712 a6)))))))
lemma s714:SF b3 4023 9:=a3 (O (G (G qV7))) s375
set_option maxHeartbeats 0 in
lemma s715:SF bJ 3767 10:=pS (F (G qI4)) (O (F (E qA5))) (H (sM 3767 (E (G (G qL2))) s401) a6)
set_option maxHeartbeats 0 in
lemma q716:RF bJ 4023 10 [aI]:=pR (F (G qI4)) (N (F (E qA5))) (H s714 a6)
lemma s717:SF bJ 4023 10:=sSp (I (G (G qL2))) s715 q716
lemma s718:SF 3933120 4021 11:=a3 (N (G (G qV7))) s683
set_option maxHeartbeats 0 in
lemma s719:SF c8 4021 11:=pS (E (E qI7)) (N (E (F qA9))) (H s718 a6)
set_option maxHeartbeats 0 in
lemma s720:SF eN 4021 11:=pS (G (E qI2)) (O (I (F qA9))) (H s719 a6)
set_option maxHeartbeats 0 in
lemma s721:SF aV 4021 11:=pS (I (E qI6)) (N (I (F qA9))) (H s720 a6)
set_option maxHeartbeats 0 in
lemma q722:RF aV 4023 11 [4032]:=pR (I (E qI6)) (O (I (G qA5))) (H s717 a6)
lemma s723:SF aV 4023 11:=sSp (G (E (E qL1))) s721 q722
lemma s724:SF b3 4031 8:=a3 (O (E (G qV7))) s413
set_option maxHeartbeats 0 in
lemma s725:SF 11814089408 4029 8:=pS (F (G qI10)) (O (F (F qA9))) a6
set_option maxHeartbeats 0 in
lemma s726:SF 184550080 4013 8:=pS (G (E qI10)) (N (F (F qA9))) a6
set_option maxHeartbeats 0 in
lemma s727:SF 9814671936 3981 8:=pS (E (E qI10)) (O (G (G qA10))) a6
lemma s728:SF 3271557312 3853 8:=a3 (N (E (G qV7))) s250
set_option maxHeartbeats 0 in
lemma s729:SF dp 3341 9:=pS (I (E qI10)) (N (G (G qA10))) a6
set_option maxHeartbeats 0 in
lemma q730:RF dp 3853 9 [aZ]:=pR (I (E qI10)) (O (E (G qA10))) (H s728 a6)
lemma s731:SF dp 3853 9:=sSp (F (G (G qL2))) s729 q730
set_option maxHeartbeats 0 in
lemma q732:RF dp 3981 9 [aK]:=pR (I (E qI10)) (N (E (G qA10))) (H s727 a6)
lemma s733:SF dp 3981 9:=sSp (G (E (G qL2))) s731 q732
set_option maxHeartbeats 0 in
lemma q734:RF dp 4013 9 [aT]:=pR (I (E qI10)) (O (I (G qA10))) (H s726 a6)
lemma s735:SF dp 4013 9:=sSp (E (E (G qL2))) s733 q734
set_option maxHeartbeats 0 in
lemma s736:SF fc 4013 9:=pS (F (E qI10)) (N (I (G qA10))) (H s735 a6)
set_option maxHeartbeats 0 in
lemma s737:SF ee 4013 9:=pS (G (I qI10)) (O (F (G qA10))) (H s736 a6)
set_option maxHeartbeats 0 in
lemma q738:RF ee 4029 9 [aC]:=pR (G (I qI10)) (N (F (G qA10))) (H s725 a6)
lemma s739:SF ee 4029 9:=sSp (I (E (G qL2))) s737 q738
set_option maxHeartbeats 0 in
lemma q740:RF ee 4031 9 [4032]:=pR (G (I qI10)) (O (G (E qA10))) (H s724 a6)
lemma s741:SF ee 4031 9:=sSp (F (E (G qL2))) s739 q740
lemma s742:SF dm 4031 9:=a3 (O (I (G qV7))) s640
lemma s743:SF cW 4031 7:=a3 (N (I (G qV7))) s532
lemma s744:SF dv 4031 3:=a3 (O (F (G qV7))) s174
lemma s745:SF cM 4031 3:=a3 (N (F (G qV7))) s174
lemma s746:SF aP 4031 3:=a3 (O (G (E qV7))) s174
set_option maxHeartbeats 0 in
lemma s747:SF bX 4031 9:=pS (G (G qI5)) (N (G (E qA10))) (H s743 (H s744 (H s745 (H s746 a6))))
lemma s748:SF aR 4031 6:=a3 (N (G (E qV7))) s169
lemma s749:SF fc 4031 7:=a3 (O (E (E qV7))) s636
set_option maxHeartbeats 0 in
lemma s750:SF eV 4031 8:=pS (F (I qI6)) (O (E (E qA10))) (H s745 a6)
lemma s751:SF eu 4031 3:=a3 (N (E (E qV7))) s174
lemma s752:SF b8 4031 3:=a3 (O (I (E qV7))) s174
lemma s753:SF bB 4031 3:=a3 (N (I (E qV7))) s174
lemma s754:SF 1331520 4031 4:=a3 (O (F (E qV7))) s421
lemma s755:SF 83906880 4031 4:=a3 (N (F (E qV7))) s421
set_option maxHeartbeats 0 in
lemma q756:RF aV 4031 11 [aD,aC]:=pR (I (E qI6)) (N (E (E qA10))) (H s724 (H s741 (H s742 (H s747 (H s748 (H s749 (H s743 (H s750 (H s751 (H s752 (H s753 (H s745 (H s744 (H s754 (H s755 a6)))))))))))))))
lemma q757:RF aV 4031 11 [aC]:=rSp (G (I (G qL2))) s723 q756
lemma s758:SF aV 4031 11:=sSp (E (I (G qL2))) s713 q757
set_option maxHeartbeats 0 in
lemma s759:SF bY 1983 12:=pS (I (F qI1)) (O (G (G qA6))) (H s449 a6)
set_option maxHeartbeats 0 in
lemma s760:SF bW 1983 12:=pS (F (G qI5)) (N (G (G qA6))) (H s759 a6)
set_option maxHeartbeats 0 in
lemma q761:RF bW 4031 12 [aQ]:=pR (F (G qI5)) (N (E (G qA6))) (H s758 a6)
lemma s762:SF bW 4031 12:=sSp (I (I (G qL2))) s760 q761
set_option maxHeartbeats 0 in
lemma s763:SF dE 3007 13:=pS (I (G qI0)) (O (F (I qA9))) (H s702 a6)
set_option maxHeartbeats 0 in
lemma s764:SF aL 3007 13:=pS (F (G qI0)) (N (F (I qA9))) (H s763 a6)
set_option maxHeartbeats 0 in
lemma s765:SF aA 3007 13:=pS (G (E qI0)) (O (G (F qA9))) (H s764 a6)
set_option maxHeartbeats 0 in
lemma q766:RF aA 4031 13 [aH]:=pR (G (E qI0)) (O (E (I qA6))) (H s762 a6)
lemma s767:SF aA 4031 13:=sSp (F (I (G qL2))) s765 q766
lemma s768:SF dl 3967 8:=a3 (O (G (I qV7))) s208
lemma s769:SF fw 3967 8:=a3 (N (G (I qV7))) s208
lemma s770:SF cH 3967 8:=a3 (O (E (I qV7))) s208
lemma s771:SF eo 3959 6:=a3 (N (E (I qV7))) s31
lemma s772:SF bD 3959 6:=a3 (O (I (I qV7))) s31
set_option maxHeartbeats 0 in
lemma s773:SF cC 3959 9:=pS (F (I qI2)) (O (I (E qA10))) (H s771 (H s772 a6))
set_option maxHeartbeats 0 in
lemma q774:RF cC 3967 9 [aD]:=pR (F (I qI2)) (N (I (E qA10))) (H s770 a6)
lemma s775:SF cC 3967 9:=sSp (G (F (G qL2))) s773 q774
lemma s776:SF dQ 3967 6:=a3 (N (I (I qV7))) s168
lemma s777:SF aX 3967 6:=a3 (O (F (I qV7))) s168
lemma s778:SF bD 3967 6:=a3 (N (F (I qV7))) s168
lemma s779:SF cB 3967 6:=a3 (O (G (F qV7))) s168
set_option maxHeartbeats 0 in
lemma s780:SF eR 3967 9:=pS (E (G qI4)) (O (F (E qA10))) (H s776 (H s777 (H s778 (H s779 a6))))
lemma s781:SF bE 3967 9:=a3 (N (G (F qV7))) s336
lemma s782:SF df 3967 3:=a3 (O (E (F qV7))) s174
lemma s783:SF b8 3967 3:=a3 (N (E (F qV7))) s174
set_option maxHeartbeats 0 in
lemma s784:SF di 3967 11:=pS (G (G qI4)) (N (F (E qA10))) (H s768 (H s769 (H s775 (H s780 (H s781 (H s776 (H s778 (H s782 (H s783 a6)))))))))
lemma s785:SF aD 3455 12:=a3 (O (I (F qV7))) (sW 2815 (I (G (F qL0))) (F (F (G qL1))) s89)
set_option maxHeartbeats 0 in
lemma s786:SF cT 3455 12:=pS (I (I qI0)) (O (F (F qA7))) (H s785 a6)
set_option maxHeartbeats 0 in
lemma s787:SF bS 3455 12:=pS (F (I qI0)) (N (F (F qA7))) (H s786 a6)
set_option maxHeartbeats 0 in
lemma s788:SF aL 3455 12:=pS (F (G qI0)) (O (G (I qA10))) (H s787 a6)
set_option maxHeartbeats 0 in
lemma q789:RF aL 3967 12 [aZ]:=pR (F (G qI0)) (N (G (I qA10))) (H s784 a6)
lemma s790:SF aL 3967 12:=sSp (E (F (G qL2))) s788 q789
set_option maxHeartbeats 0 in
lemma q791:RF aA 3967 13 [258048]:=pR (G (E qI0)) (O (E (F qA4))) (H s790 a6)
lemma s792:SF aA 3967 13:=sSp (F (F (G qL2))) (sM 3963 (I (F (G qL2))) s479) q791
lemma s793:SF 766774080 3839 8:=a3 (N (I (F qV7))) s208
lemma s794:SF c8 3839 8:=a3 (O (F (F qV7))) s208
lemma s795:SF 14180156224 3839 8:=a3 (N (F (F qV7))) s204
lemma s796:SF bA 3839 9:=a3 (O (G (G qV8))) s231
lemma s797:SF bE 3839 9:=a3 (N (G (G qV8))) s336
lemma s798:SF cP 3839 6:=a3 (O (E (G qV8))) s168
lemma s799:SF 221512512 3839 6:=a3 (N (E (G qV8))) s168
lemma s800:SF cM 3839 3:=a3 (O (I (G qV8))) s174
lemma s801:SF 3146496 3839 3:=a3 (N (I (G qV8))) s174
lemma s802:SF cA 3839 3:=a3 (O (F (G qV8))) s174
lemma s803:SF dU 3839 3:=a3 (N (F (G qV8))) s174
lemma s804:SF ds 3839 3:=a3 (O (G (E qV8))) s174
set_option maxHeartbeats 0 in
lemma s805:SF bO 3839 11:=pS (E (E qI2)) (O (E (I qA10))) (H s793 (H s794 (H s795 (H s796 (H s797 (H s798 (H s799 (H s800 (H s801 (H s802 (H s803 (H s804 a6))))))))))))
set_option maxHeartbeats 0 in
lemma s806:SF cU 2815 12:=pS (G (F qI0)) (N (E (I qA10))) (H (sW 2815 (I (G (F qL0))) (F (F (G qL1))) s89) a6)
set_option maxHeartbeats 0 in
lemma s807:SF bS 2815 12:=pS (F (I qI0)) (O (I (I qA10))) (H s806 a6)
set_option maxHeartbeats 0 in
lemma s808:SF aL 2815 12:=pS (F (G qI0)) (O (G (I qA10))) (H s807 a6)
set_option maxHeartbeats 0 in
lemma q809:RF aL 3839 12 [aH]:=pR (F (G qI0)) (O (I (I qA4))) (H s805 a6)
lemma s810:SF aL 3839 12:=sSp (G (G (E qL2))) s808 q809
set_option maxHeartbeats 0 in
lemma q811:RF aA 3839 13 [258048]:=pR (G (E qI0)) (O (E (F qA4))) (H s810 a6)
lemma s812:SF aA 3839 13:=sSp (I (G (E qL2))) (sM 3835 (E (G (E qL2))) s479) q811
lemma s813:SF fz 3583 10:=a3 (N (G (E qV8))) s182
lemma s814:SF bZ 3455 11:=a3 (O (E (E qV8))) s318
set_option maxHeartbeats 0 in
lemma s815:SF bU 3455 11:=pS (G (F qI8)) (N (I (I qA10))) (H s814 a6)
set_option maxHeartbeats 0 in
lemma q816:RF bU 3583 11 [aK]:=pR (G (F qI8)) (O (F (I qA10))) (H s813 a6)
lemma s817:SF bU 3583 11:=sSp (F (G (E qL2))) s815 q816
lemma s818:SF aT 3519 12:=a3 (N (E (E qV8))) s465
set_option maxHeartbeats 0 in
lemma s819:SF cU 3519 12:=pS (G (F qI0)) (N (F (I qA10))) (H s818 a6)
set_option maxHeartbeats 0 in
lemma s820:SF bS 3519 12:=pS (F (I qI0)) (O (I (I qA10))) (H s819 a6)
set_option maxHeartbeats 0 in
lemma s821:SF aW 3519 12:=pS (G (I qI0)) (O (G (G qA8))) (H s820 a6)
set_option maxHeartbeats 0 in
lemma q822:RF aW 3583 12 [aG]:=pR (G (I qI0)) (O (G (F qA10))) (H s817 a6)
lemma s823:SF aW 3583 12:=sSp (G (E (E qL2))) s821 q822
set_option maxHeartbeats 0 in
lemma q824:RF aA 3583 13 [4032]:=pR (G (E qI0)) (O (E (G qA8))) (H s823 a6)
lemma s825:SF aA 3583 13:=sSp (I (E (E qL2))) (sM 3581 (E (E (E qL2))) s371) q824
lemma s826:SF fB 3063 8:=a3 (O (I (E qV8))) s387
lemma s827:SF ev 3063 6:=a3 (N (I (E qV8))) s51
lemma s828:SF dg 3063 6:=a3 (O (F (E qV8))) s51
lemma s829:SF 26178748416 3063 4:=a3 (N (F (E qV8))) s53
lemma s830:SF 954204160 3063 4:=a3 (O (G (I qV8))) s53
set_option maxHeartbeats 0 in
lemma s831:SF aU 3063 10:=pS (E (F qI2)) (N (G (F qA10))) (H s826 (H s827 (H s828 (H s829 (H s830 a6)))))
lemma s832:SF 66571993088 2943 11:=a3 (N (G (I qV8))) s215
set_option maxHeartbeats 0 in
lemma s833:SF db 2943 11:=pS (G (G qI9)) (O (E (F qA10))) (H s832 a6)
set_option maxHeartbeats 0 in
lemma s834:SF bZ 2935 11:=pS (E (G qI9)) (N (E (F qA10))) (H (sM 2935 (F (E (E qL2))) s833) a6)
set_option maxHeartbeats 0 in
lemma s835:SF aE 2935 11:=pS (I (F qI2)) (O (I (F qA10))) (H s834 a6)
set_option maxHeartbeats 0 in
lemma q836:RF aE 3063 11 [aK]:=pR (I (F qI2)) (N (I (F qA10))) (H s831 a6)
lemma s837:SF aE 3063 11:=sSp (G (I (E qL2))) s835 q836
lemma s838:SF aE 3069 11:=a3 (O (E (I qV8))) s439
lemma s839:SF aU 3071 9:=a3 (N (E (I qV8))) s423
lemma s840:SF de 3071 6:=a3 (O (I (I qV8))) s169
lemma s841:SF fs 3071 6:=a3 (N (I (I qV8))) s169
lemma s842:SF fB 3071 7:=a3 (O (F (I qV8))) s418
lemma s843:SF cH 3071 7:=a3 (N (F (I qV8))) s414
lemma s844:SF du 3071 3:=a3 (O (G (F qV8))) s174
lemma s845:SF df 3071 3:=a3 (N (G (F qV8))) s174
lemma s846:SF dD 3071 3:=a3 (O (E (F qV8))) s174
lemma s847:SF aB 3071 3:=a3 (N (E (F qV8))) s175
lemma s848:SF 477103872 3071 5:=a3 (O (I (F qV8))) s428
lemma s849:SF 886050048 3071 5:=a3 (N (I (F qV8))) s428
set_option maxHeartbeats 0 in
lemma q850:RF aE 3071 11 [4032,aC,aD]:=pR (I (F qI2)) (O (F (F qA10))) (H s839 (H s840 (H s841 (H s842 (H s843 (H s844 (H s845 (H s846 (H s847 (H s848 (H s849 a6)))))))))))
lemma q851:RF aE 3071 11 [aC,aD]:=rSp (E (I (E qL2))) s838 q850
lemma q852:RF aE 3071 11 [aD]:=rSp (I (I (E qL2))) s621 q851
lemma s853:SF aE 3071 11:=sSp (F (I (E qL2))) s837 q852
set_option maxHeartbeats 0 in
lemma q854:RF aL 3071 12 [aG]:=pR (F (G qI0)) (N (F (F qA10))) (H s853 a6)
lemma s855:SF aL 3071 12:=sSp (E (F (E qL2))) (sW 3007 (G (F (E qL2))) (F (F (G qL1))) s764) q854
set_option maxHeartbeats 0 in
lemma q856:RF aA 3071 13 [258048]:=pR (G (E qI0)) (O (E (F qA4))) (H s855 a6)
lemma s857:SF aA 3071 13:=sSp (I (F (E qL2))) s477 q856
set_option maxHeartbeats 0 in
lemma q858:RF aE 2045 11 [aH]:=pR (I (F qI2)) (O (I (G qA8))) (H s322 a6)
lemma s859:SF aE 2045 11:=sSp (G (G (I qL2))) (sM 1021 (F (F (E qL2))) s838) q858
lemma s860:SF eW 2041 12:=a3 (O (F (F qV8))) s587
set_option maxHeartbeats 0 in
lemma s861:SF aY 2041 12:=pS (E (F qI9)) (O (G (G qA11))) (H s860 a6)
set_option maxHeartbeats 0 in
lemma s862:SF aO 2041 12:=pS (E (F qI8)) (N (G (G qA11))) (H s861 a6)
set_option maxHeartbeats 0 in
lemma q863:RF aO 2045 12 [258048]:=pR (E (F qI8)) (O (G (E qA8))) (H s859 a6)
lemma s864:SF aO 2045 12:=sSp (E (G (I qL2))) s862 q863
lemma s865:SF aE 2039 11:=a3 (N (F (F qV8))) s612
lemma s866:SF 16506880 2035 12:=a3 (O (G (G qV9))) (sW 4059 (I (G (I qL2))) (F (E (F qL0))) s15)
set_option maxHeartbeats 0 in
lemma s867:SF ea 2035 12:=pS (F (F qI6)) (O (E (G qA11))) (H s866 a6)
set_option maxHeartbeats 0 in
lemma s868:SF bU 2035 12:=pS (G (F qI8)) (N (E (G qA11))) (H s867 a6)
set_option maxHeartbeats 0 in
lemma s869:SF aO 2035 12:=pS (E (F qI8)) (N (F (G qA8))) (H s868 a6)
set_option maxHeartbeats 0 in
lemma q870:RF aO 2039 12 [258048]:=pR (E (F qI8)) (O (G (E qA8))) (H s865 a6)
lemma s871:SF aO 2039 12:=sSp (F (G (I qL2))) s869 q870
lemma s872:SF bU 1019 12:=a3 (N (G (G qV9))) s450
set_option maxHeartbeats 0 in
lemma s873:SF aO 1019 12:=pS (E (F qI8)) (N (F (G qA8))) (H s872 a6)
set_option maxHeartbeats 0 in
lemma q874:RF aO 2043 12 [aH]:=pR (E (F qI8)) (O (G (I qA8))) (H s439 a6)
lemma s875:SF aO 2043 12:=sSp (G (E (I qL2))) s873 q874
lemma s876:SF aM 2047 6:=a3 (O (E (G qV9))) s169
lemma s877:SF bK 2047 6:=a3 (N (E (G qV9))) s168
lemma s878:SF fC 2047 7:=a3 (O (I (G qV9))) s629
lemma s879:SF ew 2047 3:=a3 (N (I (G qV9))) s174
lemma s880:SF cZ 2047 3:=a3 (O (F (G qV9))) s174
set_option maxHeartbeats 0 in
lemma s881:SF dc 2047 9:=pS (F (G qI9)) (O (I (G qA11))) (H s876 (H s877 (H s878 (H s879 (H s880 a6)))))
lemma s882:SF bA 2047 9:=a3 (N (F (G qV9))) s231
lemma s883:SF bF 2047 9:=a3 (O (G (E qV9))) s640
lemma s884:SF fh 2047 10:=a3 (N (G (E qV9))) s668
lemma s885:SF dn 2047 10:=a3 (O (E (E qV9))) s663
lemma s886:SF aU 2047 8:=a3 (N (E (E qV9))) s666
lemma s887:SF 784001920 2047 8:=a3 (O (I (E qV9))) s669
lemma s888:SF fz 2047 8:=a3 (N (I (E qV9))) s665
lemma s889:SF bV 2047 3:=a3 (O (F (E qV9))) s174
lemma s890:SF dw 2047 3:=a3 (N (F (E qV9))) s174
lemma s891:SF cA 2047 3:=a3 (O (G (I qV9))) s174
lemma s892:SF en 2047 3:=a3 (N (G (I qV9))) s174
set_option maxHeartbeats 0 in
lemma q893:RF aO 2047 12 [258048,aD,aC,4032]:=pR (E (F qI8)) (N (I (G qA11))) (H s881 (H s882 (H s883 (H s884 (H s885 (H s876 (H s877 (H s886 (H s887 (H s888 (H s889 (H s890 (H s891 (H s892 a6))))))))))))))
lemma q894:RF aO 2047 12 [aD,aC,4032]:=rSp (E (E (I qL2))) s875 q893
lemma q895:RF aO 2047 12 [aC,4032]:=rSp (I (E (I qL2))) s871 q894
lemma q896:RF aO 2047 12 [4032]:=rSp (F (E (I qL2))) s604 q895
lemma s897:SF aO 2047 12:=sSp (G (I (I qL2))) s864 q896
set_option maxHeartbeats 0 in
lemma q898:RF aA 2047 13 [aG]:=pR (G (E qI0)) (N (G (F qA9))) (H s897 a6)
lemma s899:SF aA 2047 13:=sSp (I (I (I qL2))) (sM 1983 (E (I (I qL2))) s767) q898
lemma s900:SF aY 4093 10:=a3 (O (E (I qV9))) s884
lemma s901:SF bF 4091 9:=a3 (N (E (I qV9))) s423
lemma s902:SF bP 3067 6:=a3 (O (I (I qV9))) s58
lemma s903:SF 23991510400 3067 7:=a3 (N (I (I qV9))) s515
set_option maxHeartbeats 0 in
lemma s904:SF dd 3067 9:=pS (E (E qI9)) (O (F (G qA11))) (H s902 (H s903 a6))
lemma s905:SF ey 1023 10:=a3 (O (F (I qV9))) (sW 3007 (G (F (E qL2))) (E (I (G qL1))) s487)
set_option maxHeartbeats 0 in
lemma s906:SF 67612184448 1023 10:=pS (E (I qI10)) (N (F (G qA11))) (H s905 a6)
set_option maxHeartbeats 0 in
lemma s907:SF aY 1019 10:=pS (E (F qI9)) (O (G (E qA11))) (H (sM 1019 (I (I (G qL1))) s906) a6)
set_option maxHeartbeats 0 in
lemma q908:RF aY 3067 10 [aQ]:=pR (E (F qI9)) (N (G (E qA11))) (H s904 a6)
lemma s909:SF aY 3067 10:=sSp (F (I (G qL1))) s907 q908
set_option maxHeartbeats 0 in
lemma q910:RF aY 4091 10 [aH]:=pR (E (F qI9)) (O (E (E qA11))) (H s901 a6)
lemma s911:SF aY 4091 10:=sSp (F (G (E qL1))) s909 q910
set_option maxHeartbeats 0 in
lemma s912:SF aY 4063 10:=pS (E (F qI9)) (N (E (E qA11))) (H s183 a6)
set_option maxHeartbeats 0 in
lemma s913:SF aM 4095 5:=pS (I (I qI1)) (O (I (E qA11))) a6
lemma s914:SF eg 4095 5:=a3 (N (F (I qV9))) s913
lemma s915:SF eJ 4095 5:=a3 (O (G (F qV9))) s660
lemma s916:SF dt 4095 5:=a3 (N (G (F qV9))) s660
set_option maxHeartbeats 0 in
lemma s917:SF cK 4095 8:=pS (G (F qI9)) (N (I (E qA11))) (H s913 (H s914 (H s915 (H s916 a6))))
lemma s918:SF eE 4095 5:=a3 (O (E (F qV9))) s660
lemma s919:SF es 4095 5:=a3 (N (E (F qV9))) s913
set_option maxHeartbeats 0 in
lemma s920:SF bF 4095 8:=pS (F (F qI4)) (O (F (E qA11))) (H s918 (H s913 (H s919 a6)))
lemma s921:SF dd 4095 8:=a3 (O (I (F qV9))) s917
lemma s922:SF ep 4095 5:=a3 (N (I (F qV9))) s660
lemma s923:SF eG 4095 5:=a3 (O (F (F qV9))) s660
lemma s924:SF et 4095 5:=a3 (N (F (F qV9))) s660
lemma s925:SF fd 4091 6:=a3 (O (G (G qV10))) (sW 4087 (F (I (I qL2))) (G (F (I qL2))) s515)
set_option maxHeartbeats 0 in
lemma q926:RF fd 4095 6 [258048]:=pR (I (I qI10)) (N (F (E qA11))) (H s916 a6)
lemma s927:SF fd 4095 6:=sSp (E (F (I qL2))) s925 q926
set_option maxHeartbeats 0 in
lemma q928:RF aY 4095 10 [aT,258048,aC,4032]:=pR (E (F qI9)) (O (G (I qA11))) (H s917 (H s920 (H s921 (H s918 (H s922 (H s923 (H s915 (H s924 (H s927 a6)))))))))
lemma q929:RF aY 4095 10 [258048,aC,4032]:=rSp (I (F (I qL2))) s912 q928
lemma q930:RF aY 4095 10 [aC,4032]:=rSp (E (F (I qL2))) s911 q929
lemma q931:RF aY 4095 10 [4032]:=rSp (F (F (I qL2))) s668 q930
lemma s932:SF aY 4095 10:=sSp (G (G (F qL2))) s900 q931
lemma s933:SF fh 4095 10:=a3 (N (G (G qV10))) s932
lemma s934:SF bC 4093 10:=a3 (O (E (G qV10))) s663
lemma s935:SF dc 4087 9:=a3 (N (E (G qV10))) s536
set_option maxHeartbeats 0 in
lemma q936:RF bC 4087 10 [4032]:=pR (F (I qI10)) (N (G (I qA11))) (H s935 a6)
lemma s937:SF bC 4087 10:=sSp (I (G (F qL2))) (sM 4085 (E (G (F qL2))) s934) q936
set_option maxHeartbeats 0 in
lemma q938:RF bC 4079 10 [4032]:=pR (F (I qI10)) (N (G (I qA11))) (H s632 a6)
lemma s939:SF bC 4079 10:=sSp (G (E (F qL2))) (sM 4077 (F (G (F qL2))) s934) q938
lemma s940:SF fC 4091 8:=a3 (O (I (G qV10))) s413
set_option maxHeartbeats 0 in
lemma q941:RF dc 4091 9 [aC]:=pR (F (G qI9)) (O (E (I qA11))) (H s940 a6)
lemma s942:SF dc 4091 9:=sSp (I (E (F qL2))) (sM 4075 (E (E (F qL2))) s632) q941
set_option maxHeartbeats 0 in
lemma q943:RF bC 4091 10 [4032]:=pR (F (I qI10)) (N (G (I qA11))) (H s942 a6)
lemma s944:SF bC 4091 10:=sSp (G (I (F qL2))) (sM 4089 (F (E (F qL2))) s934) q943
lemma s945:SF bC 4063 10:=a3 (N (I (G qV10))) (sW 3583 (E (I (F qL2))) (E (I (G qL1))) s817)
set_option maxHeartbeats 0 in
lemma q946:RF bC 2047 10 [4032]:=pR (F (I qI10)) (N (G (I qA11))) (H s881 a6)
lemma s947:SF bC 2047 10:=sSp (G (I (I qL2))) (sM 2045 (I (I (F qL2))) s934) q946
lemma s948:SF dg 4095 5:=a3 (O (F (G qV10))) s913
lemma s949:SF bD 4095 5:=a3 (N (F (G qV10))) s660
set_option maxHeartbeats 0 in
lemma s950:SF cF 4095 7:=pS (G (F qI10)) (N (E (I qA11))) (H s948 (H s949 a6))
lemma s951:SF cN 4095 7:=a3 (O (G (E qV10))) s950
lemma s952:SF 715825152 4095 5:=a3 (N (G (E qV10))) s660
set_option maxHeartbeats 0 in
lemma s953:SF fK 4095 5:=pS (E (F qI10)) (O (I (I qA11))) a6
set_option maxHeartbeats 0 in
lemma q954:RF bC 4095 10 [aQ,aT,258048,aC,aD,4032]:=pR (F (I qI10)) (N (I (I qA11))) (H s950 (H s951 (H s917 (H s952 (H s915 (H s953 (H s916 a6)))))))
lemma q955:RF bC 4095 10 [aT,258048,aC,aD,4032]:=rSp (F (I (F qL2))) s947 q954
lemma q956:RF bC 4095 10 [258048,aC,aD,4032]:=rSp (I (F (I qL2))) s945 q955
lemma q957:RF bC 4095 10 [aC,aD,4032]:=rSp (E (F (I qL2))) s944 q956
lemma q958:RF bC 4095 10 [aD,4032]:=rSp (F (F (I qL2))) s939 q957
lemma q959:RF bC 4095 10 [4032]:=rSp (G (F (F qL2))) s937 q958
lemma s960:SF bC 4095 10:=sSp (G (G (F qL2))) s934 q959
lemma s961:SF 33806219200 4095 10:=a3 (O (E (E qV10))) s932
set_option maxHeartbeats 0 in
lemma s962:SF dB 4079 9:=pS (E (I qI2)) (O (F (I qA11))) (H s627 (H s628 (H s631 (H s637 a6))))
set_option maxHeartbeats 0 in
lemma q963:RF aE 4079 10 [aI]:=pR (I (F qI2)) (N (F (I qA11))) (H s962 a6)
lemma s964:SF aE 4079 10:=sSp (I (G (F qL1))) (sW 3823 (E (F (F qL2))) (E (I (G qL1))) s585) q963
lemma s965:SF cQ 4093 9:=a3 (N (E (E qV10))) s962
set_option maxHeartbeats 0 in
lemma q966:RF aE 4093 10 [aQ]:=pR (I (F qI2)) (O (G (F qA11))) (H s965 a6)
lemma s967:SF aE 4093 10:=sSp (G (G (F qL0))) (sW 2045 (I (F (F qL2))) (E (I (G qL1))) s859) q966
lemma s968:SF dw 4087 3:=a3 (O (I (E qV10))) s174
set_option maxHeartbeats 0 in
lemma s969:SF aU 4087 9:=pS (E (F qI2)) (N (G (F qA11))) (H s968 (H s520 (H s523 a6)))
lemma s970:SF cF 3959 8:=a3 (N (I (E qV10))) s188
lemma s971:SF bZ 3703 9:=a3 (O (F (E qV10))) s609
set_option maxHeartbeats 0 in
lemma q972:RF bZ 3959 9 [aI]:=pR (E (G qI9)) (O (E (F qA11))) (H s970 a6)
lemma s973:SF bZ 3959 9:=sSp (F (F (F qL2))) s971 q972
set_option maxHeartbeats 0 in
lemma q974:RF aE 3959 10 [4032]:=pR (I (F qI2)) (N (E (F qA11))) (H s973 a6)
lemma s975:SF aE 3959 10:=sSp (N (G (G qL3))) (sM 3957 (O (G (G qL3))) s967) q974
set_option maxHeartbeats 0 in
lemma q976:RF aE 4087 10 [aK]:=pR (I (F qI2)) (O (I (F qA11))) (H s969 a6)
lemma s977:SF aE 4087 10:=sSp (G (F (E qL1))) s975 q976
lemma s978:SF fr 4063 8:=a3 (N (F (E qV10))) s204
set_option maxHeartbeats 0 in
lemma q979:RF aU 4063 9 [aD]:=pR (E (F qI2)) (N (I (F qA11))) (H s978 a6)
lemma s980:SF aU 4063 9:=sSp (E (I (I qL0))) (sM 4055 (E (G qL3)) s969) q979
lemma s981:SF bD 3935 7:=a3 (O (G (I qV10))) s63
set_option maxHeartbeats 0 in
lemma s982:SF 15204352 3455 8:=pS (I (F qI10)) (O (F (F qA11))) a6
set_option maxHeartbeats 0 in
lemma s983:SF 62292230144 3423 8:=pS (F (F qI10)) (N (F (F qA11))) (H (sM 3423 (I (G qL3)) s982) a6)
set_option maxHeartbeats 0 in
lemma s984:SF cF 3423 8:=pS (G (F qI10)) (O (G (G qA12))) (H s983 a6)
set_option maxHeartbeats 0 in
lemma q985:RF cF 3935 8 [aZ]:=pR (G (F qI10)) (N (G (G qA12))) (H s981 a6)
lemma s986:SF cF 3935 8:=sSp (F (G qL3)) s984 q985
lemma s987:SF db 3679 9:=a3 (N (G (I qV10))) (sW 3007 (G (F (E qL2))) (O (G (E qL3))) s487)
set_option maxHeartbeats 0 in
lemma s988:SF bZ 3679 9:=pS (E (G qI9)) (O (E (G qA12))) (H s987 a6)
set_option maxHeartbeats 0 in
lemma q989:RF bZ 3935 9 [aI]:=pR (E (G qI9)) (O (E (F qA11))) (H s986 a6)
lemma s990:SF bZ 3935 9:=sSp (N (G (E qL3))) s988 q989
set_option maxHeartbeats 0 in
lemma q991:RF aE 3935 10 [4032]:=pR (I (F qI2)) (N (E (F qA11))) (H s990 a6)
lemma s992:SF aE 3935 10:=sSp (I (E (G qL0))) (sM 3933 (E (E qL3)) s967) q991
set_option maxHeartbeats 0 in
lemma q993:RF aE 4063 10 [aK]:=pR (I (F qI2)) (O (I (F qA11))) (H s980 a6)
lemma s994:SF aE 4063 10:=sSp (F (E (E qL0))) s992 q993
lemma s995:SF dN 4095 7:=a3 (O (E (I qV10))) s950
set_option maxHeartbeats 0 in
lemma q996:RF cQ 4095 8 [aC]:=pR (I (I qI9)) (N (E (G qA12))) (H s995 a6)
lemma s997:SF cQ 4095 8:=sSp (F (F (I qL2))) s658 q996
lemma s998:SF dB 4095 8:=a3 (N (E (I qV10))) s997
lemma s999:SF aU 4095 8:=a3 (O (I (I qV10))) s920
lemma s1000:SF eo 4095 5:=a3 (N (I (I qV10))) s660
lemma s1001:SF fe 4095 5:=a3 (O (F (I qV10))) s660
lemma s1002:SF de 4095 5:=a3 (N (F (I qV10))) s913
lemma s1003:SF ev 4095 5:=a3 (O (G (F qV10))) s913
set_option maxHeartbeats 0 in
lemma q1004:RF aE 4095 10 [aT,aD,4032,aC]:=pR (I (F qI2)) (I (G qA12)) (H s995 (H s950 (H s997 (H s998 (H s999 (H s1000 (H s1001 (H s1002 (H s1003 (H s923 (H s948 (H s949 a6))))))))))))
lemma q1005:RF aE 4095 10 [aD,4032,aC]:=rSp (I (F (I qL2))) s994 q1004
lemma q1006:RF aE 4095 10 [4032,aC]:=rSp (G (F (F qL2))) s977 q1005
lemma q1007:RF aE 4095 10 [aC]:=rSp (G (G (F qL2))) s967 q1006
lemma s1008:SF aE 4095 10:=sSp (F (F (I qL2))) s964 q1007
lemma s1009:SF dn 4095 10:=a3 (N (G (F qV10))) s960
lemma s1010:SF bY 4095 10:=a3 (O (E (F qV10))) s960
lemma s1011:SF bU 4095 10:=a3 (N (E (F qV10))) s960
set_option maxHeartbeats 0 in
lemma s1012:SF bG 3007 10:=pS (I (I qI5)) (F (G qA12)) (H (sW 3007 (G (F (E qL2))) (E (I (G qL1))) s487) a6)
set_option maxHeartbeats 0 in
lemma s1013:SF aJ 3007 10:=pS (F (E qI7)) (O (G (E qA12))) (H s1012 a6)
set_option maxHeartbeats 0 in
lemma q1014:RF aJ 4031 10 [aH]:=pR (F (E qI7)) (N (G (E qA12))) (H s747 a6)
lemma s1015:SF aJ 4031 10:=sSp (F (I (G qL2))) s1013 q1014
lemma s1016:SF da 3071 9:=a3 (O (I (F qV10))) s942
set_option maxHeartbeats 0 in
lemma q1017:RF aJ 3071 10 [aG]:=pR (F (E qI7)) (O (E (E qA12))) (H s1016 a6)
lemma s1018:SF aJ 3071 10:=sSp (E (F (E qL2))) s1013 q1017
lemma s1019:SF bG 2815 9:=a3 (N (I (F qV10))) s417
set_option maxHeartbeats 0 in
lemma q1020:RF bG 3839 9 [aH]:=pR (I (I qI5)) (N (E (E qA12))) (H s794 a6)
lemma s1021:SF bG 3839 9:=sSp (G (G (E qL2))) s1019 q1020
set_option maxHeartbeats 0 in
lemma s1022:SF aJ 3835 10:=pS (F (E qI7)) (I (E qA12)) (H s392 a6)
set_option maxHeartbeats 0 in
lemma q1023:RF aJ 3839 10 [258048]:=pR (F (E qI7)) (F (E qA12)) (H s1021 a6)
lemma s1024:SF aJ 3839 10:=sSp (I (G (E qL2))) s1022 q1023
lemma s1025:SF bG 3455 9:=a3 (O (F (F qV10))) s417
set_option maxHeartbeats 0 in
lemma q1026:RF bG 3967 9 [aZ]:=pR (I (I qI5)) (O (G (I qA12))) (H s768 a6)
lemma s1027:SF bG 3967 9:=sSp (E (F (G qL2))) s1025 q1026
lemma s1028:SF eb 3963 9:=a3 (N (F (F qV10))) s375
lemma s1029:SF 33285996544 3903 10:=a3 (O (O (G qV11))) (sW 1983 (G (I (G qL1))) (E (I (G qL1))) s215)
set_option maxHeartbeats 0 in
lemma s1030:SF 33294123008 3903 10:=pS (O qI11) (N (G (I qA12))) (H s1029 a6)
set_option maxHeartbeats 0 in
lemma s1031:SF dM 3899 10:=pS (I (I qI7)) (E (I qA12)) (H (sM 3899 (I (E qL3)) s1030) a6)
set_option maxHeartbeats 0 in
lemma q1032:RF dM 3963 10 [aG]:=pR (I (I qI7)) (I (I qA12)) (H s1028 a6)
lemma s1033:SF dM 3963 10:=sSp (F (E qL3)) s1031 q1032
set_option maxHeartbeats 0 in
lemma s1034:SF aJ 3963 10:=pS (F (E qI7)) (F (I qA12)) (H s1033 a6)
set_option maxHeartbeats 0 in
lemma q1035:RF aJ 3967 10 [258048]:=pR (F (E qI7)) (F (E qA12)) (H s1027 a6)
lemma s1036:SF aJ 3967 10:=sSp (F (F (G qL2))) s1034 q1035
lemma s1037:SF cW 4095 7:=a3 (N (O (G qV11))) s950
lemma s1038:SF 15036113792 4095 7:=a3 (N (G qV11)) s950
lemma s1039:SF dz 4095 5:=a3 (O (E qV11)) s953
lemma s1040:SF aS 4095 5:=a3 (N (E qV11)) s660
set_option maxHeartbeats 0 in
lemma s1041:SF eZ 4095 8:=pS (E (G qI8)) (O (G (F qA12))) (H s1039 (H s1002 (H s914 (H s1040 a6))))
lemma s1042:SF dq 4095 5:=a3 (O (I qV11)) s913
lemma s1043:SF er 4095 5:=a3 (N (I qV11)) s660
set_option maxHeartbeats 0 in
lemma q1044:RF aJ 4095 10 [aK,aI,aH,aG]:=pR (F (E qI7)) (N (G (F qA12))) (H s995 (H s1037 (H s1038 (H s1041 (H s1042 (H s660 (H s1043 a6)))))))
lemma q1045:RF aJ 4095 10 [aI,aH,aG]:=rSp (G (I qL3)) s1036 q1044
lemma q1046:RF aJ 4095 10 [aH,aG]:=rSp (E (I qL3)) s1024 q1045
lemma q1047:RF aJ 4095 10 [aG]:=rSp (I (I qL3)) s1018 q1046
lemma s1048:SF aJ 4095 10:=sSp (F (I qL3)) s1015 q1047
lemma s1049:SF d4 4095 7:=a3 (O (F qV11)) s950
lemma s1050:SF eA 4095 8:=a3 (N (F qV11)) s917
abbrev L1051:W (ℕ×ℕ):=[(aY,11),(fh,11),(bC,11),(33806219200,11),(aE,11),(dn,11),(bY,11),(bU,11),(aJ,11),(d4,8),(cW,8),(cK,9),(eA,9),(eG,6)]
def I1051:W J:=[⟨4032,0x7fffe000000000000000fff,f9,0x7fffe000000000000000870,ga,gb,0x1000040041000000000,0,0x1000040041000000000,0x40041001000041041041⟩,⟨258048,gc,ge,gf,gg,gh,0x40000040000001000000,0,0x40000040000001000000,0x1041001041040041041⟩,⟨aD,gi,gj,gk,gl,gm,0x40040000000000040001,0,0x40040000000000040001,0x1001041041041001040⟩,⟨aC,gn,gp,gq,gr,gt,0x1001000040000000,0,0x1001000040000000,0x41040040041001041041⟩,⟨aT,0x1fffe0000000000000000000000000000000001fff800000000000000,0x1c0e01c0700f0701c03801c03c0700701c1e3c411080211404840,0x1fffe00000000000000000000000000000000001c3800000000000000,0x1ffffc0e01c0700f0701c03801c03c0700701c01c3c11080211404840,0x1c0e01c0700f0701c03801c03c0700701c0000411080211404840,0,0,0,0x41041041041041041041⟩,⟨1090785344,gu,gv,gw,gx,gy,0x40040000040041001041,0,0x40040000040041001041,0x1001041001000040000⟩,⟨2181570688,gz,gA,gB,gC,gD,0x1001000000000000040,0,0x1001000000000000040,0x40040041041041041001⟩,⟨4363141376,gE,gF,gG,gH,gI,0x40040000000001000,0,0x40040000000001000,0x41001001041041040041⟩,⟨8726282752,gJ,gK,gL,gM,gN,0x40000000000000000000,0,0x40000000000000000000,0x1041041041041041041⟩,⟨17452565504,gO,gP,gQ,gR,gS,0x1001040001000000000,0,0x1001040001000000000,0x40040001040041041041⟩,⟨34905131008,gT,gU,gV,gW,gX,0x40001001000000040000,0,0x40001001000000040000,0x1040040041041001041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI1051:I1051=l5 aA dx L1051 (B 4095):=by rfl
abbrev f1051 (k:ℕ) (q:aa×g7):aa:=!l8 aA dx dX cS ex k q.1 q.2.ls q.2.pz q.2.ws
abbrev r1051:W g7:=u4 cS ex 0x9e49259628a28a28a28a2 13 [aQ,aH,aZ,aI,aK,aG,aT,aC,aD,258048,4032] aA I1051
lemma c1051:d8 aA dx dX cS ex 0x9e49259628a28a28a28a2 13 L1051=AC:=b4 (G (E qI0)) (by decide +kernel)
abbrev o1051k:W (aa×g7):=(r1051).flatMap (fun s=>t6 aA cS ex 12 (AC,s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_0:((o1051k).take 4).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_1:(((o1051k).drop 4).take 8).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_2:(((o1051k).drop 12).take 6).all (f1051 12)=AC:=by decide +kernel
abbrev o1051s_3k:W (aa×g7):=(((o1051k).drop 18).take 1).flatMap (t6 aA cS ex 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_3a_0:((o1051s_3k).take 23).all (f1051 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_3a_d1:((o1051s_3k).drop 23).all (f1051 11)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_3a:(o1051s_3k).all (f1051 11)=AC:=U1 o1051s_3a_0 o1051s_3a_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_3:(((o1051k).drop 18).take 1).all (f1051 12)=AC:=jW aA dx dX cS ex 9 (((o1051k).drop 18).take 1) (by decide +kernel) o1051s_3a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_4:(((o1051k).drop 19).take 7).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_5:(((o1051k).drop 26).take 2).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_6:(((o1051k).drop 28).take 18).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s_d7:((o1051k).drop 46).all (f1051 12)=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051s:(o1051k).all (f1051 12)=AC:=U1 o1051s_0 (C8 o1051s_1 (C8 o1051s_2 (C8 o1051s_3 (C8 o1051s_4 (C8 o1051s_5 (C8 o1051s_6 o1051s_d7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1051:(r1051).all (fun s=>!l8 aA dx dX cS ex 13 AC s.ls s.pz s.ws)=AC:=N7 aA dx dX cS ex 10 r1051 (by decide +kernel) o1051s
lemma q1051:RF aA 4095 13 [aQ,aH,aZ,aI,aK,aG,aT,aC,aD,258048,4032]:=pRL hI1051 c1051 (H s932 (H s933 (H s960 (H s961 (H s1008 (H s1009 (H s1010 (H s1011 (H s1048 (H s1049 (H s1037 (H s917 (H s1050 (H s923 a6)))))))))))))) o1051
lemma q1052:RF aA 4095 13 [aH,aZ,aI,aK,aG,aT,aC,aD,258048,4032]:=rSp (F (I (F qL2))) s899 q1051
lemma q1053:RF aA 4095 13 [aZ,aI,aK,aG,aT,aC,aD,258048,4032]:=rSp (I (I qL3)) s857 q1052
lemma q1054:RF aA 4095 13 [aI,aK,aG,aT,aC,aD,258048,4032]:=rSp (G (F qL3)) s825 q1053
lemma q1055:RF aA 4095 13 [aK,aG,aT,aC,aD,258048,4032]:=rSp (E (I qL3)) s812 q1054
lemma q1056:RF aA 4095 13 [aG,aT,aC,aD,258048,4032]:=rSp (G (I qL3)) s792 q1055
lemma q1057:RF aA 4095 13 [aT,aC,aD,258048,4032]:=rSp (F (I qL3)) s767 q1056
lemma q1058:RF aA 4095 13 [aC,aD,258048,4032]:=rSp (I (F (I qL2))) (sW 4063 (E (F qL3)) (I (F qL3)) s311) q1057
lemma q1059:RF aA 4095 13 [aD,258048,4032]:=rSp (F (F (I qL2))) s709 q1058
lemma q1060:RF aA 4095 13 [258048,4032]:=rSp (G (F (F qL2))) s581 q1059
lemma q1061:RF aA 4095 13 [4032]:=rSp (E (F (I qL2))) s479 q1060
lemma q1062:RF aA 4095 13 []:=rSp (G (G (F qL2))) s371 q1061
lemma s1063 : SF aA 4095 13 :=i6 q1062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s_dup2_13 : U 1073741823 (B 4095) 13 := a3 (f:=aA) (g:=B 4095) (e:=[(0,30),(1,31),(2,32),(3,33),(4,34),(5,35)]) (by decide +kernel) s1063
set_option maxHeartbeats 0 in
lemma s1064:SF bN 4062 14:=pS (N qI11) (E (F qA12)) (H (sM 4062 (F (F qL3)) s311) a6)
set_option maxHeartbeats 0 in
lemma q1065:RF bN 4063 14 [63]:=pR (N qI11) (I (F qA12)) (H (c5 (c:=B 4095) (by decide +kernel) s1063) a6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s_full_aone : U bN (B 4063) 14 := i6 (c4 63 (d:=B 4062) (by decide +kernel) (o8 [] s1064) q1065)
set_option maxHeartbeats 0 in
lemma q1066:RF bN 4095 14 [aT]:=pR (N qI11) (F (F qA12)) (H s_dup2_13 a6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s_full_all : U bN (B 4095) 14 := i6 (c4 aT (d:=B 4063) (by decide +kernel) (o8 [] s_full_aone) q1066)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY : d0 c9 14 := d6 (c5 (c:=B 4095) (by decide +kernel) s_full_all)
end Cert
lemma lU:y8 (Mq.map (fun p=>(i0:ℕ).testBit (6*p.1.val+p.2.val)))=i0:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Dz g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11566281994:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (11566281994:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124896__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ec:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,10]⟩,⟨.or,[0,12]⟩,⟨.or,[6,13]⟩,⟨.or,[2,9]⟩,⟨.or,[11,14]⟩,⟨.or,[14,15]⟩,⟨.or,[8,10]⟩,⟨.or,[3,7]⟩,⟨.or,[4,15]⟩,⟨.or,[1,15]⟩,⟨.and,[16,20]⟩,⟨.and,[17,19]⟩,⟨.or,[22,23]⟩,⟨.and,[18,21]⟩,⟨.or,[24,25]⟩],26⟩
theorem pN:PEqualNP.MetaComplexity.FanInTwo Ec:=by
 intro g hg
 simp only [Ec,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124896__k15_aux
open PEqualNP.Outside.V_meta_124896__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124896__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11566281994 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11566281994 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ec, pN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => pT C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
