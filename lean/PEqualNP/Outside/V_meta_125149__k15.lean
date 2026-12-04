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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
namespace PEqualNP.Outside.V_meta_125149__k15_aux
open Bool renaming rec → AA, true → AB, false → AC, and_left_comm → BA, and_assoc → BC, and_self → BJ, toNat_true → BK, or_true → BV
open Nat renaming rec → AD, zero_lt_succ → AF, testBit_mod_two_pow → AM, testBit_div_two_pow → AN, succ_lt_succ → AU, testBit_shiftRight → BB, le_succ_of_le → BP, pow_mul → BQ, zero_or → BR, xor_assoc → BT, mul → BU, pred → BW, pow → BX
open List renaming rec → AE, toFinset_cons → AG, range → AH, eq_nil_of_length_eq_zero → AI, any_map → AP, any_eq_false → AQ, getD_cons_zero → AV, getD_cons_succ → AW, map_append → AY, append_of_mem → AZ, getElem?_eq_none → BD, mem_append_right → BE, mem_flatMap → BF, filter_cons → BG, perm_middle → BH, mem_singleton → BO, getElem?_map → BS
open Finset renaming insert_eq_of_mem → AJ, disjoint_empty_right → AK, union_subset_union_right → AL, mem_image_of_mem → AO, filter_insert → AR, singleton_injective → AS, mem_union → AT, empty_subset → AX, insert_erase → BL, notMem_empty → BM, insert_comm → BN
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(AC=AB)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=AB)=(a=AB\/b=AB):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=AB)↔(a=AB/\b=AB):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=AB)=(a=AB/\b=AB):=Bool.and_eq_true a b
lemma ai:(!AB)=AC:=rfl
lemma aj:(!AC)=AB:=rfl
lemma ak(b:Bool):(AB&&b)=b:=Bool.true_and b
lemma al(b:Bool):(AC&&b)=AC:=Bool.false_and b
lemma an(b:Bool):(AB||b)=AB:=Bool.true_or b
lemma ao(b:Bool):(AC||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&AB)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=AC:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&AC)=AC:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AB)↔∀x∈l,p x=AB:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AB↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=AB↔∃x∈l,p x=AB:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AB:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=AB)=(b=AC):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=AC:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=AC↔b≠AB:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k8:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k8 k (nu - 1) (insert z av))
def n2:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n2 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n2 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n2 u (un - 1) (insert z d) av)
def Fz (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r3 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fz bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r3 bop uop AC s z s'/\i9 nu zs s') \/
   (0 < nu/\r3 bop uop AB s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma C0 {k d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av) (f:d<=nu2) :
  k8 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma O6 {k n d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k8 bop uop goal n nu2 av:=by
 have h1:k8 bop uop goal k nu2 av:=C0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma E1 {k nu:ℕ} {av1 av2:ad α} (h:k8 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma V8 {u un:ℕ} {d av1 av2:ad α}
  (h:n2 bop uop u un d av1) (f:av2 ⊆ av1):n2 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ey {u un m mn:ℕ} {d av:ad α}
  (hr:n2 bop uop u un d av) (hb:k8 bop uop goal m mn av) :
  k8 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C0 (E1 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ej {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av) :
 n2 bop uop (u+1) un d av:=inl h
lemma El {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n2 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Em {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n2 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Eg {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n2 bop uop u un h s) (hs:r3 bop uop isU s z s') :
  n2 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using V8 (El hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using V8 (Em hr ha hz) (ce z e)
lemma Eh {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ew {k nu:ℕ} {av:ad α} (h:k8 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,BP e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BP e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AJ hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BL g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BP e,t,sub,Eh i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AJ hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BL g] using i
lemma Eb {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,E1 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,E1 hb f⟩)
lemma o8 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma We (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Wf (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma W4 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o8 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o8 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def H9 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fz bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H9 bop uop AC ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\H9 bop uop AB ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o5 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Wk {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o8 (o5 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o8 (o5 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Xk {k j:ac} {s0 s1 g3:ad ℕ} {z1 z2:ℕ}
  (h1:r3 bop uop k s0 z1 s1) (h2:r3 bop uop j s1 z2 g3)
  (v:¬ H9 bop uop j z1 s1 z2 g3) :
  (∃ s' ⊆ s0,r3 bop uop k s' z1 g3) \/
  (z2 < z1/\∃ sm,r3 bop uop j s0 z2 sm/\r3 bop uop k sm z1 g3):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BL q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact AL cr
   . intro hm;exact i (hs0 ▸ (AL (d ▸ cr)) hm)
   . ext x;simp only[AT,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,BN]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[AT];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (AL (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,BN]
def E9:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E9 xs ys)
 | _,_=>False
lemma Wj (d:W ℕ) {xs ys:W ℕ} (h:E9 xs ys) :
  E9 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Xw:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E9 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AI e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AI h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def r9 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r3 bop uop AC s0 z sm/\r9 bop uop un zs sm s) \/
   (0 < un/\r3 bop uop AB s0 z sm/\r9 bop uop (un - 1) zs sm s)
lemma Wu {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g3:ad ℕ}
  (h1:r9 bop uop u1 p s0 s1) (h2:r9 bop uop u2 q s1 g3) :
  r9 bop uop (u1+u2) (p++q) s0 g3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xl {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g3:ad ℕ} {z:ℕ}
  (h1:r9 bop uop un p s0 s1) (h2:r3 bop uop isU s1 z g3) :
  r9 bop uop (un+isU.toNat) (p++[z]) s0 g3:=by
 apply Wu h1
 cases isU with
 | false=>exact ⟨g3,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g3,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Vx {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r9 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Wg {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r9 bop uop un p s0 s) :
  n2 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g3:ad ℕ),
   n2 bop uop u un0 e s1->r9 bop uop un1 p s1 g3 ->
   n2 bop uop (u+p.length) (un0+un1) e g3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g3 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g3 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Eg hr i;have d:=ih (u+1) un0 un1 sm g3 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Eg hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g3 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Wa:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r9 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r9 bop uop d L f e/\r3 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma Ws {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ E9 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r9 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n9 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r3 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    H9 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:H9 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Wa prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Xk zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n2 bop uop prev_rev.reverse.length zf ze s' :=
        V8 (Wg hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:k8 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Eb w
       have zi:k8 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C0 (Ey zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ew zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Eh (Vx u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E9 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Wj prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r9 bop uop (h+n.toNat) (l++[z2]) s0 d:=Xl x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Xo {k nu:ℕ} {g:ad ℕ} (h:k8 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ew h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Xw t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Ws hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aI {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aY {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma x7 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 aI L f c h1 h2
lemma l4 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 aY L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aK {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma N1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Fu {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=AZ hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=AZ ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma t0 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g4 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def c0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma P1 (x l:ℕ):c0 x l=(x/64^l) % 64:=by
 unfold c0;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p5 (x:ℕ):c0 x 0=x % 64:=by rw[P1];simp
lemma p4 (x l:ℕ):c0 x (l+1)=c0 (x/64) l:=by
 rw[P1,P1,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):c0 (x&&&y) l=c0 x l&&&c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p6 (x y l:ℕ):c0 (x|||y) l=c0 x l|||c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma W1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l+c0 y l < 64) ->
  x+y < 64^L/\∀ l < L,c0 (x+y) l=c0 x l+c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p5] using d 0 (AF L)
  have e:∀ l < L,c0 (x/64) l+c0 (y/64) l < 64:=fun l hl=>by
   simpa[p4] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p5,p5,p5,g]
    | succ l=>rw[p4,p4,p4,h];exact f l (dc hl)
lemma m0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 y l<=c0 x l) ->
  x - y < 64^L/\∀ l < L,c0 (x - y) l=c0 x l - c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p5] using g 0 (AF L)
  have d:∀ l < L,c0 (y/64) l<=c0 (x/64) l:=fun l hl=>by
   simpa[p4] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c0 b l<=c0 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p5] using h 0 (AF k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p4] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p5,p5,p5,f]
  | succ l=>rw[p4,p4,p4,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l5 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l5 K rest
lemma u6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c0 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AM,AM]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AN,AN,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,AM,AM] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,AN,AN] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p5];exact h0
    | succ l=>rw[p4];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p5] using h 0 (AF L),
     fun l hl=>by simpa[p4] using h (l+1) (AU hl)⟩
lemma N3 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l5 K d < 64^d.length /\
  ∀ l < d.length,c0 (l5 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l5;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p5];simp only[AV];omega
    | succ l =>
     rw[p4];have g:((32+K - p.2)+64*l5 K e)/64=l5 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Z6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma P5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yd {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xb {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Xn {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Ye {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Yj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o2 n
lemma X1 (L:ℕ):o2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o2;rw[cn,co];omega
lemma H2 (L l:ℕ) (hl:l < L):c0 (o2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o2
  cases l with
  | zero=>rw[p5];omega
  | succ l =>
   rw[p4];have d:(1+64*o2 L)/64=o2 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Vz (L:ℕ):f8 L=32*o2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 o2;rw[ih];omega
lemma Xf (L:ℕ):shiftRight (f8 L) 5=o2 L:=by
 change (f8 L)>>>5=o2 L;rw[Nat.shiftRight_eq_div_pow,Vz];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma I5 (x y l:ℕ):c0 (x^^^y) l=c0 x l^^^c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fh {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Er:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l=c0 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p5] using d 0 (AF L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p4] using d (l+1) (AU hl))
  omega
lemma Yk {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Yt {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma X4 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma X0 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact X4 (a&&&b) a
lemma Es (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact X0 b a
end BitPacked
section MaskOps
def e9 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fr (M a b:ℕ):e9 M a b=e9 M b a:=by
 simp[e9,bo,bl,Finset.pair_comm]
lemma r8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma I0 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma A3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma En {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j7 M' av (a&&&M')) (hb:j7 M' av (b&&&M'))
  (hz:z ∈ e9 M a b) :
  j7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e9 M' a' b'):=by
 simp only[e9,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r8];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,A3 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,A3 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Eo {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j7 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[I0 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g1 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dy {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e9 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=AB)).card<=zs.length /\
    k8 (e9 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=AC:=by
   cases h:g1 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=AB)=∅:=by
   ext x;simp only[bi,bj,BM,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=AB)).card <=
      (d.filter (fun w=>g1 M' w=AB)).card +
      (if g1 M' a=AB then 1 else 0)+(if g1 M' b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=AB))
      (d.filter (fun w=>g1 M' w=AB))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=AB)).card <=
       (if g1 M' a=AB then 1 else 0)+(if g1 M' b=AB then 1 else 0):=by
      rw[AR,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=AB)).card =
      (d.filter (fun w=>g1 M' w=AB)).card+(if g1 M' z=AB then 1 else 0):=by
     rw[AR];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=AB->g1 M' b=AB->g1 M' z=AB:=by
     intro j l;rw[u7] at j l ⊢;simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=AB\/g1 M' b=AB\/g1 M' z=AB
    . have i:j7 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r8,h0];left;simp
           . rw[t6,h0,BR];exact p
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r8,h1,bo,bn,cm];exact p
           . rw[t6,h1,bl,A3 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r8,h0];left;simp
           . rw[t6,h0,cs];exact k
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r8,h1,bn,cm];exact k
           . rw[t6,h1,A3 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=AC:=df.mpr j;have hfb':g1 M' b=AC:=df.mpr l;have hfz':g1 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases En av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u7,u7,I0 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BT] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BT] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=AB)).card <=
      (d.filter (fun w=>g1 M' w=AB)).card+(if g1 M' a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=AB then {a} else ∅)
      (d.filter (fun w=>g1 M' w=AB))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=AB)).card =
      (d.filter (fun w=>g1 M' w=AB)).card+(if g1 M' a=AB then 1 else 0):=by
     rw[AR,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=AB
    . have i:j7 M' av (z&&&M'):=by
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C0 hb' (by omega)⟩
    . rcases Eo z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def x5:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x5 l
lemma Y5 (l:W ac) (i:ℕ):(x5 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[x5]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x5,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[x5];cases b
   . simp
   . simp;omega
lemma Q4 (w p:ℕ):beq (land w (BX 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.1)) 0)) d
def r6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.2)) 0)) d
lemma dM (d:W (ℕ×ℕ)) (w:ℕ):r7 d w=x5 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (r7 tl w))) (BU 2 (r7 tl w)) (beq (land w (BX 2 pq.1)) 0)=_;rw[Q4,ih,bL,x5];cases w.testBit pq.1<;>simp
lemma dL (d:W (ℕ×ℕ)) (w:ℕ):r6 d w=x5 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (r6 tl w))) (BU 2 (r6 tl w)) (beq (land w (BX 2 pq.2)) 0)=_;rw[Q4,ih,bL,x5];cases w.testBit pq.2<;>simp
lemma Ff {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma t5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[dM,Y5,Ff]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[dL,Y5,Ff]
lemma bF (d:W (ℕ×ℕ)) (a b:ℕ):r7 d (a&&&b)=r7 d a&&&r7 d b:=by
 apply aw;intro r;rw[ar,t5,t5,t5];split_ifs<;>simp
lemma bY (d:W (ℕ×ℕ)) (a b:ℕ):r7 d (a|||b)=r7 d a|||r7 d b:=by
 apply aw;intro r;rw[au,t5,t5,t5];split_ifs<;>simp
lemma bD (d:W (ℕ×ℕ)) (a b:ℕ):r6 d (a&&&b)=r6 d a&&&r6 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma bM (d:W (ℕ×ℕ)) (a b:ℕ):r6 d (a|||b)=r6 d a|||r6 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma bG {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  r7 d (M^^^a)=(2^d.length - 1)^^^r7 d a:=by
 apply aw;intro r;rw[ay,ax,t5,t5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma bE {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  r6 d (M^^^a)=(2^d.length - 1)^^^r6 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def I7 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Y8 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Y8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Y8 (p,q)).map fun q=>(p,q))
lemma W9 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t9 M d cells<->pq ∈ I7 M d cells:=by
 simp only[t9,I7,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Y8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Y0 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t9 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[W9] at e;simp only[I7,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i0 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive o4 where
 | nil:o4
 | cons:J->ℕ->o4->o4
inductive e7 where
 | nil:e7
 | cons:J->ℕ->ℕ->e7->e7
inductive d7 where
 | nil:d7
 | cons:J->ac->ℕ->d7->d7
section FastEval
def h9 (n:ℕ) (f:ℕ->ac):ac:=f n
def M3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):h9 n f=f n:=rfl
lemma Ak {α:Type} (n:ℕ) (f:ℕ->α):M3 n f=f n:=rfl
lemma f0 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma B1 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (ble s ls)) AB (beq b ls)) AB (beq a ls)) AB (beq ls 0)
def B3 (ls a s:ℕ):ac:=AA (AA (AA AB AC (ble s ls)) AB (beq a ls)) AB (beq ls 0)
lemma bH (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=AB:=by
 unfold i3;simp only[g4];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aT (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B3 ls a s=AB:=by
 unfold B3;simp only[g4];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o9 (ls a b s:ℕ):i3 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[g4]
 by_cases h0:beq ls 0=AB
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=AB
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=AB
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=AB:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e8 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def c9 (d:ac) (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e8 d w) ih) ws
lemma A8 (d:ac):c9 d []=0:=rfl
lemma o6 (d:ac) (w:J) (ws:W J):c9 d (w::ws)=(e8 d w)|||c9 d ws:=rfl
lemma A4 (d:ac) (l1 l2:W J):c9 d (l1++l2)=c9 d l1|||c9 d l2:=by
 induction l1 with
 | nil=>simp[A8]
 | cons x xs ih=>simp[o6,ih,bk]
lemma X7 (d:ac) (l:W J):c9 d l.reverse=c9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,A4,ih,o6,o6,A8,cs,bl]
lemma m1 (d:ac) (ws:W J) (r:ℕ) :
  (c9 d ws).testBit r=ws.any (fun w=>(e8 d w).testBit r):=by
 induction ws with
 | nil=>simp[A8]
 | cons w ws ih=>simp[o6,ih]
def a7 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b5 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def F1 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=F1 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g3::_=>lor (e8 d w2) g3::e
  | _,[]=>[0]
lemma Zf (d:ac):∀ ws:W J,
  F1 d ws=match ws with | []=>[] | _::tl=>c9 d tl::F1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F1
   simp only[ih];rfl
lemma m7 (ws:W J):a7 ws=c9 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (c9 AC ws);rw[ih]
lemma j6 (ws:W J):b5 ws=c9 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b5 ws)=lor w.s1 (c9 AB ws);rw[ih]
def r5:W J->o4
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (r5 tl)
def f4:W J->e7
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (a7 tl) (f4 tl)
def E8 (l:o4):W J:=o4.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l8 (l:e7):W J:=e7.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma W8 (ws:W J):E8 (r5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E8 (r5 tl)=w::tl;rw[ih]
lemma j2 (ws:W J):l8 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l8 (f4 tl)=w::tl;rw[ih]
def Aj (ws:W J) (k:ℕ->e7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma P7 (ws:W J) (k:ℕ->e7->ac) :
  Aj ws k=k (a7 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a7 l) (b5 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d7
 | []=>.nil
 | w::tl=>.cons w (ck w) (b5 tl) (f5 ck tl)
def k9 (l:d7):W J:=d7.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m8 (ck:J->ac) (ws:W J):k9 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f5 ck tl)=w::tl;rw[ih]
def Ag (pz h:ℕ) (ws:W J) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma P2 (pz d:ℕ) (ws:W J) (k:ℕ->d7->ac) :
  Ag pz d ws k=k (a7 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       AA
        (k h g (.cons w AC e tl))
        (k h g (.cons w AB e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (a7 l) (b5 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Y7 (ws:W J) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Fi (ws:W J) (k:ℕ->d7->ac) :
  Y7 ws k=k (a7 ws) (f5 (fun _=>AC) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl))
    l k2=k2 (a7 l) (b5 l) (f5 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Q3 (ws:W J) (k:ℕ->o4->ac):ac :=
 AE (motive:=fun _=>(ℕ->o4->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P6 (ws:W J):∀ k,Q3 ws k=k (a7 ws) (r5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Q3 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e5:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e5 tl
lemma I4 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma O8 (l1 l2:W J):e5 (l1++l2)=(f6 l1&&&f6 l2)|||e5 l1|||e5 l2:=by
 induction l1 with
 | nil=>simp[f6,e5]
 | cons w tl ih =>
  simp only[ci,e5,f6,I4,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e5 tl).testBit r<;>cases (e5 l2).testBit r<;>rfl
lemma O3 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,I4,ih];simp[f6,bl]
lemma Y2 (l:W J):e5 l.reverse=e5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,O8,O3,ih];simp only[f6,e5,cs,Nat.and_zero];rw[bo,bl]
lemma Y3 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma H4 (ws:W J) (r:ℕ) :
  (e5 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e5,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=AB:=by
     rw[Y3,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=AB:=by
     rw[Y3,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t7 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W J):∀ s d k,
  t7 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e5 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t7,f6,e5]
 | cons w tl ih =>
  intro s d k;change t7 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,e5,i7,i2];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e5 tl).testBit r<;>rfl
def Fs (ws:e7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ym (ws:e7):∀ s d k,Fs ws s d k=t7 (l8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m9 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def x9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o3 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>x9 d w|||o3 d tl
lemma O0 (d:ℕ) (l1 l2:W J) :
  o3 d (l1++l2)=o3 d l1|||o3 d l2:=by
 induction l1 with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih,bk]
lemma W7 (d:ℕ) (l:W J):o3 d l.reverse=o3 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O0,ih];simp[o3,bl]
lemma Xr (d:ℕ) (ws:W J) (r:ℕ) :
  (o3 d ws).testBit r=ws.any (fun w=>(x9 d w).testBit r):=by
 induction ws with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih]
def o7 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma O7 (d:ℕ) (ws:W J):∀ e k,
  o7 d ws e k=(ws.all (m9 d)&&k (e|||o3 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o7,o3]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (o7 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o7 d tl (lor e w.a0) k) (o7 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g4,ih,all_cons,m9,x9,o3,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def J0 (d:ℕ) (ws:e7) (e:ℕ) (k:ℕ->ac):ac:=e7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Yl (d:ℕ) (ws:e7):∀ e k,J0 d ws e k=o7 d (l8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (J0 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (J0 d tl (lor e w.a0) k) (J0 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l6 (f:ℕ) (ws:W J):ac:=t7 ws 0 0 fun _ d=>let e:=xor f d;o7 e ws 0 fun g=>beq g f
lemma I3 (d:ℕ) (ws:W J) :
  l6 d ws=(ws.all (m9 (d^^^e5 ws))&&beq (o3 (d^^^e5 ws) ws) d):=by
 unfold l6;rw[u9,O7];simp
def X2 (k h g f:ℕ) (i j:W J) (e:e7):ac :=
 t7 i g 0 fun s1 d1 =>
 t7 j s1 d1 fun g3 d2 =>
 Fs e g3 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o7 d i l fun c1 =>
    o7 d j c1 fun c2 =>
    J0 d e c2 fun c3=>beq c3 k
   AA
    (AA AC (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def B4 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AB (beq (lor o1 ks0) e)) AB (beq (lor o0 ka0) e)) AB (beq (lor o0 ks0) e)
def e6 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma N2 (g:ℕ) (nw:J) (e f:W J) (d:e7) :
  X2 g nw.s0 nw.s1 nw.a0 e f d =
   l6 g (nw::e6 e f (l8 d)):=by
 unfold X2;rw[u9,u9,Ym,u9,I3]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e5 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e5 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l8 d))|||e5 (l8 d))) =
   e5 (nw::e6 e f (l8 d)):=by
  simp only[e6,e5,O8,I4,Y2,O3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e5 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e5 f).testBit r <;>
  cases (f6 (l8 d)).testBit r<;>cases (e5 (l8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e5 (nw::e6 e f (l8 d)) from congrArg (g^^^·) i]
 set h:=g^^^e5 (nw::e6 e f (l8 d))
 simp only[g4,Yl,O7,e6,all_cons,all_append,all_reverse,
  m9,x9,o3,O0,W7,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Y6 (ws:d7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Fe (ws:d7):∀ s d k,Y6 ws s d k=t7 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A7 (d:ℕ) (ws:d7) (e:ℕ) (k:ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Fd (d:ℕ) (ws:d7):∀ e k,A7 d ws e k=o7 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (A7 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (A7 d tl (lor e w.a0) k) (A7 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def M8 (j m k l:ℕ) (e:J) (h i:W J) (f:d7):ac :=
 t7 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t7 i s1 d1 fun g3 d2 =>
 Y6 f g3 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (o7 d h (lor g e.s0) fun c1 =>
      o7 d i c1 fun c2 =>
      A7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o7 d h (lor g e.a0) fun c1 =>
      o7 d i c1 fun c2 =>
      A7 d f c2 fun c3=>beq c3 j)
     (o7 d h (lor g e.s1) fun c1 =>
      o7 d i c1 fun c2 =>
      A7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AC (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma z8 (i:ℕ) (nw d:J) (f g:W J) (e:d7) :
  M8 i nw.s0 nw.s1 nw.a0 d f g e =
   l6 i (nw::d::e6 f g (k9 e)):=by
 unfold M8;rw[u9,u9,Fe,u9,I3]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e5 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e5 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k9 e))|||e5 (k9 e))) =
   e5 (nw::d::e6 f g (k9 e)):=by
  simp only[e6,e5,f6,O8,I4,Y2,O3,i2,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e5 f).testBit r<;>cases (f6 g).testBit r<;>cases (e5 g).testBit r <;>
  cases (f6 (k9 e)).testBit r<;>cases (e5 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e5 (nw::d::e6 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e5 (nw::d::e6 f g (k9 e))
 simp only[g4,Fd,O7,e6,all_cons,all_append,all_reverse,
  m9,x9,o3,O0,W7,i7,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def M7 (k h g f:ℕ) (i j:W J) (e:d7):ac :=
 t7 i g 0 fun s1 d1 =>
 t7 j s1 d1 fun g3 d2 =>
 Y6 e g3 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o7 d i l fun c1 =>
   o7 d j c1 fun c2 =>
   A7 d e c2 fun c3=>beq c3 k
  AA
   (AA AC (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma M5 (g:ℕ) (nw:J) (e f:W J) (d:d7) :
  M7 g nw.s0 nw.s1 nw.a0 e f d =
   l6 g (nw::e6 e f (k9 d)):=by
 unfold M7;rw[u9,u9,Fe,u9,I3]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e5 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e5 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k9 d))|||e5 (k9 d))) =
   e5 (nw::e6 e f (k9 d)):=by
  simp only[e6,e5,O8,I4,Y2,O3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e5 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e5 f).testBit r <;>
  cases (f6 (k9 d)).testBit r<;>cases (e5 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e5 (nw::e6 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e5 (nw::e6 e f (k9 d))
 simp only[g4,Fd,O7,e6,all_cons,all_append,all_reverse,
  m9,x9,o3,O0,W7,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Aa (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AE (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (BW v1) (BW v2)) (k1 (BW v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Fj (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Aa d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m9 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AE (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (BW v1) (BW v2)) (k1 (BW v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m9 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BG];have g:(!m9 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g4,↓reduceIte] using this
       . simp only[ci,Nat.beq,g4];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Aa;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (beq z x.tt)) ws
lemma bZ (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (C5 z xs) AB (beq z x.tt)=_;rw[g4,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t8 (d z:ℕ) (ws:W J):ac:=AA (AA (AA AB AC (C5 z ws)) AC (beq z d)) AC (beq z 0)
def n7 (z:ℕ) (ws:W J):ac:=AA (AA AB AC (C5 z ws)) AC (beq z 0)
def n8 (d z:ℕ) (ws:W J):ac:=AA (AA AB AC (C5 z ws)) AC (beq z d)
lemma Fg {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t8 d z ws=AB:=by
 unfold t8;simp only[g4,bZ]
 have b0:beq z 0=AC:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AC:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=AC:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Wh {d z:ℕ} {ws:W J} (h:t8 d z ws=AB) :
  n7 z ws=AB:=by
 unfold t8 at h;unfold n7;simp only[g4] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Wo {d z:ℕ} {ws:W J} (h:t8 d z ws=AB) :
  n8 d z ws=AB:=by
 unfold t8 at h;unfold n8;simp only[g4] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=AE (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k7 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AC) t) ws
lemma Fp (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AB (beq (land a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def y9 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AB (beq (land a.tt nbw) d)) AB (beq (lor na b.tt) d)) AB (beq (land na b.tt) d)) AB (beq aob e)) AB (beq ab e)) nb) AB (beq aob d)) AB (beq ab d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AB (beq (lor (land b.tt c.tt) a.tt) d)) AB (beq (land (lor a.tt c.tt) b.tt) d)) AB (beq (lor (land a.tt c.tt) b.tt) d)) AB (beq (land aob c.tt) d)) AB (beq (lor ab c.tt) d)) AB (beq (lor aob c.tt) d)) AB (beq (land ab c.tt) d)) AB (beq c.tt d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def g8 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w8 (ws:W J):g8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g8 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Ab (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=lor (lor (a7 l) (a7 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       i6 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA AC
          (let h:=sub f a.c;
           AA AC
            (AA AC
             (AD (motive:=fun _=>ac) AC (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) AB
         (AA AC
          (AD (motive:=fun _=>ac) AC (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (t8 k tt ws))
    (beq (land f d) d))
  (B3 ls a.tt tt)
def C3 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AE (motive:=fun _=>W J->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (Ab k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def H8 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o4) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (AA AC (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (E8 l) fun m=>i6 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def I1 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o4) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (AA AC (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (E8 l) fun m=>i6 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n8 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def I2 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o4) (f:W J) (e:ℕ):ac :=
 o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) AB (o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (I1 o n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (H8 n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E6 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o4) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (E8 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (E8 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (AA (n7 tt ws) (n8 z1 tt ws) u)
  AA (AA (AA (AA AC
    (let g:=sub (sub i a.c) b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) AB (AA AC
    (let p:=sub i b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) AB (AA AC
    (let q:=sub i a.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) AB (AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def O9 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o4) (i:W J) (g:ℕ):ac:=o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) AB (o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E6 m s d e f sz pz l ws AB a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E6 m s d e f sz pz l ws AC a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) r [] g)) t i g
def A9 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (l2:e7):ac :=
 let q (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) AB (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   p [] d e
 AA
  (e7.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def w5 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (l1:d7):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) AB (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (k a ka b kb h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   m [] d
 AA
  (d7.rec (motive:=fun _=>ac) AC
   (fun a ka _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def I6 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (k9 j) fun m=>i6 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def I9 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (k9 j) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def C1 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j0 e tt n t h g l a b fun nw=>i6 q (k9 k) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (M8 s h g l d o q k)) (B4 s j h l d.s0 d.a0)) (beq (land i f) f)
def C2 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j1 e tt n u h g l a b fun nw=>i6 q (k9 k) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n8 t tt ws)) (M8 s h g l d o q k)) (B4 s j h l d.s0 d.a0)) (beq (land i f) f)
def Y1 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d7) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (k9 j) fun m=>i6 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Y4 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d7) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (k9 j) fun m=>i6 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n8 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D7 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (I6 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def E0 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (I9 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def N7 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d7) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AC (C1 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AB (AA AC (I6 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def N8 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AC (C2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AB (AA AC (I9 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p0 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AC (Y1 j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (C1 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AB (AA AC (AA AC (C1 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AB (AA AC (I6 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p3 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d7) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AC (Y4 j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (C2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AB (AA AC (AA AC (C2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AB (AA AC (I9 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Ad (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (D7 l e d pz h ws a b j f i k g tt)
       (N7 l e d pz h ws a b b j f i k g tt) kb)
  (AA (N7 l e d pz h ws a b a j f i k g tt)
       (p0 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Ai (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (E0 i m e d pz h ws a b k f j l g tt)
       (N8 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (N8 i m e d pz h ws a b a k f j l g tt)
       (p3 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def X5 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7):ac :=
 let dA:=D7 s o k pz r ws
 let dO:=E0 v s o k pz r ws
 let m (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) AC (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) AB (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) AC (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (dA a b h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   l [] d
 AA
  (d7.rec (motive:=fun _=>ac) AC
   (fun a _ _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (m a e j d))
   l1 [] 0)
  (beq ls 0)
def F2 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d7):ac :=
 AA
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=D7 m h e pz l ws
   let drO:=E0 n m h e pz l ws
   let doA:=Ad m h e pz l ws
   let doO:=Ai n m h e pz l ws
   t7 ws 0 0 fun _ d =>
   Aa (xor m d) ws
    (Ag pz h ws fun _ p=>w5 ls doA doO p)
    (fun v1 =>
     w5 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     w5 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (X5 n m h e ls pz l ws l1d))
  (Ag pz h ws fun _ p =>
   w5 ls (p0 m h e pz AB l ws) (p3 n m h e pz AB l ws) p)
  (beq o m)
def H6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 AA AC
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AC
    (let h:=land l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j0 e tt l o h f n a b fun nw =>
        i6 t (k9 k) fun m=>i6 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (M7 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def H7 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 AA AC
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AC
    (let h:=land l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k9 k) fun m=>i6 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n8 u tt ws))
      (M7 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Z5 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e7):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA AC
    (AA
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l8 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l8 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (AA (n7 tt ws) (n8 zc tt ws) z0)
  AA
   (AA
    (AA AC
     (let y:=sub e b.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    AB
    (AA AC
     (let z:=sub e a.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   AB
   (let h:=lor t l
    AA AC
     (let q:=xor i j
     AA AC
      (AA AC
       (z2 q fun nw r=>AD (motive:=fun _=>ac) AC (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (X2 s j i q o p f))
      (AA (beq (lor h q) s) AB (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A9 ls za zb l2
def J4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d7):ac :=
 AA
  (w5 ls (fun a _ b _=>H6 h e d pz f ws a b)
          (fun a _ b _=>H7 i h e d pz f ws a b) j)
  (Aj ws fun _ l2=>Z5 i h e d ls pz f ws l2)
  (beq g h)
def J5 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e7):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e7) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    AA AC
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l8 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l8 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (AA (n7 tt ws) (n8 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (l6 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA AC
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA AC
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (beq (land e d) d)
 A9 ls y za l2
def P3 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g8 ws;let d:=succ nk;AA (AA AC (Q3 ws fun h l0=>AA AC (AA (O9 j k g e d sz ls pz f ws l0 [] 0) (I2 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AB (v3 i ws)
def P8 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g8 ws;let e:=succ nk;AA (AA AC (AA (AA (AA (Aj ws fun d l2=>AA (C3 h j g d ls pz AB i ws ws []) AB (J5 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Y7 ws fun d l1d=>AA (C3 h j g d ls pz AB i ws ws []) AB (F2 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Y7 ws fun d m=>AA (C3 h j g d ls pz AC i ws ws []) AB (J4 h j g f d ls pz k ws m)) (beq sz e)) (Q3 ws fun d l0=>AA AC (I2 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) AB (v3 l ws)
def w4 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 AC d f ws,fun _ _ ws=>v4 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y9 AC h d f ws,fun _ _ ws=>y9 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(P3 h d i g e (succ (succ k2)) ih0,P8 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j9 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w4 g d e h f k).2 ls pz ws else (w4 g d e h f k).1 ls pz ws
lemma N5 (f e g h d k:ℕ) :
  w4 f e g h d (k+3) =
   (P3 f e h d (shiftRight d 5) (k+2)
    (w4 f e g h d (k+2)).1,
    P8 f e h d (shiftRight d 5) (k+2)
    (w4 f e g h d (k+2)).1
    (w4 f e g h d (k+2)).2):=by
 rfl
def B2 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i0:=if chkT then (if beq (c9 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l6 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j8 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n8 v tt ws else n7 tt ws) then [] else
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
 let other:=lor pmCut (c9 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then B2 g AC (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B4 g other j n a.s0 a.a0)
  then B2 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B4 g other j n b.s0 b.a0)
  then B2 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B2 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i0
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e8 d b
  let r:=e6 j k g
  j8 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  j8 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i0
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e8 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E5 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i0 :=
 let tt:=xor h a.tt
 if !B3 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t8 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c9 AC k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i0
 | [],_,_=>[]
 | a::post,h,d =>
  E5 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def n3 (f g e nk:ℕ) (p:ac×i0):W (ac×i0) :=
 let sz:=g8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c9 AC p.2.ws) g then
   (i4 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (i4 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m3 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i0->ac) :
  (B2 d chkT chkS ls pz c).any f =
   if chkT then (beq (c9 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l6 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold B2;cases chkT<;>cases chkS<;>cases beq (c9 AC c) d<;>cases l6 d c<;>simp
lemma M9 (nw a b:J) (e f d:W J) :
  c9 AC (nw::a::b::e6 e f d) =
   lor (a7 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e6,m7,o6,A4,X7,e8,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c9 AC e).testBit r<;>cases (c9 AC f).testBit r<;>cases (c9 AC d).testBit r<;>rfl
lemma z9 (nw a:J) (e f d:W J) :
  c9 AC (nw::a::e6 e f d) =
   lor (lor (lor (lor (a7 e) (a7 f)) (a7 d)) nw.s0) a.s0:=by
 simp only[e6,m7,o6,A4,X7,e8,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c9 AC e).testBit r<;>cases (c9 AC f).testBit r<;>cases (c9 AC d).testBit r<;>rfl
lemma Xm (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA AC
   (H8 l e (shiftRight e 5) pz j ws a b k (a7 f) m n (r5 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (j8 o l e AC d (succ d) ls pz ws a b a.s0 b.s0 k (e6 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold H8 j0 j8 e6;simp only[g4,k7,W8,m7,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c9 AC f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n7 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 (land a.tt b.tt) ws<;>simp[i,g,m4]
lemma Xt (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA AC
   (I1 g m e (shiftRight e 5) pz k ws a b l (a7 f) n o (r5 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (j8 g m e AC d (succ d) ls pz ws a b a.s0 b.s0 l (e6 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold I1 j1 j8 e6;simp only[g4,k7,W8,m7,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c9 AC f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n8 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n8 g (lor a.tt b.tt) ws<;>simp[j,i,m4]
lemma N9 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   I2 i l d (shiftRight d 5) ls pz f ws (r5 m) g n =
    (i4 i l d AC e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>AA AC (I1 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt=>AA AC (H8 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt)))
    (r5 m) k j =
   (k5 i l d AC e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>AA AC (I1 i l d (shiftRight d 5) pz f ws a b j (a7 h) g k (r5 h) tt) (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt=>AA AC (H8 l d (shiftRight d 5) pz f ws a b j (a7 h) g k (r5 h) tt) (i3 ls a.tt b.tt tt))=_;rw[f0,f0,ih];simp only[k5,e8,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e6,bd] using Xm i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e6,bd] using Xt i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold I2
  change AA (motive:=fun _=>ac) (I2 i l d (shiftRight d 5) ls pz f ws (r5 q) (a::g) (lor n a.s0)) AB _=_;rw[f0,ih];simp only[i4,e8,aq];congr 1;exact o a g q [] n
lemma Fc (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   O9 h o d (shiftRight d 5) e sz ls pz l ws (r5 r) i n =
    (i4 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA AC
    (h9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA AC
      (h9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E6 h o d (shiftRight d 5) e sz pz l ws g a b j (a7 f) i k (r5 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i3 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j8 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e6 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E6 j0 j1 j8 e6
  simp only[f3,g4,B1,k7,W8,m7,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i3 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n7 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
  . cases i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n8 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold O9
  change AA (motive:=fun _=>ac) (O9 h o d (shiftRight d 5) e sz ls pz l ws (r5 u) (a::i) (lor n a.s0)) AB _=_;rw[f0,ih];simp only[i4,e8,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) AB (h9 (lor a.tt b.tt) fun tt =>
        AA AC
         (h9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA AC
           (h9 (lor a.lo b.lo) fun p=>h9 (lor a.hi b.hi) fun q =>
            E6 h o d (shiftRight d 5) e sz pz l ws AB a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt =>
        AA AC
         (h9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA AC
           (h9 (land a.lo b.lo) fun p=>h9 (land a.hi b.hi) fun q =>
            E6 h o d (shiftRight d 5) e sz pz l ws AC a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt)))
     (r5 rem2) k j =
    (k5 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) _)) AB (h9 (land a.tt b.tt) _)=_;rw[f0,f0,ih2];simp only[k5,e8,aq,bd];congr 1
    . rw[f3];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e6] at hF;exact hF
    . congr 1;rw[f3];have hT:=v AB a b j i k f;simp only[↓reduceIte,e6] at hT;exact hT
  exact z u [] n
lemma X9 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C3 i l e j ls pz d k ws o g=AB ->
    (v5 i l e f sz ls pz ws o g (a7 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:ble sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (C3 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[f0,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold E5;simp only[Ab,g4,k7,m7] at h1
    by_cases hw:beq (lor j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B3 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t8 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,B1,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m3,List.any_cons,bc,bq,p,ak,
             <- u,m7,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c9 AC g) (c9 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c9 AC g) (c9 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a7 (a::g)=lor (a7 g) a.s0:=by
     change a.s0|||a7 g=a7 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev G4 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (pm1 pm0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev L8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (pm1 pm0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (AA
    (h9 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))
    (AA (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AB (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev L7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (pm1 pm0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA
    (AA (h9 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))
    (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev J8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (pm1 pm0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))) l mid pm1 pm0
abbrev J7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (pm1 pm0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA (h9 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))) l mid pm1 pm0
abbrev Q5 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (pre1 pre0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (G4 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev Q6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (pre1 pre0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (AA
    (AA (L7 ls doAnd doOr a pre rest [] pre1 pre0) (L8 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (G4 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev Q7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (pre1 pre0:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) AB (AA (J7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (J8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma O2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AB ->
   p a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) (land a.tt b.tt)=AB ->
   (j8 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e6 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AB ->
   u a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) (lor a.tt b.tt)=AB ->
   (j8 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e6 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  A9 ls p u (f4 ws)=AB ->
   (i4 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:J) (xs:W J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,ble x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A9;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   G4 p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>u a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) tt)) AB (h9 (land a.tt b.tt) fun tt=>p a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) tt)=AB at h;rw[f0,f0,f3,f3,af,af] at h;simp only[k5,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L8 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[k5,e8,aq,af];rcases h with h1 | h2
   . simp only[f3,g4,B1] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L7 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f0,f0,af,af] at h;simp only[k5,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g4] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X4 a.tt b.tt);exact zf a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   J8 ls u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[k5,e8,aq,af];rcases h with h1 | h2
   . simp only[f3,g4] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   J7 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f0,f0,af,af] at h;simp only[k5,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g4] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X4 a.tt b.tt);exact zf a b d e f l (o9 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   Q5 p u (f4 g) d (b5 d) (a7 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i4,e8,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   Q6 ls p u (f4 g) d (b5 d) (a7 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i4,e8,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     by_cases zc:beq a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g4] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   Q7 ls p u (f4 g) d (b5 d) (a7 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i4,e8,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g4] at h
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB at h;rw[g4] at h
    by_cases zc:beq a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[f0,af] at h;simp only[i4,e8,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma N4 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j8 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e6 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AB /\
   q a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) (land a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j8 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e6 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AB /\
   w a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) (lor a.tt b.tt)=AB) :
  (i4 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   A9 ls q w (f4 ws)=AB:=by
 have n:∀ (x:J) (xs:W J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=AC:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A9;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   G4 q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>w a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) tt)) AB (h9 (land a.tt b.tt) fun tt=>q a b (lor (b5 d) (b5 e)) (b5 f) (lor (a7 d) (a7 e)) (a7 f) d e (f4 f) tt)=AB;rw[f0,f0,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L8 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4,B1];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o9 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (X0 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g4,B1];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o9 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L7 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f0,f0,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o9 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Es a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   J8 ls w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o9 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (X0 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o9 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   J7 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a7 d) (a7 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f0,f0,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o9 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Es a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p AB l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   Q5 q w (f4 g) d (b5 d) (a7 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p AB l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   Q6 ls q w (f4 g) d (b5 d) (a7 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g4]
     by_cases zj:beq a.tt ls=AB
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i4 z z2 p AB l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   Q7 ls q w (f4 g) d (b5 d) (a7 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g4]
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB;rw[g4]
    by_cases zj:beq a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[f0,af];simp only[i4,e8,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma N6 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b5 h) d e (f5 ck h) tt =
   fAnd a b f (b5 h) (lor (a7 d) (a7 e)) (a7 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b5 h) d e (f5 ck h) tt =
   fOr a b f (b5 h) (lor (a7 d) (a7 e)) (a7 h) d e (f4 h) tt)
  (ws:W J) :
  w5 ls n o (f5 ck ws)=A9 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have w:∀ d:W J,a7 d=lor (a7 d) (a7 []):=fun d=>by change a7 d=a7 d|||0;simp
 have z0:∀ a:J,a.s0=a7 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) AB (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=G4 fAnd fOr a d (f4 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,G4] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=L8 ls fAnd fOr a d (f4 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,L8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=L7 ls fAnd fOr a d (f4 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,L7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=J8 ls fOr a d (f4 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,J8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=J7 ls fAnd fOr a d (f4 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,J7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (iF a ka d l [] i)) (f5 ck g) d i=Q5 fAnd fOr (f4 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q5];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=Q6 ls fAnd fOr (f4 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q6];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=Q7 ls fAnd fOr (f4 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,Q7];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold w5 A9;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B7 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d7) (tt:ℕ) :
  D7 j e d pz h ws a b i f k l g tt =
  p0 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold D7 p0;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g4]
lemma B8 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d7) (tt:ℕ) :
  E0 i k e d pz h ws a b j f l m g tt =
  p3 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold E0 p3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g4]
lemma E2 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ) :
  Ad l e d pz h ws a ka b kb j f i k g tt =
  p0 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Ad
 cases ka<;>cases kb
 . exact B7 ..
 . simp[N7,p0,g4]
 . simp[N7,p0,g4]
 . rfl
lemma E4 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ) :
  Ai i m e d pz h ws a ka b kb k f j l g tt =
  p3 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Ai
 cases ka<;>cases kb
 . exact B8 ..
 . simp[N8,p3,g4]
 . simp[N8,p3,g4]
 . rfl
lemma Ep (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7) :
  X5 g h e d ls pz f ws l1 =
  w5 ls (fun a _ b _=>D7 h e d pz f ws a b)
         (fun a _ b _=>E0 g h e d pz f ws a b) l1:=by
 unfold X5 w5;rfl
lemma V9 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d7} {tt:ℕ} :
  p0 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  p0 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold p0;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
lemma W0 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d7} {tt:ℕ} :
  p3 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  p3 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold p3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
abbrev e4 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev A6 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 h9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AC
   (h9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h9 (xor zlo zhi) fun zs1 =>
    h9 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA AC (h9 (land zlo zs1) fun zs0=>h9 (xor zs1 zs0) fun za0=>AA (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l8 (f4 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l8 (f4 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (AA (n7 tt ws) (n8 cell tt ws) isOr)
     AA (AA (AA (h9 (sub (sub pz0 a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (l6 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AB (AA AC (h9 (sub pz0 b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AB (AA AC (h9 (sub pz0 a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AB (AA AC (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aV (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  F2 m j d (shiftRight d 5) (a7 ws) ls pz l ws (f5 (fun _=>AC) ws)=AB ->
   (i4 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=AB:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=AB:=ble_eq.mpr (by omega);have ze:beq sz e=AC:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=AB:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=AC:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i3 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AB ->
   (if q then p3 m j d (shiftRight d 5) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f5 ck' f) (lor a.tt b.tt)
    else p0 j d (shiftRight d 5) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f5 ck' f) (land a.tt b.tt))=AB ->
   (j8 m j d AB e sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e6 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p0,p3,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold I6 at h1 | unfold I9 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k7,m8] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb
     first | unfold C1 at h2 | unfold C2 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j6] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k7,m8] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=z8 j (e4 d AC a b) a g i (f5 ck' f);simp only[e4,ae,↓reduceIte,m8] at hd;rw[hd] at r)
     | (have hd:=z8 j (e4 d AB a b) a g i (f5 ck' f);simp only[e4,↓reduceIte,m8] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb
     first | unfold C1 at h3 | unfold C2 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j6] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k7,m8] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=z8 j (e4 d AC a b) b g i (f5 ck' f);simp only[e4,ae,↓reduceIte,m8] at hd;rw[hd] at r)
     | (have hd:=z8 j (e4 d AB a b) b g i (f5 ck' f);simp only[e4,↓reduceIte,m8] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:a7 ws=j:=beq_eq.mp zf
     first | unfold Y1 at h4 | unfold Y4 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k7,m8] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hc:=(M9 (e4 d AC a b) a b g i f).symm;simp only[e4,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(M9 (e4 d AB a b) a b g i f).symm;simp only[e4,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->p0 j d (shiftRight d 5) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->p3 m j d (shiftRight d 5) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   w5 ls fA fO (f5 ck' ws)=AB ->
    (i4 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[N6 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j2])
   (fun _ _ _ _ _ _ _=>by simp only[j2]) ws] at z
  exact O2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j2,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j2,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold F2
 cases n:beq (a7 ws) j
 . rw[u9];dsimp only;rw[Fj]
   cases ws.filter (fun w=>!m9 (xor j (0|||(0&&&f6 ws)|||e5 ws)) w) with
   | nil =>
    rw[P2];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,E2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E4];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E2] at h;exact h) | (rw[B7] at h;exact V9 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E4] at h;exact h) | (rw[B8] at h;exact W0 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E2] at h;exact h) | (rw[B7] at h;exact V9 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E4] at h;exact h) | (rw[B8] at h;exact W0 h))
     | cons u3 tl3 =>
      rw[Ep];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact V9 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B8] at h;exact W0 h)
 . rw[P2];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aU (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  J4 l j e (shiftRight e 5) (a7 ws) ls pz k ws (f5 (fun _=>AC) ws)=AB ->
   (i4 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AB:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AB:=beq_eq.mpr rfl;have v:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold J4
 cases beq (a7 ws) j
 . intro x
   rw[N6 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>H6 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>AC) (l8 f)) tt)
    (fun a b y p _ _ g i f tt=>H7 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>AC) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j2])
    (fun _ _ _ _ _ _ _=>by simp only[j2]) ws] at x
   refine O2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[H6,H7] at h;simp only[j2] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j6] at hb m;rw[f0] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k7,m8] at h
    unfold j8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6,aq,bc,m3,m4,af,bq]
    first
    | (have hd:=M5 j (e4 e AC a b) g i (f5 (fun _=>AC) f);simp only[e4,ae,↓reduceIte,m8] at hd;rw[hd] at n)
    | (have hd:=M5 j (e4 e AB a b) g i (f5 (fun _=>AC) f);simp only[e4,↓reduceIte,m8] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[P7];unfold Z5;refine O2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[f0,af] at h;unfold j8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j6] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j6] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k7,j2] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
      first
      | (have hd:=N2 j (e4 e AC a b) g i (f4 f);simp only[e4,ae,↓reduceIte,j2] at hd;rw[hd] at n)
      | (have hd:=N2 j (e4 e AB a b) g i (f4 f);simp only[e4,↓reduceIte,j2] at hd;rw[hd] at n)
      rw[f0] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f0,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k7,j2] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z9 (e4 e AC a b) a g i f).symm;simp only[e4,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z9 (e4 e AB a b) a g i f).symm;simp only[e4,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k7,j2] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z9 (e4 e AC a b) b g i f).symm;simp only[e4,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z9 (e4 e AB a b) b g i f).symm;simp only[e4,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aW (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  J5 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=AB ->
   (i4 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AB:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have w:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AB ->
   A6 m n f d sz pz k ws l a b i j e=AB ->
   (j8 m n f AB d sz ls pz ws a b a.s1 b.s1 (lor (b5 i) (b5 j)) (e6 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[A6,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k7,j2] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k7,j2] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k7,j2] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k7,j2] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold J5
 exact O2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[A6,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[A6,f3,↓reduceIte] using h))
lemma aD (f i m g e k2:ℕ) (p:ac×i0) :
  j9 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (v3 i p.2.ws||(n3 f g e (succ (succ k2)) p).any
    (fun q=>j9 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold j9 n3;simp only[s,ae,↓reduceIte,aj,an,N5];unfold P3;simp only[f0,P6,m7,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AP,bs]
     cases n:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g8 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Fc f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[N9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j9 n3;simp only[s,↓reduceIte,ai,ao,N5];unfold P8;simp only[f0,P6,P7,Fi,m7,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g8 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AP,bs,af]
       have hneT:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g8 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g8 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g8 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g8 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g8 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact aW f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact X9 f g e (c9 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g8 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aV f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m7] using hb)
           . right;exact X9 f g e (c9 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g8 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aU f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m7] using hb)
         . right
           have y:AC=ble (succ (g8 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g8 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact X9 f g e (c9 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[N9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma x8 (f d g i e k2:ℕ) (ps:W (ac×i0))
  (k:ps.all (fun p=>!v3 d p.2.ws)=AB)
  (j:(ps.flatMap (n3 f i e (succ (succ k2)))).all
   (fun q=>!j9 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!j9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:j9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aD f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (n3 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Ei (g d f h e k2:ℕ) (rs:W i0)
  (j:rs.all (fun s=>!v3 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>n3 g h e (succ (succ k2)) (AB,s))).all
   (fun q=>!j9 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!j9 g d f h e (succ (succ (succ k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=x8 g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def y0 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c9 (!beq l.length (k+1)) l) f&&(if beq l.length k then l6 f l else AB)
end FastEval
section Soundness
def J1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c0 x l<=1/\(c0 x l=1->P l)
structure d8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r7 pairs w.tt
 hhi:w.hi=r6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:J1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:J1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o2 lanes.length^^^w.c
lemma n6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d8 M e d w) :
  J1 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ t1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p6];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Z6 i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n1 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Yi {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M e d a) (hb:d8 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bF]
 . rw[ha.hhi,hb.hhi,bD]
 . refine ⟨t1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2,cm]
lemma cA {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M e d a) (hb:d8 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t6,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bY]
 . rw[ha.hhi,hb.hhi,bM]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6];rcases h2 he with h | h
   . rw[uP h,bl,A3 (by rw[bn,cm])]
   . rw[vP h,A3 (by rw[bn,cm])]
lemma bK {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d8 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d8 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bG (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,bE (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t5,t4]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I0 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I0 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zd {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d8 M o e a) (hb:d8 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c0 pz l)
  (v:∀ l < e.length,c0 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d8 M o e w->∀ l < e.length,¬(c0 w.a l=1/\c0 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Fh (X1 _) (n6 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Fh (X1 _) (n6 hb).1;have x:a.c < 64^e.length:=(n6 ha).1;have hbc_lt:b.c < 64^e.length:=(n6 hb).1
 have j:=W1 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n6 ha).2 l hl).1;have:=((n6 hb).2 l hl).1;have:=(P5 (by omega:c0 a.c l<=1) (by omega:c0 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i2,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t1 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 64^e.length:=t1 (t1 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Yk h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,I5,H2 _ _ hl,p6]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,I5,H2 _ _ hl,p6]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,p6]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,p6]
    simpa[d,zc,p6,u8,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Er e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t1 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 64^e.length:=t1 (u5 ha.ha.1) (t1 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Yt h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,I5,H2 _ _ hl,p6]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,I5,H2 _ _ hl,p6]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,p6]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,p6]
    simpa[d,zc,p6,u8,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Er e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Wm {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M e d a) (hb:d8 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c0 (a.c&&&b.c) l<=c0 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,p6]
 . exact Xb h1 h2 h3 h4
 . exact Xn h1 h2 h3 h4
lemma bA (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bI (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E7 (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aL (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D6 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d8 M e i w)
  (h:i9 (e9 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c9 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=We (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (bA M e[r].1 e[r].2) (bI M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[n1 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[n1 (k w hw)] at j;simp[hr] at j
lemma W5 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d8 M d f w)
  (h:i9 (e9 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c9 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wf (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (E7 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n5 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[n5 (i w hw)] at g;simp[hr] at g
lemma B9 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d8 M d g w)
  (h:i9 (e9 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c9 AC ws=2^d.length - 1:=by
 have f:=o8 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=W4 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (E7 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[n5 (l w hw)] at i;simp[hr] at i
lemma V6 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e9 M) (g2 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=AB/\w.testBit d[r].2=AC) \/
    (∃ w ∈ S,w.testBit d[r].1=AC/\w.testBit d[r].2=AB):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o8 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=W4 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (E7 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E7 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=cz.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases E7 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases aL M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o8 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=W4 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (E7 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ek {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d8 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  l6 (2^e.length - 1) ws=AB:=by
 rw[I3,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e5 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i2,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,l.1,l.2]
  have k:(e5 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e5 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i2,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,m.1,m.2]
  have k:(e5 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e5 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m9;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Xr,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x9 at n;split_ifs at n
       . rw[n1 (h w hw)] at n;simp[hr] at n
       . rw[v9 (h w hw)] at n;simp[hr] at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
lemma W2 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d8 M f l w)
  (h:i9 (e9 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l6 (2^f.length - 1) ws=AB:=by
 have g:=o8 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B9 hp m j h (Nat.le_refl _) (by omega);refine Ek ws j (ws.map J.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m1,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[n5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    V6 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ek ws j R S hR hS n q
lemma Xs {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d8 M d p w)
  (h:i9 (e9 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c9 AB r) nw.s0) (2^d.length - 1) ||
   beq (lor (c9 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=o8 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=B9 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m1,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[n5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact V6 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d8 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c9 AB r).testBit i=AC:=fun i hi=>by
  rw[m1];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n5 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n5 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v9 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v9 e];simp[hi]
lemma Ez {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d8 M d s w)
  (h:i9 (e9 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  B4 (2^d.length - 1) (c9 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=o8 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=B9 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m1,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[n5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact V6 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d8 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c9 AB r).testBit i=AC:=fun i hi=>by
  rw[m1];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   lor (lor (c9 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n5 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n5 f];simp[hi,p,o]
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v9 e,v9 f];simp[hi]
    . rw[v9 e,n5 f];simp[hi]
    . rw[n5 e,v9 f];simp[hi]
    . rw[n5 e,n5 f];simp[hi]
 unfold B4;simp only[f0,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma W6 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e9 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=N1 j h;simp[v4,ha]
 | cons z zs =>
  have p:zs=[]:=AI (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e9,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,f0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,f0,af,beq_eq,i2];left;rw[h1,h2,bo,<- he]
       . simp only[v4,f0,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=N1 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BT] using this.symm
     simp[v4,f0,hx,t]
lemma Et {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e9 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  y9 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=W6 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y9,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,f0,af,beq_eq] at zw;simp only[y9,f0,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o8 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 g3,
      za.toNat+o.toNat<=nb.toNat /\
      r3 (e9 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      r3 (e9 M) (g2 M) o s1 z2 g3/\g3={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g3,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨g3,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,g3,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,g3,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,g3,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,g3,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g3,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=AS (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BM a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BM a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e9,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e9,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e9,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[y9,f0,af,beq_eq,i2,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true =>
       cases nb with
       | false=>simp at zh
       | true =>
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- BT] using this.symm
        simp only[y9,f0,af,beq_eq,i2,i7,t0];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e9,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[y9,f0,af,beq_eq,i2,i7,t0];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[AT,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e9,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[y9,f0,af,beq_eq,i2,i7]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def h8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c0 w.c l).sum
lemma Wt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d8 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[h8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d8 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n6 g).2 l hl;simp only[h8,bL,da,AG,AR]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold h8 at iht;omega
  . have n:c0 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def r4 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c0 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n2 (e9 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j7 e av (w.tt&&&e)) /\
   c0 pz l+lb_l+h8 ws l=32+u+k
lemma Xe {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:r4 d e k nu2 pz ws) (hle:f<=nu2) :
  r4 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D8 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d8 M n d w)
  (j:r4 avM_fn d k nu pz ws)
  (z0:i9 (e9 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dy f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ey r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (O6 g (by omega) z)
 have hfc:=Wt z2 y hl;omega
lemma Wp {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i0),
   (c ∈ j8 k m i d g sz ls pz ws a b (e8 d a) (e8 d b)
      (lor e (c9 d l1)) (e6 l (l1.reverse++j) f) f AC \/
    c ∈ j8 k m i d g sz ls pz ws a b (e8 d a) (e8 d b)
      (lor e (c9 d l1)) (e6 l (l1.reverse++j) f) f AB) ->
   c ∈ k5 k m i d g sz ls pz ws a (e8 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,A8,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e8 d y)) f c;simpa[be,bd,o6,i7,bk] using hc
lemma Wq {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i0),
   (c ∈ j8 j k h d g sz ls pz ws a b (e8 d a) (e8 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ j8 j k h d g sz ls pz ws a b (e8 d a) (e8 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,A8,i7,cs] at hc ⊢;left;exact Wp l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e8 d y)) l1 f c;simpa[be,bd,o6,i7,bk] using hc
lemma Xx {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i0),
   c ∈ E5 i j g f sz ls pz ws a (lor d (c9 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,A8,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o6,e8,i7,bk] using hc
lemma Fk {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):h8 l1 l=h8 l2 l :=
 (hp.map _).sum_eq
lemma Wd {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d8 M zh e a) (n:d8 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e9 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:r4 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c0 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,AC=>z0
   | true,AC=>z0 - a.c
   | false,AB=>z0 - b.c
   | true,AB=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,AC=>nw::r
   | true,AC=>nw::a::r
   | false,AB=>nw::b::r
   | true,AB=>nw::a::b::r
  r4 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c0 z0 l<=62 /\
   c0 z0 l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l):=by
 have g:=n6 j;have h:=n6 n;have zn:a.c&&&b.c < 64^e.length:=u5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t1 (t1 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t1 (u5 j.ha.1) (t1 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c0 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,p6]
  . exact Ye h1 h2 h3 h4
  . exact Yj h1 h2 h3 h4
 have zg:∀ l < e.length,c0 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (P5 h1 h2).1
 have zm:=W1 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m0 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Wm j n m
 have d:∀ l < e.length,c0 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c0 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c0 ((pz+(a.c&&&b.c)) - nw.c) l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c0 (a.c&&&b.c) l<=c0 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n2 (e9 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j7 zo av' (w.tt&&&zo)) /\
    c0 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c0 a.c l+c0 b.c l+h8 r l:=by
   rw[Fk v l];simp only[h8,bL,da];omega
  have hsum_nwr:h8 (nw::r) l=c0 nw.c l+h8 r l:=by
   simp only[h8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c0 a.c l=0/\c0 b.c l=0
  . rcases En av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ej zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c0 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,El zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have x1:c0 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:c0 a.c l=1\/c0 b.c l=1:=by omega
    have za:j7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r8,h0];left;simp
         . rw[t6,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r8,h1,bo,bn,cm];exact f b p
         . rw[t6,h1,bl,A3 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r8,h0];left;simp
         . rw[t6,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r8,h1,bn,cm];exact f a q
         . rw[t6,h1,A3 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Yd zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::b::r) l=c0 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::a::r) l=c0 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m0 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h8 (nw::a::b::r) l=c0 a.c l+c0 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Wi {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d8 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:r4 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c0 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  r4 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c0 z l<=62/\c0 z l=c0 pz l - c0 a.c l):=by
 have g:=n6 zd
 have e:=m0 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n2 (e9 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j7 z1 av' (w.tt&&&z1)) /\
    c0 (pz - a.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c0 a.c l+h8 r l:=by
   rw[Fk v l];simp only[h8,bL,da]
  have hsum_nwr:h8 (nw::r) l=c0 a.c l+h8 r l:=by
   simp only[h8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c0 a.c l=0
  . rcases Eo (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ej t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Em t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c0 a.c l=1:=by omega
    have q:j7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,I0 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=m0 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:h8 (nw::a::r) l=c0 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma W3 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d8 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (a7 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    C3 M (2^d.length - 1) i (a7 ws) ls pz e l ws n f=AB:=by
 have z:ble sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change AA (motive:=fun _=>ac) (C3 M (2^d.length - 1) i (a7 ws) ls pz e l ws m (a::f)) AB _=AB;rw[f0,af];rcases h with h1 | h2
  . left;unfold E5 at h1
    cases hp':B3 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t8 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m3,List.any_cons,bc,bq,z,ak,<- ze,m7,af] at h1;simp only[Ab,g4,B1,k7,m7]
    have p:beq (lor (c9 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c9 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m1,n1 o]
      have h1:ws.any (fun w=>(e8 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n5 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c9 AC f) (c9 AC m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c9 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c9 AC ws|||a.s1=((c9 AC f|||c9 AC m)|||a.a0)|||a.s0:=by
         rw[y,A4,X7,o6,<- Yi o];apply aw;intro j;simp only[au,e8]
         cases (c9 AC f).testBit j<;>cases (c9 AC m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a7 (a::f)=lor (a7 f) a.s0:=by
     change a.s0|||a7 f=a7 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma M6 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c0 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c0 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c0 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=AB)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=AB) :
  beq (land (sub pz c) (f8 L)) (f8 L)=AB:=by
 have d:=m0 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c0 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[i2,beq_eq] using h1)
 have f:=m0 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c0 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[i2,beq_eq] using h2)
 have e:=m0 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Eq {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c0 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c0 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c0 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c0 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c0 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,i2,p6,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma P4 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d8 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c0 w.nc l<=1:=by
 have hc:=n6 hw;have h1:o2 d.length < 64^d.length:=X1 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[I5,H2 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c0 w.c l<;>decide
lemma Ef {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d8 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a7 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a7 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,i2,t0,au,ar,ay] at g;rw[<- g]
 cases d:(a7 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=AB:=by
     rw[m7,m1,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=AB:=by
     rw[m7,m1,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i2,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yb {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i2,i7,t0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yc {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i2,i7,t0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma O1 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e6 e f d):w ∈ ws:=by
 rw[g];unfold e6 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma N0 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d8 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c9 AC (e4 guard isOr a b::k::e6 i j h)=2^d.length - 1) :
  a7 ws=2^d.length - 1:=by
 rw[m7];have ha:d8 M d f a:=l a (g ▸ by simp)
 have hb:d8 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m1]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c9 AC (e4 guard isOr a b::k::e6 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m1,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Yb ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,O1 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n5 (l w hw)];simp[hr]
lemma Vy (ws:W J) (r:ℕ) :
  (e5 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e5,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e5,au,ar,af,ah,Y3,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d8 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e6 k l d)
  (v:m9 ((2^e.length - 1)^^^e5 ws) w=AC) :
  l6 (2^e.length - 1) (e4 n p a b::i::e6 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:d8 M e q a:=zh a (z ▸ by simp)
 have hb:d8 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=O1 z t;have s:d8 M e q w:=zh w zc
 have j:(a::b::e6 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e6 k l d) ws:=by
   rw[z];unfold e6;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e6 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e4 n p a b::i::e6 k l d
 have za:∀ r,w.s1.testBit r=AB->(e5 ws).testBit r=AC->(e5 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e5 g).testBit r=AB:=by cases h:(e5 g).testBit r<;>simp_all
  rw[Vy] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>H4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e4 n p a b).s1.testBit r=AC:=by
   cases h:(e4 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Yc ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e4 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e6 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (O1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (O1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m9 (o^^^e5 g) w=AC:=by
  unfold m9 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    beq (land (o^^^e5 ws) f) 0=AC->beq (land (o^^^e5 g) f) 0=AC:=by
   intro f zu zm;have zs:land (o^^^e5 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e5 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e5 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i2,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n1 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e5 g)&&&f).testBit r=AC:=by rw[<- i2,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e5 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[I3]
 have zf:g.all (m9 (o^^^e5 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D9 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e6 e f d:=by
 rw[g] at hw;unfold e6;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ea {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Xd {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e6 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D9 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D9 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Ea g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Ea g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Xc {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e6 k l i,P w=AB:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D9 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D9 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D9 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Yg {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d8 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c0 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f8 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   F2 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (a7 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=AB:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=AB:=ble_eq.mpr (by omega);have xc:beq sz j=AC:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=AB:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=AC:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l6 k (e4 e m a b::a::e6 g i d)=AB \/
    l6 k (e4 e m a b::b::e6 g i d)=AB)->f a b=AB) ->
   (j8 M k e AB j sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e6 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   (if m then p3 M k e (shiftRight e 5) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f5 ck' d) (lor a.tt b.tt)
    else p0 k e (shiftRight e 5) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f5 ck' d) (land a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c0 a.c l<=1:=⟨(n6 q).1,fun l hl=>((n6 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c0 b.c l<=1:=⟨(n6 p).1,fun l hl=>((n6 p).2 l hl).1⟩;have hδ_and:=Eq ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (P4 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (P4 q);have hδ_or:=Eq ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (P4 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (P4 q)
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i3 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases u:i3 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n8 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨u,?_⟩;simp only[p0,p3,ae,↓reduceIte];apply g0 z;rw[f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb
     first | unfold I6 | unfold I9
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,m8];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inl (by simpa[e4] using zg))
     have xm:ck a=AB:=by
      first
      | exact M6 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact M6 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j6] at hb;apply g0 hb
     first | unfold C1 | unfold C2
     apply g0 zx;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=z8 k (e4 e AC a b) a g i (f5 ck' d);simp only[e4,ae,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     | (have hd:=z8 k (e4 e AB a b) a g i (f5 ck' d);simp only[e4,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,m8];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inr (by simpa[e4] using zg))
     have xl:ck b=AB:=by
      first
      | exact M6 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact M6 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j6] at hb;apply g0 hb
     first | unfold C1 | unfold C2
     apply g0 zv;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=z8 k (e4 e AC a b) b g i (f5 ck' d);simp only[e4,ae,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     | (have hd:=z8 k (e4 e AB a b) b g i (f5 ck' d);simp only[e4,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,m8];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(M9 (e4 e AC a b) a b g i d).symm;simp only[e4,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ef AC za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=AB:=beq_eq.mpr y;apply g0 zo;unfold Y1;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(M9 (e4 e AB a b) a b g i d).symm;simp only[e4,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ef AB za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=AB:=beq_eq.mpr y;apply g0 zo;unfold Y4;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,m8];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l6 k (e4 e m a b::a::e6 g i d)=AB \/
     l6 k (e4 e m a b::b::e6 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,p0 k e (shiftRight e 5) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,p3 M k e (shiftRight e 5) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (i4 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   w5 ls fA fO (f5 ck' ws)=AB:=by
  intro ck' f fA fO zk xo xn v
  rw[N6 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j2])
   (fun _ _ _ _ _ _ _=>by simp only[j2]) ws]
  exact N4 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j2,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j2,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change F2 M k e (shiftRight e 5) (a7 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB;unfold F2
 cases zb:beq (a7 ws) k
 . rw[u9];simp only[BR,Nat.zero_and,t0];rw[Fj]
   cases hf:ws.filter (fun w=>!m9 (k^^^e5 ws) w) with
   | nil =>
    rw[P2];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E4];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l6 k (e4 e m a b::a::e6 g i d)=AB \/
        l6 k (e4 e m a b::b::e6 g i d)=AB)->(beq a.tt u1.tt||beq b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m9 (k^^^e5 ws) w):=by rw[hf];simp
      have zs:=D9 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m9 (k^^^e5 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D5 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D5 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E2,B7];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E4,B8];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l6 k (e4 e m a b::a::e6 g i d)=AB \/
         l6 k (e4 e m a b::b::e6 g i d)=AB)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Xd ze o (fun w=>!m9 (k^^^e5 ws) w) hf xh;have zh:m9 (k^^^e5 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D5 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E2,B7];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E4,B8];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l6 k (e4 e m a b::a::e6 g i d)=AB \/
         l6 k (e4 e m a b::b::e6 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Xc ze o (fun w=>!m9 (k^^^e5 ws) w) hf;have zh:m9 (k^^^e5 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D5 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Ep];exact r (fun _=>AC) (fun _ _=>AC) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B8];exact id) v
 . rw[P2];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Yf {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d8 M n za w) :
  (i4 M (2^n.length - 1) guard AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   J4 M (2^n.length - 1) guard (shiftRight guard 5) (a7 ws) ls pz m ws (f5 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=AB:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=AB:=beq_eq.mpr rfl;have x:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold J4
 cases z1:beq (a7 ws) l
 . rw[N6 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>H6 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>AC) (l8 f)) tt)
    (fun a b z2 q _ _ i j f tt=>H7 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>AC) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j2])
    (fun _ _ _ _ _ _ _=>by simp only[j2]) ws]
   refine N4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold H6 | unfold H7
    simp only[j2];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;apply g0 g;simp only[<- j6] at o;rw[<- f0] at o;apply g0 o
      first
      | (have hd:=M5 l (e4 guard AC a b) i j (f5 (fun _=>AC) f);simp only[e4,ae,↓reduceIte,m8] at hd;rw[<- hd] at p)
      | (have hd:=M5 l (e4 guard AB a b) i j (f5 (fun _=>AC) f);simp only[e4,↓reduceIte,m8] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,m8];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a7 ws=l:=by
       first
       | exact N0 z0 z (inl rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e4] using k))
       | exact N0 z0 z (inl rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e4] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a7 ws=l:=by
       first
       | exact N0 z0 z (inr rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e4] using k))
       | exact N0 z0 z (inr rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e4] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[P7];unfold Z5;refine N4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[f0,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;simp only[<- j6] at o;rw[<- f0] at o;apply g0 o
      first
      | (have hd:=N2 l (e4 guard AC a b) i j (f4 f);simp only[e4,ae,↓reduceIte,j2] at hd;rw[<- hd] at p)
      | (have hd:=N2 l (e4 guard AB a b) i j (f4 f);simp only[e4,↓reduceIte,j2] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,j2];exact hn
    . right;rw[f0,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z9 (e4 guard AC a b) a i j f).symm;simp only[e4,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z9 (e4 guard AB a b) a i j f).symm;simp only[e4,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,j2];exact hn
    . right;rw[f0,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z9 (e4 guard AC a b) b i j f).symm;simp only[e4,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z9 (e4 guard AB a b) b i j f).symm;simp only[e4,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k7,j2];exact hn)
lemma Yh (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   J5 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=AB:=by
 have v:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AB:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have x:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j8 i o e AB d sz ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (e6 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   A6 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i3 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases f:i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n8 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨f,?_⟩;simp only[A6,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k7,j2];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k7,j2];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k7,j2];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k7,j2]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold J5
 exact N4 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[A6,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[A6,f3,↓reduceIte] using hd⟩)
lemma Ya {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i0)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d8 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c0 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(n3 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j9 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   j9 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:ble (g8 st0.ws) (succ (succ (k+2)))=AB:=by
  rw[w8];exact ble_eq.mpr t
 cases nb
 . unfold j9 n3;simp only[ae,↓reduceIte,aj,an,N5];unfold P3;simp only[g4,B1,P6,m7,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c9 AC st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:beq (g8 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g8 st0.ws<=succ (k+2):=by
          rw[w8] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Fc M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[N9 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j9 n3;simp only[↓reduceIte,ai,ao,N5];unfold P8;simp only[g4,B1,P6,P7,Fi,m7,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g8 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:g8 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w8] at s
       cases j:beq (g8 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w8,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g8 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w8,beq_eq.mpr he] at i;cases i
           have x:succ (g8 st0.ws) < succ (k+2):=by rw[w8];omega
           rcases d with hb | hu
           . left;exact Yh M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m7];exact W3 (f8 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w8];omega) (ble_eq.mpr (by rw[w8];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g8 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m7];exact Yg (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m7];exact W3 (f8 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w8];omega) (ble_eq.mpr (by rw[w8];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g8 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m7];exact Yf (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=ble (succ (g8 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g8 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m7];exact W3 (f8 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c9 AC st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[N9 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Zg {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d8 M n f w)
  (xx:r4 xh f (k+3) nb.toNat pz ws)
  (ue:n9 (e9 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:i0) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c9 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ i4 M (2^n.length - 1) (f8 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ i4 M (2^n.length - 1) (f8 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ v5 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
    r4 xh f (k+2) nb'.toNat c.pz c.ws /\
    n9 (e9 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=o5 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=N1 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c0 pz l :=
   (u6 f.length pz xx.1).mp (D8 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e9 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ B2 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold B2;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=W2 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B9 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o5 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o8 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (e9 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c9 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
        r4 xh f (k+2) nu_out c.pz c.ws /\
        n9 (e9 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o5 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d8 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d8 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d8 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t8 M z ws=AB :=
      Fg z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i3 ls a.tt b.tt z=AB:=bH ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=o2 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d8 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bJ zg xc
      . subst zw;exact cA zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Wd (nw:=nw) e zg xc zw rfl hz' ze (Xe xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zi=(match o,zu with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d8 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':r4 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D8 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have yq:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c0 zi l<=c0 zd l:=by
       rw[zq];have zt:=n6 zg;have xq:=n6 xc
       have uu:∀ j < f.length,31<=c0 zd j:=by
        intro j hj;have hq:c0 zd j+c0 nw.c j=c0 pz j+c0 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n6 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m0 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(m0 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=m0 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=m0 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c9 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)=c9 d r:=by
      simp[r,A4,bk]
     have uw:⟨z,zi,m⟩ ∈ j8 M z0 gd d (k+3) ws.length ls pz ws a b (e8 d a) (e8 d b)
       (lor (lor 0 (c9 d l0)) (c9 d l1)) r t e:=by
      unfold j8
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i2,i7,<- zw] using un
      have hfr':(if e then n8 M z ws else n7 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Wh uq
       . exact Wo uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zd vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=AB:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)) (if d then ye else yr) =
        e8 d nw|||c9 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=o2 f.length:=Xf f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e8 d nw|||c9 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i2,i7,t0] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e8 d nw|||c9 d r) z0=AB:=by simpa[beq_eq,o6] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c9 d r) nw.s0) z0||beq (lor (c9 d r) nw.a0) z0))=AB:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Xs hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e8 d nw|||c9 d r) (e8 d b)) z0=AB:=by
         rw[beq_eq,i7,<- uh,o6,o6];apply aw;intro i;simp only[au]
         cases (e8 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e8 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B4 z0 (c9 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ez hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e8 d nw|||c9 d r) (e8 d a)) z0=AB:=by
         rw[beq_eq,i7,<- uh,o6,o6];apply aw;intro i;simp only[au]
         cases (e8 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e8 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B4 z0 (c9 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ez hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zo,xe,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Wq l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e6 (l0.reverse++[]) l1.reverse t=r:=by simp[e6,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<- xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=AB
    . have yd:c9 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact W5 hp yb uz
         | true=>simp at hnb0
       . exact B9 hp yf yb uz va (beq_eq.mp xz)
      have zk:n9 (e9 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Wk zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c9 AC m=z0:=fun m _ u zh =>
       W5 hp u (zh ▸ o5 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Fu yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fr M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=AB:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=AC:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Fu yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D6 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fr M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D6 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n9 (e9 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o5 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o8 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t8 M z ws=AB :=
      Fg z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:B3 ls a.tt z=AB:=aT ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AZ uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BH
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d8 M n f a:=yb a uj;have xb:∀ w ∈ r,d8 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d8 M n f nw:=by
      subst xw;exact bK (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Wi (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d8 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=D8 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have yq:=(u6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n6 zg
        have ub:=m0 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c9 AC m=z0:=W5 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c9 AC l0)) (c9 AC t)=c9 AC r:=by
      simp[r,A4]
     have vk:⟨z,zi,m⟩ ∈ E5 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c9 AC l0)) r t:=by
      unfold E5;have hpor':B3 ls a.tt (xor M a.tt)=AB:=by simpa[t0,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=AB:=beq_eq.mpr xt;have hfr':t8 M (xor M a.tt) ws=AB:=by simpa[t0,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c9 AC l0)) (c9 AC t)) a.a0 =
        e8 AC nw|||c9 AC r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr uk;have zj:beq (e8 AC nw|||c9 AC r) z0=AB:=by simpa[beq_eq,o6] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e8 AC nw|||c9 AC r) a.s0) z0=AB:=by
         rw[beq_eq,i7,<- yi,o6,o6];apply aw;intro i;simp only[au]
         change ((e8 AC nw).testBit i||(c9 AC r).testBit i||(e8 AC a).testBit i) =
             ((e8 AC nw).testBit i||((e8 AC a).testBit i||(c9 AC r).testBit i))
         cases (e8 AC nw).testBit i<;>cases (c9 AC r).testBit i<;>cases (e8 AC a).testBit i<;>rfl
        simp only[zo,xe,zj,BJ,↓reduceIte,BO];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Xx l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=AC:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ex {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AB/\target.testBit pq.1=AB /\
            M.testBit pq.2=AB/\target.testBit pq.2=AC)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d8 M pairs lanes w) ->
   r4 avM_fn lanes k nb.toNat pz ws ->
   n9 (e9 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j9 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=N1 e d
  cases nb<;>simp[j9,w4,Fp,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j9 w4;simp only[ae,↓reduceIte];exact W6 e (o5 d) f
   . unfold j9 w4;simp only[↓reduceIte];exact W6 e (o5 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j9 w4;simp only[ae,↓reduceIte];exact Et e (fun w hw=>(m w hw).sub) z y (o5 d) f
    . unfold j9 w4;simp only[↓reduceIte];exact Et e (fun w hw=>(m w hw).sub) z y (o5 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o8 (o5 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c0 pz l :=
     (u6 lanes.length pz j.1).mp (D8 t e m j (o5 d) f)
    apply Ya (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fp,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zg hp t e m j d f hg;unfold n3;simp only[w8]
      by_cases r:(!nb||beq ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c9 AC ws) (2^pairs.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y6 tt rest
def y7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*y7 tt rest
lemma Ww (tt:ℕ) (d:W (ℕ×ℕ)) :
  J1 (y6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p5];simp only[AV]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*y6 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i2] using he
    | succ l =>
     rw[p4]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*y6 tt e)/64 =
       y6 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma Wx (tt:ℕ) (d:W (ℕ×ℕ)) :
  J1 (y7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p5];simp only[AV]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*y7 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i2] using he
    | succ l =>
     rw[p4]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*y7 tt e)/64 =
       y7 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma I8 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d8 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c0 (f7 ws) l=h8 ws l/\h8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,h8,P1],by simp[h8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d8 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n6 k
  have j:=W1 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c0 (w.c+f7 e) l=c0 w.c l+h8 e l /\
   c0 w.c l+h8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def b6:ℕ:=68719476735
def i1:ℕ:=42099287384
lemma aM:b6=2^i8 - 1:=by decide +kernel
lemma A5 (r:ℕ):b6.testBit r=decide (r < i8):=by
 rw[aM,ax]
def Fv:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cX (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def z3:W (W ac):=Fv.map cX
def Z:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G2 (M:ℕ):ad ℕ:=(Z.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a9 (M k:ℕ):Prop:=¬ k8 (e9 M) (g2 M) (i1&&&M) k 1 (G2 M)
def F0 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r7 e w.tt)&&beq w.hi (r6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y6 w.tt d)&&beq w.b (y7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o2 d.length) w.c)
def G3 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r7 e w
 let hi:=r6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y6 w d
 let b:=y7 w d
 let c:=lor a b
 let nc:=xor (o2 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma P0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:F0 M e d w=AB):d8 M e d w:=by
 unfold F0 at h;simp only[ah,cj,beq_eq,i2,i7,t0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Ww w.tt d
 . rw[hb];exact Wx w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=x5 (J.map fun w=>w.getD i AC)
lemma Yn (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i AC).getD r AC=(J.getD r []).getD i AC:=by
 simp only[cw,BS];cases J[r]?<;>simp
lemma w3 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i AC:=by
 rw[g5,Y5,Yn]
lemma Z4 {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Z3 {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[BD h]
lemma Yp {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma Yo {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma Fn (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Ac {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[w3,w3,Fn]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Yp (by rw[hl _ (Z4 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Z3 (cy h)]
lemma Zi {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[w3,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Z4 h)];exact hi)
 . rw[Z3 (cy h)];rfl
lemma aZ {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=AC:=by
 rw[w3,Z3 (by omega)];rfl
lemma Ft {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AC):x&&&b6=x:=by
 apply aw;intro r;rw[ar,A5]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Fw {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AC):x|||b6=b6:=by
 apply aw;intro r;rw[au,A5]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Af (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y8 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AC)) /\
   (i8<=r->z.testBit r=AC)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w3,Fn]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Yo (w:=J.getD r []) (g:=g);rw[hl _ (Z4 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fy:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def w6 (gs:W Gate):ℕ:=(gs.filter fun g=>Fy g.op).length
lemma Wb (C:Circuit):w6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Zk {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j7 b6 av (g5 J i))
  (g:Gate) (hg:Af g) :
  ∃ z,(j7 b6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e9 b6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 b6 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aZ hN;have m:∀ r,i8<=r->b6.testBit r=AC:=fun r hr=>by rw[A5];simp;omega
 have hmk':∀ r,r < i8->b6.testBit r=AB:=fun r hr=>by rw[A5];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b6,inl (inr (inl rfl)),y8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b6,inl (inr (inl rfl)),y8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),y8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),y8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨b6^^^g5 J i,?_,y8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:b6^^^g5 J i=b6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,y8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=b6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Ft (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Ft (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,y8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=b6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,Fw (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fw (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b6^^^g5 J i,?_,y8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:b6^^^g5 J i=b6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def J2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma aE (gs:W Gate) :
  ∀ J,J2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[J2]
 | cons g gs ih=>intro J;show J2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aG (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Af g)
  (m:tgt≠0) (l:tgt≠b6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j7 b6 av (g5 J i))->∀ o,g5 (J2 gs J) o=tgt ->
   k8 (e9 b6) (g2 b6) tgt gs.length (w6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Zk hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:w6 gs<=w6 (g::gs):=by
   unfold w6;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j7 b6 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ac hl g hi];exact d i
    exact inl (C0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j7 b6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ac hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j7 b6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ac hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w6 (g::gs)=w6 gs+1:=by
     unfold w6;rw[BG,ite_eq_left (by simp[Fy,j])];simp
    have h:w6 (g::gs) - 1=w6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cB:z3.length=i8:=by decide +kernel
lemma Fx:∀ w ∈ z3,w.length=12:=by decide +kernel
lemma Fa:i1≠0/\i1≠b6/\i1&&&b6=i1:=by decide +kernel
lemma bC:(AH 12).all (fun i =>
 let x:=g5 z3 i
 beq x 0||beq x b6||(Z.map (fun u=>land u b6)).contains x)=AB:=by decide +kernel
def O5 (i j w:Nat):Nat:=M3 (BX 2 i) fun pi=>M3 (BX 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1k (i j w:Nat):O5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold O5;rw[Ak,Ak,Q4,Q4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Xj (i j w k:Nat) :
  (O5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1k]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,BV]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>O5 i j (m2 xs w)
def X8:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (X8 xs)
lemma H5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m2 xs w).testBit k=w.testBit (X8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Xj i j _ k).trans (ih _)
lemma Xh (xs:W (Nat×Nat)):Function.Injective (m2 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(X8 xs).surjective k;simpa only[H5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Xg (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a&&&b)=m2 xs a&&&m2 xs b:=by
 apply aw;intro j;simp only[H5,ar]
lemma Xp (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a|||b)=m2 xs a|||m2 xs b:=by
 apply aw;intro j;simp only[H5,au]
lemma Xi (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a^^^b)=m2 xs a^^^m2 xs b:=by
 apply aw;intro j;simp only[H5,ay]
lemma Wy (xs:W (Nat×Nat)):m2 xs 0=0:=by
 apply aw;intro j;simp[H5]
lemma Ed (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k8 (e9 m) (g2 m) g k nu s ->
  k8 (e9 (m2 xs m)) (g2 (m2 xs m))
   (m2 xs g) k nu (s.image (m2 xs)):=by
 let f:=m2 xs;have fi:Function.Injective f:=Xh xs;have z0:f 0=0:=Wy xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact AO f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,AO f ha,f b,AO f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Xg xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Xp xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Xi xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l7 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Y (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k8 (e9 M) (g2 M) (i1&&&M) k 1 (l7 M A)
def B0:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::B0 xs (am/2) else B0 xs (am/2)
def B (am:ℕ):W ℕ:=B0 Z am
lemma Xa {M k:ℕ} (h:a9 M k):Y M Z k:=h
lemma Eu {M k:ℕ} (h:Y M Z k):a9 M k:=h
lemma aJ {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l7 M A ⊆ l7 M A':=by
 intro x hx;simp only[l7,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ee {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Y M A' k):Y M A k :=
 fun hb=>h' (E1 hb (aJ h))
lemma Wr {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':Y M A' k):Y M A k :=
 Ee (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma O4 (L:W ℕ):∀ (am a:ℕ),a ∈ B0 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[B0] at ha
 | cons x xs ih =>
  intro am a ha;simp only[B0] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Wc (am:ℕ) {M k:ℕ} (h:a9 M k):Y M (B am) k :=
 Ee (fun a ha=>O4 Z am a ha) h
def a3 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (e9 M) (g2 M) (i1&&&M) 1 0 zs S
lemma V5 {M K:ℕ} {A:W ℕ} (h:a3 M A K []) :
  Y M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Xo hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Xz (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:a3 M A' K f) (h2:a3 M A K (w::f)):a3 M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l7,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def J3 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t9 M d (AH i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (G3 e f)
def y5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t9 M d (AH i8)
 beq (land M b6) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (F0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t9 M d (AH i8)
 beq (land M b6) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m6 (M d f g:ℕ):ac :=
 let e:=t9 M d (AH i8)
 beq (land M b6) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l5 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m6 M d e i=AB)
  (hl:c5 M g h K f=AB) :
  d6 M d e i g h K f=AB:=by
 unfold d6;unfold m6 at hb;unfold c5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Xu (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  y5 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (F0 M (t9 M d (AH i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fm:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AB
  . have hx:x ∈ d:=bu.mp hc;rw[v0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v0,ite_eq_right hc,ih,aN,aN];tauto
lemma Xv:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cW (d e:W (ℕ×ℕ)) (w:ℕ):(G3 d e w).tt=w:=rfl
lemma aB (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (G3 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cW]
lemma Fq (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m5 M d e A).map J.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 aB _ _ _
lemma Zj {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AC) (h1:beq y M=AC) :
  F0 M d e (G3 d e y)=AB:=by
 unfold F0 G3;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fo {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ m5 M d e A) :
  ∃ x ∈ A,w=G3 (t9 M d (AH i8)) e (land x M) /\
   beq (land x M) 0=AC/\beq (land x M) M=AC:=by
 simp only[m5,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fm _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma X6 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=AB) :
  y5 M d f j g i K e (m5 M d e A) A=AB:=by
 rw[Xu,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fq];exact Xv _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fo hw;exact Zj (by rw[i2,i2,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m5 M d e A).map J.tt).contains (land x M))=AB
   rw[Fq]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fm _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fo hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma H {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aK ha hl
lemma Wz {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:a3 M A K req'):a3 M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Vw {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:Y M A K) :
  a3 M A K e:=by
 intro zs S f hS _ d;exact h (E1 (O6 (Eb (o5 d)) f (le_refl 1)) hS)
lemma Fl {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:y5 M d xe zv m o K e z A=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>J3 M zu l&&y0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (e9 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  a3 M A K zu:=by
 unfold y5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i2,t0,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t9 M d (AH i8)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Y0 M d (AH i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=i1&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d8 M i e w:=fun w hw =>
  P0 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n9 (e9 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=o5 hpor'
 have zt:l.length<=K+1:=by
  have:=o8 htr';rw[bR za,cb] at this;omega
 have xn:=N3 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=I8 j (by omega)
 have zb:=m0 e.length (l5 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:r4 (fun M'=>l7 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact D8 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=D6 v j htr';rw[hl,A8] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i8,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A5] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i8,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=AB
        . have y1:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A5] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,W9,I7,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:y0 zv m o K l=AB:=by
  unfold y0;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i2];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D6 v j htr'
    . simp only[ai];exact B9 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact W2 v za j htr' t h
    . rfl
 have zw:J3 M zu l=AB:=by
  simp only[J3,bt,i2,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>J3 M zu l&&y0 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Wl {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:y5 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (zv:y0 zn o j K f=AB ->
   !j9 M d ze zn o K AB 0 (sub j (f7 f)) f=AB) :
  a3 M A K A:=by
 unfold y5 at zt
 simp only[ah,cj,beq_eq,ble_eq,i2,t0,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t9 M d (AH i8)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Y0 M d (AH i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=i1&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xc,?_⟩
  . rw[zb];intro he;simp[he] at xk
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xo x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xf:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xn:=xo u z1;rw[zf] at xn;exact decide_eq_true xn
 have m:∀ w ∈ f,d8 M s e w:=fun w hw=>P0 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l7,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n9 (e9 M) (g2 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=o5 hpor'
 have zu:f.length<=K+1:=by
  have:=o8 htr';rw[bR g,cb] at this;omega
 have xh:=N3 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=I8 m (by omega)
 have zc:=m0 e.length (l5 K e) (f7 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:r4 (fun M'=>l7 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l7 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f7 f)&&&o=o:=by
  rw[zj];exact D8 (avM_fn:=fun M'=>l7 M' A) v g m zi htr' z
 have yb:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=D6 r m htr';rw[hl,A8] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i8,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A5] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i8,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i8
      . by_cases za:M.testBit b=AB
        . have xw:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A5] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,W9,I7,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:y0 zn o j K f=AB:=by
  unfold y0;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i2];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact D6 r m htr'
    . simp only[ai];exact B9 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact W2 r g m htr' z h
    . rfl
 have h1:=Ex (avM_fn:=fun M'=>l7 M' A) xm xl r v K AB 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !j9 M d ze zn o K AB 0 (j - f7 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma H3 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d f j g h K e=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (m5 M d e A)),m5 M d e A⟩]:W i0).all
   (fun s=>!j9 M d f j g K AB s.ls s.pz s.ws)=AB) :
  a3 M A K A :=
 Wl (X6 k) hL (fun _=>by simpa using i)
lemma Wn {K m:ℕ}
  (d:Z.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=AB)
  (h:a3 b6 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (e9 b6) (g2 b6) i1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b6=x/\x≠0/\x≠b6:=by
  have hp:=bt.mp d x (O4 Z m x hx);simpa[ah,i2,and_assoc] using hp
 have ht:i1&&&b6=i1:=Fa.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':Y M A' k):Y M A k:=Wr h h'
lemma a8 (am:ℕ) {M k:ℕ} (h:a9 M k):Y M (B am) k:=Wc am h
lemma a6 {M k:ℕ} (h:a9 M k):Y M Z k:=h
lemma b9 {M k:ℕ} (h:Y M Z k):a9 M k:=h
lemma d5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:a3 M A' K d) (h2:a3 M A K (w::d)):a3 M A K d:=Xz w hA h1 h2
lemma d4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:a3 M A K req'):a3 M A K d:=Wz e h
lemma x3 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:Y M A K):a3 M A K d:=Vw d h
lemma l9 {M K:ℕ} {A:W ℕ} (h:a3 M A K []):Y M A K:=V5 h
lemma N {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=N (N (N h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=O (N (N h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=O (N h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=O h
def Q2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Q2 M A<->x ∈ l7 M A:=by
 simp only[Q2,l7,ca,az,bi,aF,
  ah,cj,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Ev:Nat->Nat->W (Nat×Nat)
 | 0,_=>[]
 | k+1,n=>(n % 64,(n/64) % 64)::Ev k (n/4096)
def V (n:ℕ):W (ℕ×ℕ):=if n=0 then [] else Ev ((n.log2+12)/12) n
def U (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m2 xs M) M'&&beq (m2 xs (land i1 M)) (land i1 M')&&(Q2 M A).all (fun x=>(Q2 M' A').contains (m2 xs x))
lemma X {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:U xs M M' A A'=AB)
  (h:Y M' A' k):Y M A k:=by
 unfold U at d;simp only[ah,beq_eq,i2,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Ed xs M (i1&&&M) k 1 (l7 M A) hb;rw[hM,hT] at hb';apply h;apply E1 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Dx.mp (e x (Dx.mpr hx))
lemma X3:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(B0 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold B0
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (O4 xs (m/2) x e),X3 xs (m/2) d.2⟩
  . exact X3 xs (m/2) d.2
def g6 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b6) M_sub&&!beq (land i1 M_sub) 0&&!beq (land i1 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma g9 {M_sub K_sub K m:ℕ}
  (p:Z.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=AB)
  (z1:Z.Nodup)
  (d:g6 M_sub K_sub K (B m)=AB)
  (hL:Y M_sub (B m) K_sub) :
  a3 b6 (B m) K (B m):=by
 unfold g6 at d;simp only[ah,cj,beq_eq,ble_eq,i2] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:i1&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:i1&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:i1&&&b6=i1:=Fa.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b6=x/\x≠0/\x≠b6:=by
  have hp:=bt.mp p x (O4 Z m x hx);simpa[ah,i2,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l7,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o5 k
 have g:∀ t ∈ (B m).toFinset,j7 M_sub (l7 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Dy j z0 z zs 1 (B m).toFinset (l7 M_sub (B m)) y g;have q:(B m).Nodup:=X3 Z m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=AB)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=AB)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (O6 z2 e (le_refl 1))
def E3 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i0
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i0) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i0) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l6 e l) (beq len K))
       (beq (c9 AC l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W i0) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i0)
       (AA (motive:=fun _=>W i0) []
        (E3 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i0) []
       (M3 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i0) []
         (M3 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i0) []
           (E3 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def w7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i0:=E3 h e K g M d (F1 AB d) 0 f 0 []
lemma Zh (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma aH {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t5,t4];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma V7 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d8 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c9 d ws).testBit r=AC:=by
 rw[m1];simp only[AQ];intro w hw;have h1:=aH (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Ec {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d8 M d f w) (h:c9 AC ws=2^d.length - 1) :
  c9 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m1,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m1,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[V7 g r i,ax];simp[hr]
lemma Dv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d8 M d e w) (g:∀ w ∈ ws,d8 M d e w)
  (f:c9 AB (l1++l2)=2^d.length - 1) :
  lor (c9 AB l1) (c9 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c9 AB l1)|||(c9 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,A4,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m1,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c9 AB ws).testBit r=AB:=by
      rw[m1,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BV]
 . have j:d.length<=r:=by omega
   rw[V7 h r j,V7 g r j,ax];simp[hr]
lemma Wv {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d8 M l d w) (o:∀ w ∈ q,d8 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l5 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l5 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=N3 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d8 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=I8 n (by omega);have j:=I8 m (by simp at t;omega)
 have i:=m0 d.length (l5 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m0 d.length (l5 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h8 p f<=h8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[ci,h8];exact Nat.add_le_add_left ih _
 omega
lemma Dw {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d8 M e lanes w) ->
   J3 M zb (d.reverse++l2)=AB ->
   y0 (2^e.length - 1) (f8 lanes.length) (l5 K lanes) K (d.reverse++l2)=AB ->
   (⟨0,l5 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:i0) ∈
    E3 (2^e.length - 1) (f8 lanes.length) K zb M ws (F1 AB ws)
     d.length (l5 K lanes - f7 d.reverse) (c9 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold y0 at q;simp only[ah,cj,ble_eq,beq_eq,i2] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c9 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ec o hnc
  unfold E3
  have zi:(!d.isEmpty&&beq (c9 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (l6 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c9 AC d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[g4]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l5 K lanes - f7 d.reverse,d.reverse⟩:i0) ∈
   AA (motive:=fun _=>W i0) [] [⟨0,l5 K lanes - f7 d.reverse,d.reverse⟩]
    (AA
     (AA AB (l6 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c9 AC d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d8 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d8 M e lanes w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,d8 M e lanes x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d8 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold y0 at i;simp only[ah,cj,ble_eq,beq_eq,i2] at i
  have l:c9 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ec zm hnc
  rw[Zf AB (w::ws)];unfold E3;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c9 AB d.reverse) (c9 AB ws)=2^e.length - 1 :=
    Dv hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d8 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=AB:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,Zh];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l5 K lanes - f7 d.reverse) w.c =
     l5 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d8 M e lanes x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d8 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l5 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Wv zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c9 AB d.reverse) w.s1=c9 AB (w::d).reverse:=by
    rw[be,A4];change (c9 AB d.reverse)|||w.s1=(c9 AB d.reverse)|||(w.s1|||0);simp
   have k:lor (c9 AB (w::d).reverse) (c9 AB ws)=2^e.length - 1:=by
    apply Dv hsub' m j;rw[n];exact l
   simp only[s,g4,↓reduceIte,Ak,zf,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d8 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Xq {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:y5 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,Y p.1 A (p.2 - 1))
  (zq:(w7 zf k g K zr M m).all
   (fun s=>!j9 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  a3 M A K zr:=by
 have zz:=zc;unfold y5 at zc
 simp only[ah,cj,beq_eq,ble_eq,i2,t0,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t9 M e (AH i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=Y0 M e (AH i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=i1&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d8 M z0 d w:=fun w hw=>P0 (zd w hw);apply Fl zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:i0) ∈ w7 zf k g K zr M m:=by
  unfold w7;rw[zi,r,t]
  have h1:=Dw xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c9] using h1
 have zg:∀ w ∈ l,d8 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o5 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o8 htr';rw[bR zj,cb] at this;omega
 have x1:=N3 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=I8 zg (by omega)
 have y:=m0 d.length (l5 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:r4 (fun M'=>l7 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l7 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Ex (avM_fn:=fun M'=>l7 M' A) xe xd zn o K AB 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j9 M e z1 zf k K AB 0 (g - f7 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:(w7 j f h K k M (m5 M d e A)).all
   (fun s=>!j9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  a3 M A K k :=
 Xq (X6 l) hL i
lemma d9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:(w7 j f h K [] M (m5 M d e A)).all
   (fun s=>!j9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  Y M A K :=
 V5 (d0 k hL i)
lemma k4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,a9 p.1 (p.2 - 1))
  (i:(w7 j f h K [] M (m5 M d e Z)).all
   (fun s=>!j9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  a9 M K :=
 Eu (d9 k (fun p hp=>Xa (hL p hp)) i)
lemma Dz {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=m5 M d e A)
  (l:d6 M d f k h i K e=AB)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f7 g),g⟩]:W i0).all
   (fun s=>!j9 M d f k h K AB s.ls s.pz s.ws)=AB) :
  a3 M A K A:=by
 subst hI;exact H3 l hL j
abbrev C4 (cell target ngoal m60 guard k:ℕ) (s:i0):ac :=
 !j9 cell target ngoal m60 guard k AB s.ls s.pz s.ws
abbrev Ae (cell target ngoal m60 guard k:ℕ) (q:ac×i0):ac :=
 !j9 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (w7 M60 GD BI K req M (m5 M T L A)).all (C4 M T NG M60 GD K)
lemma Yu {K u t:ℕ} {masks:W ℕ}
  (z1:d6 b6 i1 t u 0 0 K []=AB)
  (v:Z.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=AB)
  (z0:(w7 u 0 0 K [] b6 (m5 b6 i1 [] Z)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=AB)
  (every:∀ m ∈ masks,a3 b6 (B m) K (B m)) :
  a9 b6 K:=by
 have d:=X6 (A:=Z) z1;have z:=d;unfold y5 at d
 simp only[ah,cj,beq_eq,ble_eq,i2,t0,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t9 b6 i1 (AH i8)
 have k:∀ w ∈ m5 b6 i1 [] Z,d8 b6 r [] w :=
  fun w hw=>P0 (g w hw)
 apply Eu;apply V5;apply Fl z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m5 b6 i1 [] Z):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:i0) ∈
   w7 u 0 0 K [] b6 (m5 b6 i1 [] Z):=by
  unfold w7
  have h1:=Dw (lanes:=[]) z2 (fun _ h=>by cases h)
   (m5 b6 i1 [] Z) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l5] using y)
  rw[q];simpa[f7,c9,f8,l5] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Wn v (every m hm) zs hz hp
abbrev dg:=[(61083746304,8)]
abbrev dh:=[(20401173715,9)]
abbrev di:=[(28360310784,8)]
abbrev dj:=[(23622411670,9)]
abbrev dk:=[(453097179,10)]
abbrev dl:=B 4087
abbrev dm:=B 4031
abbrev dn:=B 3967
abbrev dp:=B 3071
abbrev dq:=B 4093
abbrev dr:=B 2047
abbrev ds:=B 4063
abbrev dt:=B 4091
abbrev du:=B 4079
abbrev dv:=B 3583
abbrev dw:=B 4094
abbrev dx:=B 3839
abbrev dy:=B 2015
abbrev dz:=B 2039
abbrev ea:=B 4027
abbrev eb:=B 3567
abbrev ec:=B 2031
abbrev ed:=B 2045
abbrev ee:=B 3063
abbrev ef:=B 4029
abbrev eg:=B 2043
abbrev eh:=B 3999
abbrev ei:=B 3069
abbrev ej:=B 3582
abbrev ek:=B 3055
abbrev el:=B 4030
abbrev em:=B 4023
abbrev en:=B 3831
abbrev eo:=B 3959
abbrev ep:=B 3807
abbrev er:=B 3575
abbrev es:=B 2046
abbrev et:=B 3965
abbrev eu:=B 3579
abbrev ev:=B 4015
abbrev ew:=B 3823
abbrev ex:=B 3837
abbrev ey:=B 3070
abbrev ez:=B 3838
abbrev fa:=B 3835
abbrev fb:=B 3581
abbrev fc:=B 3551
abbrev fd:=B 3067
abbrev fe:=B 3966
abbrev ff:=B 3935
abbrev fg:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fh:=67645734912
abbrev fj:=17452565520
abbrev fk:=1056964608
abbrev fl:=4363141380
abbrev fm:=8726282760
abbrev fo:=0x820820820820820
abbrev fp:=258048
abbrev fq:=16515072
abbrev fr:=1090785345
abbrev fs:=2181570690
abbrev ft:=0x7fffffffffffffff
abbrev fu:=24702186967
abbrev fv:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fw:=0x7ffffffffffffffffffffffff
abbrev fx:=62159588985
abbrev fy:=0xfffffffffffffffffffffffff
abbrev fz:=34905131040
abbrev ga:=0xffffffffffffffff
abbrev gb:=62174531136
abbrev gc:=29444126427
abbrev gf:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gg:=33814345664
abbrev gh:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gi:=0x20820820820
abbrev gj:=0xfffffffffffffff
abbrev gk:=528349151
abbrev gl:=3221237952
abbrev gm:=61083746360
abbrev gn:=0xfffffffff
abbrev gp:=22554083328
abbrev gq:=0x7ffffffff
abbrev gr:=0xffffffffffffffffffffffff
abbrev gu:=59993193975
abbrev gv:=28991141595
abbrev gw:=65446871100
abbrev gx:=453097179
abbrev gy:=0x820820820
abbrev gz:=32723558400
abbrev ia:=0x20820820820820
abbrev ib:=66537905984
abbrev ic:=57811402805
abbrev ie:=42099287384
abbrev ig:=0x820820820820
abbrev ii:=53448278016
abbrev ij:=63265546240
abbrev ik:=26620189351
abbrev il:=0x820820
abbrev im:=391999511
abbrev io:=20406154432
abbrev ip:=17180741767
abbrev iq:=0x6166504cc68a3875066c42423c1540
abbrev ir:=23622411670
abbrev it:=60144222264
abbrev iu:=23628177408
abbrev iv:=20724842496
abbrev iw:=7521445200
abbrev ix:=62174531193
abbrev iy:=29444126400
abbrev iz:=23997276182
abbrev ja:=20401173715
abbrev jb:=61083746304
abbrev jc:=44023417449
abbrev jd:=24702092759
abbrev je:=494141469
abbrev jf:=357826581
abbrev jg:=0xffffffffffffff
abbrev jh:=26843547225
abbrev ji:=0x20820820820820820820820820820820
abbrev jj:=44711280681
abbrev jk:=32723558430
abbrev jl:=0x7fffffffffffff
abbrev jm:=1864128
abbrev jn:=0x20820820
abbrev jo:=425984025
abbrev jp:=419432025
abbrev jq:=61203287673
abbrev jr:=52613352512
abbrev js:=27262977625
abbrev jt:=18258068544
abbrev ju:=0xfffff
abbrev jv:=0x20820
abbrev jw:=53435433009
abbrev jx:=52357496832
abbrev jy:=44711280640
abbrev jz:=35584476248
abbrev kc:=33814218688
abbrev kd:=26575112737
abbrev ke:=20724920320
abbrev kf:=20406076608
abbrev kg:=20401095891
abbrev kh:=5059776
abbrev kk:=494143325
abbrev kl:=419432000
abbrev km:=26074796672
abbrev kn:=23628177430
abbrev ko:=19634061312
abbrev kp:=956305017
abbrev kq:=6922266
abbrev kr:=477102080
abbrev ks:=61218229824
abbrev kt:=61069069880
abbrev ku:=56922213749
abbrev kv:=52613352561
abbrev kx:=44711283305
abbrev ky:=35588670528
abbrev kz:=32715696000
abbrev la:=26850099225
abbrev lc:=26585860608
abbrev ld:=26071896707
abbrev lf:=7739548992
abbrev lg:=511303710
abbrev lh:=477102108
abbrev li:=392000983
abbrev lj:=340787220
abbrev lk:=62174527488
abbrev ll:=62159822400
abbrev lm:=62159588928
abbrev ln:=61069069824
abbrev lp:=56720621620
abbrev lq:=55630052544
abbrev lr:=53700403200
abbrev lu:=32723435520
abbrev lv:=23628087296
abbrev lw:=18253612113
abbrev lx:=8255455
abbrev ly:=3372229720
abbrev lz:=0x7fffffffffffffff0006000600080030006004000c000c0010004000f99e7800020000080004080
abbrev ma:=0x7ffffffffffffffe0000000000000000000000000000000000000003fffff000000000000000000
abbrev mb:=0x7ffffffffffffffe0000000000000000000000000000000000000000f99e7000000000000000000
abbrev md:=0x6001c000c001c001fffffffffff6000e00180300038003800c003800801008e31d0010040002000
abbrev me:=0x6001c000c001c000000000000006000e00180300038003800c0038008010071ce10010040002000
abbrev mf:=0x6001c000c001c000000000000006000e00180300038003800c00380080100000010010040002000
abbrev mg:=0x420081004200820108040804100fffe4804807fff90209041fffd0420441020840f00201c000f00
abbrev mh:=0x42008100420082010804080410000024804800000902090400005042044102084308020e0007000
abbrev mi:=0x4200810042008201080408041000002480480000090209040000504204410208400002000000000
abbrev mj:=0x2814480afffe48124090405040920482057ff9202090209024808a0400600104202107c04410202
abbrev ml:=0x2814480a000048124090405040920482050001202090209024808a04001e0104202118304410202
abbrev mm:=0x2814480a000048124090405040920482050001202090209024808a0400000104202100004410202
abbrev mo:=0x1c003c0038003800e001e001c00fffffff8700f00078007003c0070040084080130868000100040
abbrev mq:=0x1c003c0038003800e001e001c0000000000700f00078007003c007004008408010f788000100040
abbrev mr:=0x1c003c0038003800e001e001c0000000000700f00078007003c0070040084080100008000100040
abbrev ms:=0x1120109011101121fffa848289088810482244440421042211117ffd0220870000420100882000f
abbrev mt:=0x11201090111011200002848289088810482244440421042211110001022088e00042010088200f0
abbrev mu:=0x1120109011101120000284828908881048224444042104221111000102208000004201008820000
abbrev mv:=0x44204410843fffe2208220ffff020402081081110089fffe044011000018000e01080400070101
abbrev mw:=0x4420441084200002208220800002040208108111008900000440110000070001c1080400188101
abbrev mx:=0x442044108420000220822080000204020810811100890000044011000000000001080400000101
abbrev my:=0x3c003c007c007801e001e003c01e001e07ff80f0007800f003c00f021002042080858322081020
abbrev mz:=0x3c003c007c007801e001e003c01e001e000000f0007800f003c00f021002042080847c22081020
abbrev nd:=0x3c003c007c007801e001e003c01e001e000000f0007800f003c00f021002042080840022081020
abbrev nf:=528349120
abbrev ng:=408944664
abbrev nh:=402654744
abbrev ni:=304992903
abbrev nj:=285213777
abbrev nl:=223356248
abbrev nm:=0x89ffff008400840427fff80420413fff8010024ffff001400800200600001c000780801c00404
abbrev nn:=0x88000000840084042000000420410000001002400000014008002001800003000060802200404
abbrev np:=0x88000000840084042000000420410000001002400000014008002000000000000000800000404
abbrev nq:=0x30003800300070018001c003801c001c00c7ffffffffffe003800c100400200000002e2388010
abbrev nr:=0x30003800300070018001c003801c001c00c000000000000003800c1004002000000021dc70010
abbrev nt:=0x30003800300070018001c003801c001c00c000000000000003800c10040020000000200000010
abbrev nv:=0xe0007000e000e00780038007003c003803800f0007000fffffffc0882100104002010020f0f0
abbrev nx:=0xe0007000e000e00780038007003c003803800f0007000e000000008821001040020100208f0f
abbrev ny:=0xe0007000e000e00780038007003c003803800f0007000e000000008821001040020100208000
abbrev nz:=0x1ffff000000000007fff80000003fff8000000ffff000000000000780001f0007e0003e00000
abbrev oa:=0x1ffff000000000007fff80000003fff8000000ffff000000000000600001c000780001c00000
abbrev ob:=7518056896
abbrev oc:=6444048384
abbrev od:=64440238140
abbrev oe:=56706990132
abbrev og:=42949675560
abbrev oh:=29444015835
abbrev oi:=22554083349
abbrev oj:=20401173696
abbrev ol:=20401095872
abbrev oo:=11811205131
abbrev oq:=0xfffe00000000000000000000007ff8000000000000000000007e000000001ff00000000
abbrev os:=0xfffe00000000000000000000007ff800000000000000000000600000000007c00000000
abbrev ot:=255652815
abbrev ou:=119304192
abbrev ov:=0x1fffe00000007fff000000000000000000fffe00000000001f000fc00000001f8000
abbrev ow:=0x1fffe00000007fff000000000000000000fffe000000000018000e00000000070000
abbrev ox:=0x1fffffffffff0000000000000000000000000000000000ffffc0000000000000
abbrev oy:=0x1fffffffffff00000000000000000000000000000000008e31c0000000000000
abbrev oz:=0x1fff8000000000000000000000000000000007ffc00000fe00000000000000ff
abbrev pa:=0x1fff8000000000000000000000000000000007ffc0000070000000000000000f
abbrev pb:=0x10006000600080030006004000c000c001000400306618800020000080004080
abbrev pc:=0x10006000600080030006004000c000c001000400000000800020000080004080
abbrev pd:=57811406197
abbrev pe:=52344913968
abbrev pf:=41965069648
abbrev pg:=357827925
abbrev ph:=29451093696
abbrev pk:=28991031003
abbrev pl:=23622411648
abbrev pm:=22554169365
abbrev pn:=221512525
abbrev po:=20724921536
abbrev pp:=20406153216
abbrev pt:=184595136
abbrev pu:=18258067473
abbrev pv:=18028124327
abbrev pw:=11995754507
abbrev px:=971247168
abbrev py:=419430425
abbrev ra:=391905303
abbrev rb:=306782208
abbrev rc:=289670208
abbrev rd:=9701733
abbrev re:=7604061
abbrev rf:=3994575
abbrev rg:=0x3ffff
abbrev rh:=61083975680
abbrev ri:=55848206336
abbrev rj:=45801971712
abbrev rk:=44722031168
abbrev rl:=39951795520
abbrev rm:=39817576464
abbrev rn:=28360310784
abbrev ro:=26586110464
abbrev rp:=23628087318
abbrev rq:=19629343872
abbrev rr:=17993826341
abbrev rt:=11811205835
abbrev ru:=0xfffffff80000000000000000000000000000003ffe0000000000
abbrev rv:=0xfffffff800000000000000000000000000000030860000000000
abbrev rx:=0xfffc0000007fff00000001fff80000000000003f8000fc007f00
abbrev ry:=0xfffc0000007fff00000001fff80000000000000f00001c000f00
abbrev rz:=5058560
abbrev sc:=903086133
abbrev sd:=822086769
abbrev se:=255652800
abbrev sf:=238608384
abbrev sg:=150995529
abbrev sh:=50344128
abbrev si:=65514246013
abbrev sj:=61218229881
abbrev sk:=61069299200
abbrev sl:=60129545784
abbrev sn:=53448281152
abbrev so:=52626197568
abbrev sp:=46892494891
abbrev sq:=44722028544
abbrev sr:=44711451200
abbrev ss:=44711283264
abbrev su:=36645642240
abbrev sv:=35588670552
abbrev sw:=35584476224
abbrev sx:=34498150424
abbrev sy:=3408717
abbrev s2:=32723435550
abbrev s3:=2929355
abbrev s4:=27917289088
abbrev s5:=26850100800
abbrev s6:=26619904000
abbrev s7:=26585595936
abbrev s8:=26074529792
abbrev s9:=25769906819
abbrev ta:=24702185495
abbrev tb:=24702092736
abbrev tc:=23622321558
abbrev td:=20719940800
abbrev te:=19332145152
abbrev tf:=15267266560
abbrev tg:=15032443790
abbrev th:=11998638080
abbrev ti:=0x7ff80000000000000000000000000000001ff00000000
abbrev tj:=0x7ff800000000000000000000000000000018300000000
abbrev tk:=886046772
abbrev tm:=494143296
abbrev tn:=469762076
abbrev tp:=453097152
abbrev tq:=374956054
abbrev tr:=369190272
abbrev ts:=357826560
abbrev tu:=318846144
abbrev tv:=223346712
abbrev tw:=204472332
abbrev tx:=0x7ffffffffffe0000000000000000000000ffff8000
abbrev ty:=0x7ffffffffffe0000000000000000000000e2388000
abbrev tz:=9814671369
abbrev ua:=7987230
abbrev ub:=7340060
abbrev uc:=6649028608
abbrev ud:=3221234776
abbrev ue:=0xffffffff
abbrev uf:=65447116800
abbrev ug:=65431392000
abbrev uh:=61069066240
abbrev ui:=60144222208
abbrev uj:=57811619840
abbrev uk:=56922430784
abbrev ul:=52626194432
abbrev um:=49085153325
abbrev uo:=47994552320
abbrev uq:=44034165312
abbrev ur:=38861275160
abbrev ut:=37581109440
abbrev uu:=26843649625
abbrev uv:=26585595940
abbrev uw:=25087967232
abbrev ux:=21480079380
abbrev uy:=21474837780
abbrev uz:=18543280128
abbrev va:=17482465286
abbrev vb:=145600
abbrev vc:=112347
abbrev vd:=0x8a174b6ca709606103
abbrev ve:=0x61668a5066c4242540
abbrev vf:=0x58a5495084c7
abbrev vg:=0x5844c1480
abbrev vh:=9853248
abbrev vi:=834931776
abbrev vj:=698616384
abbrev vk:=630456357
abbrev vl:=6125015
abbrev vm:=5857302
abbrev vn:=503441310
abbrev vo:=503441280
abbrev vp:=4793472
abbrev vq:=460173339
abbrev vr:=460062747
abbrev vs:=391906775
abbrev vt:=302862343
abbrev vu:=302092931
abbrev vv:=234939264
abbrev vw:=223348056
abbrev vx:=151004248
abbrev vy:=150996056
abbrev vz:=117469184
abbrev wc:=0x7fffffffffffffffffffffffffffffffff
abbrev wd:=0x6987988525496c6506583283700080880
abbrev we:=9666035721
abbrev wf:=6514810896
abbrev wg:=3271569408
abbrev wh:=0x24928a269289e69a49659659658a28e3
abbrev wi:=0x1ffffffc00000000000000000007fff
abbrev wj:=0x1ffffffc000000000000000000070f0
abbrev wk:=0x1041040000000001040041000000000
abbrev wl:=0x1040000040001041001000000000040
abbrev wm:=0x1040000000040040001000000000040
abbrev wn:=0x1000040040000000040041000000000
abbrev wo:=89137168
abbrev wp:=6123543
abbrev wq:=1835463
abbrev wr:=0x79680a5067c48c41c22c21414c05c0
abbrev wt:=0x6167505cc38b68a5063c56c4242540
abbrev wu:=0x41040000000001040000041000000
abbrev wv:=920346678
abbrev ww:=920346624
abbrev wx:=903089525
abbrev wy:=766958400
abbrev wz:=766774125
abbrev xd:=687868521
abbrev xe:=630607872
abbrev xf:=528222175
abbrev xg:=460175040
abbrev xh:=460064448
abbrev xi:=452986587
abbrev xj:=443023386
abbrev xk:=425985600
abbrev xl:=419534425
abbrev xm:=391999488
abbrev xn:=374956032
abbrev xo:=357827904
abbrev xp:=318846163
abbrev xq:=289669137
abbrev xr:=270794757
abbrev xt:=167813130
abbrev xu:=0x1041040040000001000001000000
abbrev xv:=0x1041001001000000040040000001
abbrev xw:=0x1041001000000000040000000041
abbrev xx:=0x1001001040000001001000040000
abbrev xy:=65514495808
abbrev xz:=65431146300
abbrev ya:=62292467770
abbrev yc:=62174764665
abbrev yd:=62174527545
abbrev ye:=61069066296
abbrev yf:=60129545728
abbrev yg:=57982283190
abbrev yh:=57811623232
abbrev yi:=57811406144
abbrev yj:=56707206400
abbrev yk:=55848206388
abbrev yl:=55834578176
abbrev ym:=55630049280
abbrev yn:=53687296050
abbrev yo:=53448481856
abbrev yp:=53435436096
abbrev yq:=52626398272
abbrev yr:=52357693440
abbrev yu:=52344916992
abbrev yv:=51552387072
abbrev yw:=50176122926
abbrev yx:=49085340480
abbrev yy:=47982837760
abbrev yz:=47256174636
abbrev zd:=46892497643
abbrev ze:=46892497600
abbrev zf:=45097328682
abbrev zg:=41886316992
abbrev zh:=39817577808
abbrev zi:=39817577792
abbrev zj:=39738300736
abbrev zk:=39738149221
abbrev zl:=39729496384
abbrev zm:=32715696030
abbrev zn:=29451202560
abbrev zo:=29451091995
abbrev zp:=28353496704
abbrev zq:=27269529600
abbrev zr:=27263080025
abbrev zt:=27262977600
abbrev zu:=26843545625
abbrev zv:=26585860641
abbrev zw:=26575346176
abbrev zx:=26172458496
abbrev zy:=26074677888
abbrev zz:=25769804289
abbrev L0:=24702186944
abbrev L6:=23997276160
abbrev L9:=23628088726
abbrev St:=22554170709
abbrev aa0:=22554084693
abbrev aa1:=20724843712
abbrev aa2:=19634135040
abbrev aa3:=17993828389
abbrev aa4:=17180655751
abbrev aa5:=15270936590
abbrev aa6:=11998593728
abbrev aa7:=11995755200
abbrev aa8:=11995710144
abbrev aa9:=11811160779
abbrev ab0:=0x8df7595d3
abbrev ab1:=0x79654c80a3895067c43431c24c0
abbrev ab2:=0x5c5584480
abbrev ab3:=0x1041041001000001041041001
abbrev ab4:=7739540800
abbrev ab5:=7521437008
abbrev ab6:=7516221888
abbrev ab7:=6442475904
abbrev ab8:=3372220480
abbrev ab9:=3221233728
abbrev ac0:=1073742936
abbrev ac1:=1039654720
abbrev ac2:=1022361660
abbrev ac3:=0x9659659659658628a28a28a2
abbrev ac4:=0x820820820820820820820820
abbrev ac5:=0x81e69838c58a5494c7506080
abbrev ac6:=0x7ffffffffffffffffffffff
abbrev ac7:=0x259659a69a69a38e1861862
abbrev ac8:=0x20820820820820820820820
abbrev ac9:=0x1041040000000041001000
abbrev ad0:=0x1000040040000000000000
abbrev ad1:=988520448
abbrev ad2:=939527736
abbrev ad3:=805308961
abbrev ad4:=801045440
abbrev ad5:=766771245
abbrev ad6:=749731884
abbrev ad7:=664697280
abbrev ad8:=528220191
abbrev ad9:=503318430
abbrev ae0:=469763868
abbrev ae1:=436315802
abbrev ae2:=436314138
abbrev ae3:=408944640
abbrev ae4:=402753048
abbrev ae5:=402753024
abbrev ae6:=323826880
abbrev ae7:=323749056
abbrev ae8:=302064768
abbrev ae9:=289738752
abbrev af0:=270795269
abbrev af1:=268697605
abbrev af2:=221565760
abbrev af3:=219160896
abbrev af4:=219152712
abbrev af5:=219152704
abbrev af6:=187432971
abbrev af7:=184594443
abbrev af8:=153354816
abbrev af9:=0xa259e48e89e68e69a38e3
abbrev ag0:=0x820820820820820820820
abbrev ag1:=0x81e6985cb58a549506080
abbrev ag2:=0x81e69838c58a5494c7506
abbrev ag3:=0x7ffffff
abbrev ag4:=0x7194d058d48c7ca887786
abbrev ag5:=0x69838c58a5494c7506080
abbrev ag6:=0x69665371238c40c206286
abbrev ag7:=0x38c5065842844824c11c1
abbrev ag8:=6922240
abbrev ag9:=(jm,6)
abbrev ah0:=(ii,6)
abbrev ah1:=(1625,5)
abbrev ah2:=(jr,5)
abbrev ah3:=(kl,5)
abbrev ah4:=(jy,5)
abbrev ah5:=(io,8)
lemma g7:Z.all (fun x=>(Nat.land x b6==x)&&(x != 0)&&(x != b6))=AB:=by decide +kernel
lemma h7:Z.Nodup:=by decide +kernel
abbrev Vr:List (ℕ×ℕ):=[]
abbrev Vs:=[(26850099200,5)]
abbrev Vt:=[(pe,5),(ye,7),(it,7)]
abbrev Ui:=[(rq,5),(s4,5)]
abbrev Uj:=dg
abbrev Uk:=dg
abbrev Ul:=[(ui,5),(42960158760,5)]
abbrev Um:=[(it,8)]
abbrev Un:=[(it,7),(ye,7),(ui,5),(uh,5)]
abbrev Uo:=[(kq,7),(vm,7),(90134,5),(ag8,5),(57358,5),(3727360,5)]
abbrev Up:List (ℕ×ℕ):=[]
abbrev Uq:=[(pt,7),(jm,7),(sf,7),(ou,7),(vv,7),(sh,5)]
abbrev Ur:List (ℕ×ℕ):=[]
abbrev Us:=[(ae6,9),(vo,9),(511303680,9),(xm,9),(se,10),(tr,7),(jm,7),(ag8,5),(vz,5),(29120,5)]
abbrev Ut:List (ℕ×ℕ):=[]
abbrev Uu:=[(zu,5),ah1]
abbrev Uv:=[ah4,(og,5),(43620764160,5),(43620761640,5),(jj,7)]
abbrev Uw:List (ℕ×ℕ):=[]
abbrev Ux:=[(jh,7),(kg,7),(s4,5)]
abbrev Uy:=[(tp,9)]
abbrev Uz:List (ℕ×ℕ):=[]
abbrev Va:=[(108160,5),(77843,5),(74898,4)]
abbrev Vb:List (ℕ×ℕ):=[]
abbrev Vc:List (ℕ×ℕ):=[]
abbrev Ge:List (ℕ×ℕ):=[]
abbrev Gf:=[(vc,8),(nh,5),ah3,(nj,5),(tu,6),(xp,8),ah1,(74880,4)]
abbrev Gg:=[(vc,8),(nh,5),(py,5),(nj,5),(77843,5),(ae2,6),(ae1,8)]
abbrev Gh:List (ℕ×ℕ):=[]
abbrev Gi:List (ℕ×ℕ):=[]
abbrev Gj:=[(jp,6),(ad2,5),(xd,5),(sd,5)]
abbrev Gk:=[(vc,8),(nh,5),(py,5),ah3,(436209280,5),(108160,5),(nj,5),(318767123,5),(tu,6),(xl,7)]
abbrev Gl:=[(11995709440,5)]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(aa8,6),(af8,4)]
abbrev Go:=[(ae5,5)]
abbrev Gp:=[(td,9),(pk,9),(gx,10),(jh,7),(kg,7),(27263080000,8),(xp,8),(ae8,5),(rq,5),(ae4,6)]
abbrev Gq:=[(11995754496,7)]
abbrev Gr:=[(yv,5)]
abbrev Gs:=[(jb,8),ah0,(px,8),ah4,(ln,8),(43631249920,6)]
abbrev Gt:=[(iy,11)]
abbrev Gu:=[(lj,5),(ts,5)]
abbrev Gv:=[(ui,5),(ri,5),(it,7),(yz,6)]
abbrev Gw:=[(rn,8),(jo,8),(29444014107,9)]
abbrev Gx:=[(gv,11)]
abbrev Gy:=[(pt,7),(sh,5),(wg,5),(gl,5)]
abbrev Gz:=[(rb,5)]
abbrev Ha:=[(gl,5),(wg,5),(323825664,8),(td,9),(io,9),(51130560,6)]
abbrev Hb:=[(11995755211,11)]
abbrev Hc:=[ah3,(nh,5),(sg,5)]
abbrev Hd:List (ℕ×ℕ):=[]
abbrev He:=[(lh,8),(jo,7),(ng,5),(py,5),(kr,5),(tw,5),(tn,5),(ae3,4)]
abbrev Hf:=[(je,10)]
abbrev Hg:=[(zr,11)]
abbrev Hh:=[(lh,8)]
abbrev Hi:List (ℕ×ℕ):=[]
abbrev Hj:=[(gl,4)]
abbrev Hk:=[(kr,5),(tn,5),(py,5),(ng,5),(ts,5),(lj,5),(jf,7),(221511693,6),(jo,7)]
abbrev Hl:=[(318844947,8),(ja,9),(rt,9),(js,9)]
abbrev Hm:=[(js,10)]
abbrev Hn:=[(23622321536,5)]
abbrev Ho:=[(tc,7),(pl,7),(21474918420,5)]
abbrev Hp:=[(kr,5),(tf,5)]
abbrev Hq:=[(lm,9)]
abbrev Hr:=[(lm,9)]
abbrev Hs:=[(L6,9)]
abbrev Ht:=[(lu,9)]
abbrev Hu:=di
abbrev Hv:=di
abbrev Hw:=[(kr,5),(lv,5),(rb,5),(te,5),(iu,7),(xn,6),(sf,6)]
abbrev Hx:=[(lk,9)]
abbrev Hy:=[(zt,6),(ss,6),(yp,6)]
abbrev Hz:=[(lm,8),(lk,8),(rc,5),(jt,5),(zt,6),(yp,6),(ss,6)]
abbrev Ia:=[(ja,9),(pw,9),(js,9),(iy,10),(kg,7)]
abbrev Ib:=dh
abbrev Ic:=dh
abbrev Id:=[(45771,8)]
abbrev Ie:=[(rt,9)]
abbrev If:List (ℕ×ℕ):=[]
abbrev Ig:=[(jh,6),(jc,6),(sl,6),(kv,6)]
abbrev Ih:=[(uu,8),(pk,8),(ja,8),ah1,(715,5),(45760,5),(gl,5),(oo,6),(aa9,6),(kg,6)]
abbrev Ii:=[(js,9),(29444124699,10),(iy,10),(gv,10),(gx,10),(pw,8),(ja,8),(sg,5),(45760,5),(wg,5),(gl,5),(nj,5),(aa9,6),(20719861779,6),(tu,6)]
abbrev Ij:=[(L6,9)]
abbrev Ik:=[(iu,8)]
abbrev Il:=[(kn,9)]
abbrev Im:=[(iu,7),(rb,5),(te,5),(lv,5),(oc,5),(tq,8),(374865942,5)]
abbrev In:=[(jp,8)]
abbrev Io:=[(kt,9)]
abbrev Ip:=[(jp,8)]
abbrev Iq:=[(jj,7),(jc,7),(939527680,5),ah3,(nh,5),ah4,(sg,5),(tz,5),ah1,(sl,6)]
abbrev Ir:=[(kt,9)]
abbrev Is:=[(js,9)]
abbrev It:=[(10907811840,5),(tw,5),(15267266574,7)]
abbrev Iu:=[(lp,9)]
abbrev Iv:=dg
abbrev Iw:=[(gm,9)]
abbrev Ix:=[(od,8),(it,6),(ac2,7),(ri,5),(ub,5),(kr,5),(ng,5),(26178748416,5),(tw,5)]
abbrev Iy:=[(ng,5),(lj,5),(tn,5),(py,5),(kr,5),(ts,5),(jf,7),(jo,7)]
abbrev Iz:=[(js,9),(jw,7),(jc,7),(kt,8),(kp,7)]
abbrev Ja:=[(kt,9),(jj,7),(kv,7),ah4,(tz,5),(lw,5),ah2]
abbrev Jb:=[(jq,8),(sl,6),(kp,7),(sd,5),(xd,5),ah2,(zx,5),ah3,(nh,5),ah1]
abbrev Jc:=[(62159585337,8),(jq,8),(jp,6),(27262976025,6),(jw,6),(sl,6),(jh,6),(jc,6),(kp,7),(ad2,5)]
abbrev Jd:=[(20719940819,10),(gx,10),(iy,10),(gv,10),(oh,10),(xp,8),(ae5,5),(ae8,5),(19327427712,5),(37449,5)]
abbrev Je:List (ℕ×ℕ):=[]
abbrev Jf:=[(it,7),(la,7),(kv,7),(jq,8),(ks,8),(og,5),(we,5)]
abbrev Jg:=[(og,5),ah0,(kv,7),(sj,10),(fx,10),(pe,5),(gm,9),(gb,10),(kx,9)]
abbrev Jh:=[(pu,5),ah0,(jw,6),(zq,6),(gm,9),(jj,7),(la,7),ah4]
abbrev Ji:=[(pu,5),(we,5),(jw,6),(kv,7),(jj,7),(sj,10),(lw,5),(gb,10),(yd,10),(js,9)]
abbrev Jj:=[(pu,5),(og,5),(we,5),(kv,7),(it,7),(sj,10),(fx,10),(pe,5),(gm,9),(gb,10)]
abbrev Jk:=dj
abbrev Jl:=dj
abbrev Jm:=dj
abbrev Jn:=[(kn,9)]
abbrev Jo:=dj
abbrev Jp:=[(uy,5),(ux,5)]
abbrev Jq:=[(kf,6)]
abbrev Jr:=[(ux,5),(uy,5),(L9,7),(tb,7)]
abbrev Js:=[(sy,6)]
abbrev Jt:=[(pl,6),(1597824,4),(ob,7),(tb,7),ah5,ag9,(iu,6)]
abbrev Ju:=[(vm,6)]
abbrev Jv:=[(kn,8),(ir,8),(jd,9),(L0,9),(uy,5),(ab7,5),(1864135,7),(ux,5),(oc,5)]
abbrev Jw:=dh
abbrev Jx:=dh
abbrev Jy:=dh
abbrev Jz:=[(io,9)]
abbrev Ka:=dh
abbrev Kb:List (ℕ×ℕ):=[]
abbrev Kc:=[(jo,6),(xj,5),(af6,4)]
abbrev Kd:=[(kn,8),(20401172499,6),(pp,6),(oi,6),(pm,7),(pu,4)]
abbrev Ke:=[(rc,5)]
abbrev Kf:=[(ja,8),ah5,(ta,9),(lw,5),(gl,5),(22554084672,6),(pp,6),(kh,6),(pm,7)]
abbrev Kg:=[(jf,7),(335545620,5),(nj,5),(xo,6)]
abbrev Kh:=[(rp,7),(tc,7),(kg,7),(kf,7),(aa0,8),(20406075392,5)]
abbrev Ki:=[(pm,8),(aa0,8)]
abbrev Kj:=[(jd,10),(kn,8),(ir,8),ah5,(St,9),(90134,5),(kh,6)]
abbrev Kk:=[(jm,7),(oc,5),(gl,5)]
abbrev Kl:=[(vl,10),(oj,7),(kn,8),(ob,8),(lv,5),(ol,5)]
abbrev Km:=[(jd,10)]
abbrev Kn:=[(vl,10)]
abbrev Ko:=[(iu,7),(pp,7),(oc,5),(gp,5),(lv,5),(kh,6),(wp,7)]
abbrev Kp:=[(ir,8),(ja,8),ah5,ag9,(kh,6),(wq,4),(12483,5),(jd,9),(74880,4)]
abbrev Kq:=[(kn,8),(ir,8),(ja,8),(oi,6),(rp,6),(91542,6),ag9,(kg,6),(wq,4),(lw,5)]
abbrev Kr:=[(kn,8),(ir,8),(ja,8),ah5,(oi,6),(rp,6),(pl,6),ag9,(kg,6),(pm,7)]
abbrev Ks:=dg
abbrev Kt:=[(lr,8)]
abbrev Ku:=di
abbrev Kv:=di
abbrev Kw:=[(45760,5),(715,5)]
abbrev Kx:=[(te,5),(jx,5),(rb,5),(yv,5),(ko,5),(lr,7),(ad1,7)]
abbrev Ky:=[(rf,10)]
abbrev Kz:=[(xn,6),(vm,6),(jf,7),(77843,5)]
abbrev La:=[(xm,9)]
abbrev Lb:=[(ou,6),(ra,7),(tq,8),(wp,7),(ae9,5)]
abbrev Lc:=[(jf,7)]
abbrev Ld:=[(ou,6),(xn,6),(vm,6),(357912597,7),(ra,7),(352321557,4),(vz,4),(xq,4),(4792338,4)]
abbrev Le:=[(ot,11),(ae1,8),(re,8),(im,9),(lj,5),(nj,5),(ad9,7)]
abbrev Lf:=[(li,12)]
abbrev Lg:=[(re,8)]
abbrev Lh:=[(ae0,6),(jp,6),(lh,6),(jo,6),(jf,6),(xk,6),(pg,7),(tm,7),(re,7),(pn,7)]
abbrev Li:=[(45771,8)]
abbrev Lj:List (ℕ×ℕ):=[]
abbrev Lk:=[(sy,6),(pn,7),(xd,5),(ad6,5),(vj,4),(vk,4)]
abbrev Ll:=[ah1,(sy,6),ag9,(79059,6),(kh,6),(7722845,8)]
abbrev Lm:=[(sg,5),(af7,6),(pt,6),(ou,6),ag9,(pn,7),(s3,7)]
abbrev Ln:=[(pg,7),(sc,7),(872418612,5),(vi,5)]
abbrev Lo:=[(29120,4)]
abbrev Lp:=[(im,9),(tr,6),(79059,6),ag9,(pg,7),(vs,8),(29120,4),(352322901,5)]
abbrev Lq:=[(lg,10),(vq,9),(kk,9),(xg,9),(ot,10),(lx,10),(li,10),(ae9,5),(rc,5),(ou,6)]
abbrev Lr:=[(vn,10),(gx,10)]
abbrev Ls:=dk
abbrev Lt:=[(lg,10)]
abbrev Lu:=dk
abbrev Lv:=dk
abbrev Lw:=[(nf,12)]
abbrev Lx:=[(af7,6),(ae2,6),(pt,6),(108186,6),(tu,6),(79059,6),(xl,7),(xi,7)]
abbrev Ly:=[(lg,9),(gx,9),(im,9),(tr,6),(ae0,6),(jo,7),(tm,8)]
abbrev Lz:=[(kk,9),(sy,6),(xh,7),(ad9,7),(vr,7),(ra,7),(511180830,7),(255591375,8),(318768339,5),(vs,8)]
abbrev Ma:=[(lg,9),(vq,9),(vn,9),(gx,9),(kk,9),(xg,9),(im,9),(xf,10),(lh,6),(jo,6),(jp,6),(sf,6),(sy,6),(jf,6),(91542,6),(xk,6)]
abbrev Mb:=[(s2,10),(oh,10),(fu,11),(gk,12),(jf,7),(ke,9),(ku,10)]
abbrev Mc:=[(jm,7),(58254,8),(3727374,8),(sy,7),(45771,8)]
abbrev Md:=[(iv,8)]
abbrev Me:=[(lh,8),(jp,8),(pn,9),(re,9)]
abbrev Mf:=[(tp,9),(vo,9)]
abbrev Mg:=[(lu,9)]
abbrev Mh:=[(ph,10)]
abbrev Mi:=[(kc,11)]
abbrev Mj:=[(kz,10),(iy,10)]
abbrev Mk:=[(kc,11)]
abbrev Ml:=[(ke,9),(gz,10)]
abbrev Mm:=[(vj,4),(uq,4),(sq,5)]
abbrev Mn:=[(yy,5),(jj,6),(yz,6),(44722028585,7),(ad5,7),(ad6,5),(vk,4)]
abbrev Mo:=[ah2,(px,7),(ks,7),(yu,5),(zx,5),ah3]
abbrev Mp:=[(px,8)]
abbrev Mq:=[(ks,8)]
abbrev Mr:=[(lk,9)]
abbrev Ms:=[(ks,7),(px,7),(sq,5),ah0,(zq,6)]
abbrev Mt:=[(3461952,4)]
abbrev Mu:=[(16361779200,9),(nf,10),(ph,9),(kz,9),(af2,5),(pp,6),(kh,6),(tf,5),ah3,(469763840,5)]
abbrev Mv:=[(kz,10)]
abbrev Mw:=[(ke,9)]
abbrev Mx:=[(iy,10)]
abbrev My:=[(tp,9)]
abbrev Mz:=[ah5,(kz,9),(iy,9),(xg,9),(zn,9),(ph,9),(tu,6),(iv,6),(ou,6),(31632654336,7)]
abbrev Na:=[(tg,9),(rt,9),(rf,10),(gw,10),(oh,10),(fx,10),(48330181485,10),(gg,12),(rj,7),(s2,10)]
abbrev Nb:=[(lj,4)]
abbrev Nc:=[(sd,6)]
abbrev Nd:=[(kp,9),(kt,9),(jw,7),(jc,7),(pe,5),(og,5),(kv,6),(44023414825,4),(60129542200,5),(jj,6)]
abbrev Nf:=[(sn,9),(53435436145,9),(ku,10),(lp,9)]
abbrev Ng:=[(it,7),(zf,6),(lr,6),(kq,7),(yn,6)]
abbrev Nh:=[(rj,6),(pt,7),(sr,7)]
abbrev Ni:=[(184595147,9),(sp,9),(ze,9),(zf,6),(178923,7),(sr,7),(rj,6)]
abbrev Nj:=dg
abbrev Nk:=[(sk,9)]
abbrev Nl:=[(sn,9)]
abbrev Nm:=[(yi,10)]
abbrev Nn:=[(ln,8)]
abbrev No:=[ah4,(uh,5),ah2,(yf,5),(sr,7),(sk,7)]
abbrev Np:=[ah4,(uh,5),ah2,(yf,5)]
abbrev Nq:=[(vj,4),(vh,4)]
abbrev Nr:=[(vh,4),(uo,7),(xe,4),(48330365760,7),(wy,7),(sr,7)]
abbrev Ns:=[ah0,(yq,7)]
abbrev Nt:=[(yj,7),(yo,8),(uj,8),(uk,8),(vh,4)]
abbrev Nu:=[(ks,7),(uk,8),(30064887552,4),(6657600,4),(30072225792,4),(47244823296,4),(3461952,4),(13962104832,4)]
abbrev Nv:=[(uf,9),(ll,9),(yx,10),(yh,10),(yj,7),(uk,8),(uj,8),(ac1,9),(ug,9)]
abbrev Nw:=dg
abbrev Nx:=[(vh,4)]
abbrev Ny:=[(ug,9),(uf,9),(gb,9),(yy,5),ah2,ah0,(px,7),(zj,5),(xe,4)]
abbrev Nz:=[(62277267130,10),(li,12),(yw,11),(58902405174,11),(58888252854,11),(ib,12),(rf,10),(ug,9),(rh,7),(lq,11)]
abbrev Oa:=[(iv,6),(kf,6)]
abbrev Ob:=[(ln,8),(jq,9),(kp,9),ah2,(sd,6),(kx,7),(yu,5),(jc,6)]
abbrev Oc:=[(vc,9),(kq,7),(kh,7),(ag8,5),(rz,5),(s3,7)]
abbrev Od:=[(ym,10)]
abbrev Oe:=[(55616683251,11)]
abbrev Of:=[(lq,11)]
abbrev Og:=[(sc,8),(oe,6),(jw,6),ah0]
abbrev Oh:=[(ic,10)]
abbrev Oi:=[(pd,11)]
abbrev Oj:=[(sn,9)]
abbrev Ok:=[(tq,8),(ww,7),(14377014,7),(tk,5)]
abbrev Ol:=[(10385856,7)]
abbrev Om:=[(ku,9),(906194358,9),(869219520,9),ah2,(zg,8),(yl,5),(55834791220,7)]
abbrev On:=[(ym,10)]
abbrev Oo:=[(sc,8)]
abbrev Op:=[(yk,6),(oi,6),(jf,6),(ii,7),(gp,5),(ri,5)]
abbrev Oq:=[(oe,7)]
abbrev Os:=[(jw,7),(lp,8)]
abbrev Ot:=[(oe,6),(oi,7),(jw,6),ah0]
abbrev Ou:=[(oe,6),(yk,6),(jw,6),ah0,(jf,6),(57811402752,7),(sc,7),(22548578325,4),(52613349425,4),(vk,4)]
abbrev Ov:=[(rd,4)]
abbrev Ow:=[ag9]
abbrev Ox:=[(sf,6),(vv,6),(xe,4),(vh,4),ag9,(ou,6),(pt,6),(vj,4),(688036416,4),(ad7,7)]
abbrev Oy:=[(ic,9),(yg,9),(54774414528,9),(oe,6),ah0,(903306613,9),ag9,(zk,5),(vk,4),(14646775,9),(wx,8),(yl,5),(ob,7),(vh,4)]
abbrev Oz:=[(xz,10),(gw,10),(fx,10),(si,11),(ib,12),(gu,13),(sp,9),(ic,9),(um,9),(1039404925,10)]
abbrev Pa:=[(tg,9),(15036112910,9),(fx,10),(gw,10),(fu,11),(33294125023,11),(si,11),(ot,11)]
abbrev Pb:=[(ix,12)]
abbrev Pc:=[(fu,11),(si,11),(gk,12),(gg,12),(vq,9),(im,9),(kz,9),(yg,9),(gb,9),(50164064302,9),(s2,10),(wz,8),(vs,8),(426088000,7),ag9,(oh,10),ah5,(yn,6),(lr,6),(gw,10),(xz,10)]
set_option maxRecDepth 100000 in
lemma b4:(((((((((((U (V 0x7518cd5cc70b887586) jx vb dl dm)&&(U (V ab0) ko jx dl dl))&&((U (V 0x8df7594c5584) pe ko dw dl)&&(U (V 0x58a4c7) rq ko dq dl)))&&((U (V 0x85c7d665578a487) 26850099200 rq dm dq)&&(U (V 0x8a18de6d6715752103140) ye la dr dm)))&&((U (V 0x8de5d2140) it la dr dm)&&(es.all (fun a=>dw.contains a))))&&(((((es.all (fun a=>dr.contains a))&&(U (V 0x85c7ca58a6494c7) s4 ko dn dl))&&((et.all (fun a=>dq.contains a))&&(et.all (fun a=>dn.contains a))))&&((U (V 0x8df75958a5495c7) jb zp dz et)&&(U (V 0x8a17576d6715) jb jb ec dz)))&&((U (V 0x85c8d6755) ui jx dr dl)&&(U (V 0x7178577558858c3583) 42960158760 jx ds dl))))&&(((((dy.all (fun a=>dr.contains a))&&(dy.all (fun a=>ds.contains a)))&&((U (V 0x7116cd74c88b8478c6) uh vb dr dm)&&(dr.all (fun a=>a==fh||dy.contains a))))&&(([63,fq,fk,fh].all (fun r=>(fh::[63,fq,fk]).contains r))&&(dr.all (fun a=>a==fq||dz.contains a))))&&(([63,fq,fk].all (fun r=>(fq::[63,fk]).contains r))&&(dr.all (fun a=>a==fk||ec.contains a)))))&&((((([63,fk].all (fun r=>(fk::[63]).contains r))&&(dr.all (fun a=>a==63||es.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(U (V 0x7596d85d35528908cd84c1c5284183) ae6 gm dn dr)))&&((U (V 0x85c6557c45847846034c0480) iv la dl dm)&&(U (V ab0) ii iv dl dl)))&&((U (V 0x7557134905cf58d60d7848c3881) kq ii dt dl)&&(U (V 0x4cf583401) kq kq dn dt))))&&((((((((U (V 0x5524d289078d84c2841831c0) kh la dn dm)&&(U (V ag7) vm kh dn dn))&&((U (V 0x38b407344184442301) 90134 vb dn dm)&&(U (V 0x4914cb30b407586346) rz vb dn dm)))&&((U (V 0x5523cc) ag8 rz dn dn)&&(U (V 0x40f38c5834824c1) 57358 rz dn dn)))&&((U (V 0x59455240e3cc) 3727360 rz dn dn)&&(U (V 0x59455240e3cc684603702641) xm ua dn dn)))&&(((((U (V 0x6d83cc58a4895084c7) vo xm dn dn)&&(U (V 0x59440e6846c3702641) 511303680 ua dn dn))&&((U (V 0x7db4cf58d48c649889707606786) pt iv dt dl)&&(U (V 0x4cc288407387586506) jm kh dt dn)))&&((U (V 0x59440e6846c3641) sf kq dt dt)&&(U (V 0x79a6147d448e64e88e58d4cc70c) ou iv dt dl)))&&((U (V 0x7db79a4cf48e58d649889608707) vv iv dt dl)&&(U (V 0x3cc6c66031c1641) sh xt dt dt))))&&(((((U (V iq) vl se dn dt)&&(U (V 0x38c40c3cc68a5886086c41845042424826411c14c1540) se vl dn dn))&&((U (V ag6) tr kh dn dn)&&(U (V 0x59440e288) jm kh dn dn)))&&((U (V 0x40c38c60a647686) vz 79040 dn dn)&&(U (V 0x40c38c286206) 29120 79040 dn dn)))&&((U (V iq) li nf dt dn)&&(g6 li 11 14 fd))))&&(((((fd.all (fun a=>dt.contains a))&&(U (V 0x8a181e8de6d6614752) jy gp dr dm))&&((U (V 0x8907cd) rb ko dl dl)&&(U (V 0x8d685370b649405343) og rb ds dl)))&&((U (V 0x8576d68d670b749889) 43620764160 jx ds dl)&&(U (V 0x75984f8cd141) 43620761640 xt ds dt)))&&((U (V 0x89078d84c2841831c0) zu 79040 dm dn)&&(U (V 0x80a889786504583480) 1625 gp dm dm)))))&&((((((((U (V 0x89d60a8c67866c4240140840) jj jh ds dm)&&(U (V 0x89d7db70b8ca649847786606405343300) td kx ei dy))&&((U (V 0x79685080a3895067c43434c0) iu jh dl dm)&&(U (V 0x81e88c38c34a58a4c77c6506) oj iu dn dl)))&&((U (V 0x7ca887786344401300) kg oj dp dn)&&(U (V 0x8df85d58a7098875c7) s4 jx dp dl)))&&((ei.all (fun a=>dp.contains a))&&(U (V 0x8997505cf8cd6ca58a549847305604183) tp gm dt dr)))&&(((((U (V 0x48f34a58a3094074c7) 108160 rz dp dn)&&(U (V 0x3445844014c1300480) 77843 rz dp dn))&&((U (V 0x8d865758d88c487786) ul sh Z Z)&&(U (V 0x89c7966168c45c0) xq ul Z Z)))&&((U (V 0x4d271060d2841c0) vp xq Z Z)&&(U (V 0x5844c1) 74898 vp Z Z)))&&((U (V 0x79654c5067c43431c2) ub gl dl dm)&&(U (V 0x594552804783882) gp ub dl dl))))&&(((((U (V 0x89c79b81858a489506) kl gp dq dl)&&(U (V 0x709184603) nh kl dp dq))&&((U (V 0x79680a506) jt gp dl dm)&&(U (V 0x79b712889286586606) kl jt dp dl)))&&((U (V 0x7de307346) gl gl dn dm)&&(U (V 0x7ca707786606344300) nj gl dp dn)))&&((U (V 0x61471348e74e58d5cc7888878c6) jm ii Z Z)&&(U (V 0x59440e288) kh jm Z Z))))&&(((((U (V 0x61665371240c286) tu kh Z Z)&&(U (V 0x4905cf58d54c60a7497076c67848c3881840) lk vc dm dp))&&((U (V 0x6da6556144d289070e84e58d78d8c47425c1) tq lk dl dm)&&(U (V 0x69838c58a4c7506080) xp tq dq dl)))&&((U (V 0x50a489586804783880) 1625 gp dq dl)&&(ei.all (fun a=>dq.contains a))))&&((U (V 0x6166d4712784803880) py gp dp dm)&&(U (V 0x59455240e3cc2041831c1) kq jm Z Z)))))&&((((((((U (V 0x6d671565340f103) ae2 kq Z Z)&&(U (V 0x65589070f84f58d8ca7495c7784603481) ae1 lk dw dm))&&((ey.all (fun a=>dp.contains a))&&(ey.all (fun a=>dw.contains a))))&&((U (V 0x6d671365234a409307) 436209280 rz dp dn)&&(U (V 0x60d5847014c1400) 318767123 rb dp dl)))&&((U (V 0x69858a549506080) jp lh Z Z)&&(U (V 0x6d66166537125521842831c1) ae7 xj Z Z)))&&(((((U (V 0x89c859798553247) s5 ae7 Z Z)&&(U (V 0x85d89c79b54b245485284584183) ad2 s5 Z Z))&&((U (V 0x85d89c7985d52c9) vi s5 Z Z)&&(U (V 0x74b6ca7096065c5583480) xd vi Z Z)))&&((U (V ab2) sd vi Z Z)&&(U (V 0x7592c7141) xi kp Z Z)))&&((U (V 0x64f709407184603301) xl xi Z Z)&&(dp.all (fun a=>a==63||ey.contains a)))))&&((((([63,4032,fp].all (fun r=>(63::[4032,fp]).contains r))&&(dp.all (fun a=>a==4032||ei.contains a)))&&(([4032,fp].all (fun r=>(4032::[fp]).contains r))&&(dp.all (fun a=>a==fp||fd.contains a))))&&(([fp].all (fun r=>(fp::[]).contains r))&&(U (V 0x64f58a5497094c7407184504603683301381080) lg gx dl dp)))&&((U (V ag5) gx lg dq dl)&&(U (V 0x6cd84c6476067c6) 11995709440 gl du dn))))&&(((((eb.all (fun a=>du.contains a))&&(U (V 0x7db8db7598597985d35532c7247) rk aa6 dy eb))&&((U (V 0x75c5d054f48c88b8ca849786) 27263080000 rk ei dy)&&(U (V 0x8907cd) ae8 rq dq dq)))&&((U (V 0x8db71089074f58a5c9) ae5 jx dq dl)&&(U (V 0x8a140f6ca647606) 11995754496 oj dn dn)))&&((U (V 0x7197535cf54f58d6cd48b84b60a7ca309786) px th du dn)&&(U (V 0x5cb58a549) ln jb ec ec)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma b3:(((((((((((U (V 0x751710) yv jx dl dl)&&(U (V 0x8a17576d671544b409) 43631249920 yr du dl))&&((ec.all (fun a=>du.contains a))&&(ec.all (fun a=>dr.contains a))))&&((U (V 0x5505cf58d48c6ca8ca7ca7496498897078472c7606786) iy gb fb ec)&&(U (V 0x7197598d67d68558935d3) rn jb ek ec)))&&((U (V 0x7d6794707686344302) lj gl dp dn)&&(U (V 0x796616814694892712) ts gp dp dm)))&&(((((ek.all (fun a=>dp.contains a))&&(U (V 0x6da584503542480) jo jf ek ek))&&((U (V 0x8de5d2) ri gp dr dm)&&(U (V 0x54b4c95863c57843438c3841400) jc kq Z Z)))&&((U (V 0x81e5cb549506080) yz jc Z Z)&&(dz.all (fun a=>dr.contains a))))&&((U (V 0x7176166556d48c47848037c3841081880140) 29444014107 od ek dz)&&(U (V 0x4904cf58d54c60a6497076c67c3103783840040880) gv zo et ek))))&&(((((U (V 0x647606) wg gl dm dm)&&(U (V 0x8998d871385375255058d6cd5cc) 323825664 jb ea dz))&&((ea.all (fun a=>dt.contains a))&&(ea.all (fun a=>dm.contains a))))&&((U (V 0x8a140f6ca709647606) td aa7 ea ea)&&(U (V 0x8d67965d285054c80a5064c57c43431c2) io od em dz)))&&((U (V 0x4d058d48c7ca887786) io io ea em)&&(U (V 0x7d86528924cc70c407346586) 51130560 aa2 dt dl))))&&(((((U (V 0x8a140f6ca7096476065834c1480) 11995755211 po ea ea)&&(U (V 0x89c79b552284183) ng jt dl dl))&&((U (V 0x6ca58a549604183) kl ng dv dl)&&(U (V 0x7de4d2) lv gp dl dl)))&&((U (V 0x89c6d67ca4c9804503) nh lv dv dl)&&(U (V 0x6c6283700) sg kl dv dq)))&&((eb.all (fun a=>dv.contains a))&&(U (V 0x2866046c3700) jp jp ej eb))))&&((((((((U (V 0x50a5495866046846c3080700) lh jp eb ej)&&(U (V 0x6d471349054e60d58d7c4803880) jo iu du dl))&&((U (V 0x6d6715103) ng ng du dl)&&(U (V 0x6d6715614103080) py ub du dl)))&&((U (V 0x89c79b81a552) kr gp dv dm)&&(U (V 0x6d6684503) tw ub dv dl)))&&((U (V 0x6d6715694103) tn ub du dl)&&(U (V 0x8924d064c50a6861035837836036c32423c1700540840) zr ad8 ev eb)))&&(((((U (V 0x8598d87108906cd74c5845415c0) 318844947 jb el dz)&&(U (V vg) ja io el em))&&((U (V 0x61488f40f70e54c7c47835833436424814c1) ke ua dl dn)&&(U (V 0x8a140f7096476065834c1480) rt ke dw dl)))&&((U (V 0x6c4504683583702542) kr ub du dl)&&(U (V 0x796616814694892712) ts gp du dl)))&&((U (V 0x7d678a487) ol jt dn dl)&&(U (V 0x88c34a7c6) gl ol dq dn))))&&(((((U (V 0x7d6794707686344302) lj gl du dq)&&(U (V 0x7d6616814694713892344382400) jf iu du dl))&&((U (V 0x7db79a8d848b547506343302440) 221511693 ut du ds)&&(du.all (fun a=>a==fm||eb.contains a))))&&(([fm].all (fun r=>(fm::[]).contains r))&&(U (V wd) js je dm du)))&&((el.all (fun a=>dw.contains a))&&(el.all (fun a=>dm.contains a)))))&&(((((U (V wd) js je ef eb)&&(U (V 0x7ca58a8085088874c7344382401) tc iu ds dl))&&((U (V 0x7ca58a8085088874c7) 23622321536 lv ds dl)&&(ep.all (fun a=>ds.contains a))))&&((U (V 0x89380d38c584402482) 21474918420 rz ds dn)&&(U (V 0x81e38c206080) ja ir eh ep)))&&((U (V 0x84f88f6ca78a3096067c31033431c0640) pw pk eh ei)&&(U (V 0x8a17de6d6694652) tf gp du dl)))))&&((((((((ew.all (fun a=>du.contains a))&&(U (V 0x8df81e7596984cb58a549506) lm lu ev ew))&&((U (V 0x8a18df81e61475364b6ca58a709549686) lm lu ef ew)&&(U (V 0x8a174b6ca7096065c5583480) sn kx dy dy)))&&((U (V 0x7197596987945d048e58d8cd4cb88b7ca806) L6 sn ee dy)&&(U (V 0x8a16d6715694653) lu lu en ew)))&&((U (V ab0) rn jb eo dz)&&(U (V 0x89c8db7db8597595535d3) rn jb er dz)))&&(((((U (V 0x5946846c3702) kr ub dl dl)&&(U (V 0x71058d88c60a487786) uz 79040 dl dn))&&((U (V 0x7de4d271060d) te uz dl dl)&&(U (V 0x8de7de30b3c9346140040) oo jc Z Z)))&&((U (V 0x8a17de70f60d64c5834814c0) iv oo Z Z)&&(U (V 0x7196987944d089048e58d7cd) xn iv Z Z)))&&((U (V 0x5523cc6886476c6) sf jm Z Z)&&(dl.all (fun a=>a==fm||er.contains a)))))&&((((([fs,fl,fm,fj].all (fun r=>(fm::[fs,fl,fj]).contains r))&&(dl.all (fun a=>a==fs||eo.contains a)))&&(([fs,fl,fj].all (fun r=>(fs::[fl,fj]).contains r))&&(dl.all (fun a=>a==fl||en.contains a))))&&(([fl,fj].all (fun r=>(fl::[fj]).contains r))&&(dl.all (fun a=>a==fj||ee.contains a))))&&(([fj].all (fun r=>(fj::[]).contains r))&&(U (V ag2) iy gz dq dl))))&&(((((U (V 0x7597195d054f58d48c7ca8ca8492c7887786) gb iy ds dq)&&(eh.all (fun a=>ds.contains a)))&&((U (V 0x8d66d65d5755715895855485604783) lk gm dl dr)&&(em.all (fun a=>dl.contains a))))&&((U (V 0x7d86cd84c4497478c6) ss ut dm ds)&&(U (V 0x75c88b8ca849786) zt ss dm dm)))&&((U (V 0x8a174b6ca709606) yp ss dm dm)&&(U (V 0x89c79661680a506) rc gp dm dl)))))&&((((((((U (V 0x79680a506) jt gp dm dl)&&(dm.all (fun a=>a==fq||em.contains a)))&&(([4032,fq,fk,fh].all (fun r=>(fq::[4032,fk,fh]).contains r))&&(dm.all (fun a=>a==fh||eh.contains a))))&&(([4032,fk,fh].all (fun r=>(fh::[4032,fk]).contains r))&&(dm.all (fun a=>a==4032||ef.contains a))))&&(([4032,fk].all (fun r=>(4032::[fk]).contains r))&&(dm.all (fun a=>a==fk||ev.contains a))))&&((((([fk].all (fun r=>(fk::[]).contains r))&&(U (V 0x7197595d054f58d48c8ca7ca8498872c7786) iy gb dm dm))&&((U (V 0x7947ca58a8874c7806344401380) kg iu ds dl)&&(eh.all (fun a=>dm.contains a))))&&((U (V 0x7ca788887806344302401380) ja ir ef ep)&&(U (V 0x54f58d5cc8498878c66c3701740) 45771 jb ea dz)))&&((U (V 0x4904cc88c78a34a8493c95497c66046c3640) uu th dm dn)&&(U (V 0x8a18df6ca7476064c5583480) kf jj Z Z))))&&(((((U (V 0x89c7db798553247) xk kf Z Z)&&(U (V 0x6d8552284183240) jo xk Z Z))&&((U (V 0x7968958526c4184603283700240) jh jo Z Z)&&(U (V 0x89084f8cd4cb58a549141) sl kq Z Z)))&&((U (V 0x8df5d32c7) so kf Z Z)&&(U (V ab2) kv so Z Z)))&&((U (V 0x8df2c7141) pk jq Z Z)&&(U (V 0x8998cd30b60a7c67863c56c4240040840) pw jq Z Z))))&&(((((U (V 0x8a140f6ca6476065834c1480) io pw Z Z)&&(U (V vg) ja io Z Z))&&((U (V 0x2c7247343441300) 715 vb dm dm)&&(U (V 0x44f2c9) 45760 vb dm dm)))&&((U (V 0x8df2c7141) aa9 jc Z Z)&&(U (V 0x8df2c75845c1480) kg so Z Z)))&&((dm.all (fun a=>a==63||el.contains a))&&([63,4032,fp,fh].all (fun r=>(63::[4032,fp,fh]).contains r))))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma b7:(((((((((((dm.all (fun a=>a==fp||ea.contains a))&&([4032,fp,fh].all (fun r=>(fp::[4032,fh]).contains r)))&&(([4032,fh].all (fun r=>(4032::[fh]).contains r))&&([fh].all (fun r=>(fh::[]).contains r))))&&((U (V 0x8a140f6ca709647606103) 29444124699 gv dm dm)&&(U (V 0x40c2866046c3641700) gx gx dm dp)))&&((U (V 0x7db798247343300) sg gl dm dm)&&(U (V 0x60a6c4240) nj kl dm dq)))&&(((((U (V vg) 20719861779 iv Z Z)&&([63,4032,fp,fk,fh].all (fun r=>(fh::[63,4032,fp,fk]).contains r)))&&(([63,4032,fp,fk].all (fun r=>(4032::[63,fp,fk]).contains r))&&([63,fp,fk].all (fun r=>(63::[fp,fk]).contains r))))&&(([fp,fk].all (fun r=>(fk::[fp]).contains r))&&(ef.all (fun a=>dm.contains a))))&&((U (V 0x6167d6694814713892344382400) iu jf eo ek)&&(U (V 0x7ca808887344382401) ir ir ex ep))))&&(((((U (V 0x58a5084c7) kn ir en ex)&&(U (V 0x81e38c4c7506) oc gl dl dq))&&((U (V 0x89c79a8594c9506584284482541) 374865942 s5 Z Z)&&([fs,fl,fj].all (fun r=>(fl::[fs,fj]).contains r))))&&(([fs,fj].all (fun r=>(fs::[fj]).contains r))&&(U (V 0x81e69838c58a4c7506080) 20719940819 iz dq dl)))&&((U (V 0x85078a3097c43431c0) gv gv dq dm)&&(U (V 0x7597196d88d685240b34a3098854c57c4783) kt ke ds dl))))&&(((((fc.all (fun a=>ds.contains a))&&(U (V 0x7de8186d485374e8cd405583880) jj iu dv dl))&&((U (V 0x85274b5c98c6606705583880) jc ii dv dl)&&(U (V 0x6d675071064b34a4c9) 939527680 rb dv dl)))&&((U (V 0x89d6d685260a8c6786) jy jt dv dl)&&(U (V 0x8186d4852583880) tz gp dv dl)))&&((U (V 0x489284184784583880) 1625 jt dv dl)&&(dv.all (fun a=>a==63||ej.contains a)))))&&(((((((([63,fk,fh].all (fun r=>(63::[fk,fh]).contains r))&&(dv.all (fun a=>a==fh||fc.contains a)))&&(([fk,fh].all (fun r=>(fh::[fk]).contains r))&&(dv.all (fun a=>a==fk||eb.contains a))))&&((U (V vd) fx fx dp dv)&&(U (V ag4) ke ae6 dp dn)))&&((U (V 0x8d68537506cd70b30b60a6498854857847c3) kt ke dr dp)&&(U (V 0x4d17cd64c54b8476c6) 10907811840 vb du dm)))&&(((((U (V 0x68a6496c68047837c3882040840) 15267266574 jh dv dm)&&(U (V 0x8a18df6576d6715694753103141) lp aa5 ee eb))&&((U (V 0x85d89c8db5d5) jb jb er dz)&&(U (V 0x81e5cb58a549506080) od jq Z Z)))&&((U (V 0x5d389084f8cd141) it kq Z Z)&&(U (V 0x69838c58a549506080) 477216796 xl Z Z)))&&((U (V 0x6d45cf74e405583702) ac2 477216796 Z Z)&&(U (V 0x8de5d2) ri gp dl dl))))&&(((((U (V 0x89c7db859553) 26178748416 ko dl dl)&&(U (V 0x79a7d45476c6283882) tw ol dl dn))&&((dl.all (fun a=>a==fz||dz.contains a))&&([fm,fj,fz].all (fun r=>(fz::[fm,fj]).contains r))))&&(([fm,fj].all (fun r=>(fm::[fj]).contains r))&&(U (V 0x8a181e61474b5cb6ca58a709549686103080) fx gw du dl)))&&((U (V 0x6cd70c5475867847c3) ng gl dp dm)&&(U (V 0x6966d4712784803882) tn gp dp dm))))&&(((((U (V 0x7966d6895814694712) kr gp dp dm)&&(U (V 0x7d679489260a707686344302400) jf oj dp dn))&&((U (V 0x7968958521846c4283603240700) jo jh dp dm)&&(U (V 0x89250a6861035837836036c3242700540840) js je dw dp)))&&((U (V ab2) jw ii dw dl)&&(U (V 0x8a174b7096065c5583480) jc ii dw dl)))&&((U (V 0x6da75989084e8cd4c55842845032422c1) kt tq dw dl)&&(U (V 0x8d679488b4cb7ca806405344380) kv iu ds dl)))))&&((((((((U (V 0x89d8188d66d4794852) jy gp ds dl)&&(U (V 0x85260a6c6783583880) tz jt ds dl))&&((U (V 0x7ca887786344300) lw gl ds dq)&&(U (V 0x88c34a2c77c68c6) jr gl ds dm)))&&((U (V 0x81e8de48b58a506) jr gp dq dl)&&(U (V 0x89c7db85958a4c9) zx ko dq dl)))&&((U (V 0x89c6d678a489804503) nh gp dq dm)&&(U (V vd) 62159585337 jq Z Z)))&&(((((U (V 0x7968558926046c3700) 27262976025 jo Z Z)&&(U (V 0x8a174b709606103) jw jc Z Z))&&((Z.all (fun a=>a==4032||dq.contains a))&&([63,4032,fk,fh,fr,fm,fj,fz].all (fun r=>(4032::[63,fk,fh,fr,fm,fj,fz]).contains r))))&&((Z.all (fun a=>a==fh||ds.contains a))&&([63,fk,fh,fr,fm,fj,fz].all (fun r=>(fh::[63,fk,fr,fm,fj,fz]).contains r))))&&((Z.all (fun a=>a==63||dw.contains a))&&([63,fk,fr,fm,fj,fz].all (fun r=>(63::[fk,fr,fm,fj,fz]).contains r)))))&&(((((Z.all (fun a=>a==fk||du.contains a))&&([fk,fr,fm,fj,fz].all (fun r=>(fk::[fr,fm,fj,fz]).contains r)))&&((Z.all (fun a=>a==fr||dm.contains a))&&([fr,fm,fj,fz].all (fun r=>(fr::[fm,fj,fz]).contains r))))&&((Z.all (fun a=>a==fz||dr.contains a))&&(Z.all (fun a=>a==fm||dv.contains a))))&&((Z.all (fun a=>a==fj||dp.contains a))&&(U (V 0x8df7592c7141) oh fx Z Z))))&&(((((U (V 0x58a4c7) 19327427712 te dq dl)&&(U (V 0x74f70c5c95868c3880) 37449 jx dq dl))&&((dq.all (fun a=>a==fr||ef.contains a))&&([fr,fs,fm,fj].all (fun r=>(fr::[fs,fm,fj]).contains r))))&&((dq.all (fun a=>a==fs||et.contains a))&&([fs,fm,fj].all (fun r=>(fs::[fm,fj]).contains r))))&&((dq.all (fun a=>a==fm||fb.contains a))&&(dq.all (fun a=>a==fj||ei.contains a))))))&&((((((((U (V 0x8a181e61440f38c58a6ca5497094c7647686103080) jk gc du dq)&&(g6 jk 11 14 ek))&&((ek.all (fun a=>du.contains a))&&(U (V ve) 425985625 je ey eb)))&&((g6 425985625 9 14 ey)&&(g6 gc 11 14 ei)))&&((U (V 0x5d389084f8cd141) it kq ds dt)&&(U (V 0x4d289084f78d040) la kq ds dt)))&&(((((U (V 0x54f5cc84c4094898c47841842845832c0880) ks uu ds dm)&&(U (V 0x4d284f78d040) we 2662410 ds dt))&&((U (V 0x75c8855c58c4584) pe jx ds dl)&&(U (V 0x89374f5ce8cd4051035835036c3702542841) gm ua ds dn)))&&((U (V 0x796892604700) pu uz ds dl)&&(U (V 0x89c7db859798553) zq iv Z Z)))&&((ds.all (fun a=>a==fr||eh.contains a))&&([fr,fz].all (fun r=>(fr::[fz]).contains r)))))&&(((((ds.all (fun a=>a==fz||dy.contains a))&&([fz].all (fun r=>(fz::[]).contains r)))&&((g6 ix 11 14 (B 3039))&&((B 3039).all (fun a=>ds.contains a))))&&((U (V ac5) jk gc dl dq)&&(g6 jk 11 14 ee)))&&((ee.all (fun a=>dl.contains a))&&(U (V ag1) gw fx Z Z))))&&(((((U (V 0x8df7595d3141) s2 gw Z Z)&&(U (V 0x48e7ca7888878063445843024014c1) ir io fa em))&&((U (V 0x81e38c2065844824c1) ir io ez em)&&(U (V 0x8a181e6d661465340f38c103080) kn pw Z Z)))&&((U (V 0x81e38c2065844824c1) ir io Z Z)&&(U (V 0x7d6794887806344302) ux gl dx dm)))&&((U (V 0x80d88c78a7c81841c2) uy gl dx dn)&&(U (V 0x4d048e58d7ca788887806) pl kf Z Z)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma c8:(((((((((((U (V 0x59440e288) 1597824 vp Z Z)&&(U (V 0x553247343382300) sy jm Z Z))&&((U (V 0x7db81a798553247343382300) ob pn Z Z)&&(U (V 0x79448e34a58a7ca4074c7887806) iu kf Z Z)))&&((U (V 0x81e7de307387206346) ab7 gl dx dn)&&(U (V ag7) vm kh Z Z)))&&((U (V 0x5945d240e44c684702641740) ww wp dl dl)&&(U (V 0x71264c5085883874c74076865c2441740) 1864135 ww dx dl)))&&(((((U (V 0x5084c7) oc ab7 dx dx)&&(dx.all (fun a=>a==4032||ex.contains a)))&&(([63,4032,fp,fq,fh].all (fun r=>(4032::[63,fp,fq,fh]).contains r))&&(dx.all (fun a=>a==fq||en.contains a))))&&(([63,fp,fq,fh].all (fun r=>(fq::[63,fp,fh]).contains r))&&(dx.all (fun a=>a==fh||ep.contains a))))&&(([63,fp,fh].all (fun r=>(fh::[63,fp]).contains r))&&(dx.all (fun a=>a==63||ez.contains a)))))&&((((([63,fp].all (fun r=>(63::[fp]).contains r))&&(dx.all (fun a=>a==fp||fa.contains a)))&&((U (V 0x81e5cb58a549506080) jq od ed dz)&&(U (V 0x8cd30b4057c37831832831038412401c0880) ja jq ea ed)))&&((U (V 0x8a140f103) 20401172499 oo Z Z)&&(U (V 0x7de4d271060d64c) pp iv Z Z)))&&((U (V 0x8de81e5065842844822c25c0) oi so Z Z)&&(U (V 0x6c86476065035424c1480) af6 wq Z Z))))&&(((((U (V 0x6da5845035424c1480) ra vr Z Z)&&(U (V 0x89c6167966504cc68a5068c42c24415c0) yq ra Z Z))&&((U (V 0x8d655185048b78a309) ks yq Z Z)&&(U (V 0x79685054c80a3895068c42c25c0) pm ks Z Z)))&&((U (V 0x89c798) pu xq Z Z)&&(U (V 0x88c78a34a1847c41c0) lw gl dm dn)))&&((U (V 0x58d48c7ca707786606) rc gl dp dn)&&(U (V 0x616796694814712892286) 22554084672 xo dm dp))))&&(((((((([63,4032,fp,fq,fh,fl].all (fun r=>(4032::[63,fp,fq,fh,fl]).contains r))&&([63,fp,fq,fh,fl].all (fun r=>(fq::[63,fp,fh,fl]).contains r)))&&(([63,fp,fh,fl].all (fun r=>(fp::[63,fh,fl]).contains r))&&([63,fh,fl].all (fun r=>(fh::[63,fl]).contains r))))&&(([63,fl].all (fun r=>(63::[fl]).contains r))&&(U (V 0x79458a7ca4c7887806344302401) rp oj dp dn)))&&((U (V 0x7ca788887806344302401) tc oj dp dn)&&(U (V 0x4d058d48c7ca887786) kf oj dp dn)))&&(((((U (V 0x7ca788707686344302) 335545620 gl dp dn)&&(U (V 0x89c81a798) aa0 pg dp dp))&&((U (V 0x7d8713892) 20406075392 uz dp dl)&&(U (V 0x3cc38c40c50a489586803103783840080880) pm uu dp dm)))&&((U (V 0x48e3445843024014c1) 90134 rz dp dn)&&(U (V 0x81e38c4c7506) oc gl dn dn)))&&((U (V 0x81e58a4c7506) lv ol dn dn)&&(U (V wr) ku jd ds dp))))&&(((((U (V 0x8df5d32c7141) jd ku ds ds)&&(U (V 0x4ce588407184482301) vl vl dt dn))&&((U (V 0x7de4d271060d64c) pp iv dl dl)&&(U (V 0x7cd88c4c7586641700) 12483 ko dq dl)))&&((U (V 0x79680a5067c41c24c0) jd jd dq dx)&&(U (V 0x81e5065842844824c11c1) rp kf Z Z)))&&((U (V 0x38c2065844824c1) 91542 kh Z Z)&&(U (V 0x584480) lw jt dw dl))))&&((((([63,4032,fp,fq,fh,fr,fs,fl,fj].all (fun r=>(63::[4032,fp,fq,fh,fr,fs,fl,fj]).contains r))&&([4032,fp,fq,fh,fr,fs,fl,fj].all (fun r=>(4032::[fp,fq,fh,fr,fs,fl,fj]).contains r)))&&((Z.all (fun a=>a==fq||dl.contains a))&&([fp,fq,fh,fr,fs,fl,fj].all (fun r=>(fq::[fp,fh,fr,fs,fl,fj]).contains r))))&&((Z.all (fun a=>a==fp||dt.contains a))&&([fp,fh,fr,fs,fl,fj].all (fun r=>(fp::[fh,fr,fs,fl,fj]).contains r))))&&(([fh,fr,fs,fl,fj].all (fun r=>(fh::[fr,fs,fl,fj]).contains r))&&(Z.all (fun a=>a==fs||dn.contains a))))))&&(((((((([fr,fs,fl,fj].all (fun r=>(fs::[fr,fl,fj]).contains r))&&([fr,fl,fj].all (fun r=>(fj::[fr,fl]).contains r)))&&(([fr,fl].all (fun r=>(fr::[fl]).contains r))&&(Z.all (fun a=>a==fl||dx.contains a))))&&(([fl].all (fun r=>(fl::[]).contains r))&&(U (V 0x5515d08504c58857c43435838c3) lr it ee dy)))&&((U (V 0x7de4d275171060d) lr ii dl dl)&&(U (V 0x5d244c54c4097075866c33436417404c0) ad1 s3 dl dm)))&&((((([fs,fm,fj,fz].all (fun r=>(fm::[fs,fj,fz]).contains r))&&([fs,fj,fz].all (fun r=>(fs::[fj,fz]).contains r)))&&(([fj,fz].all (fun r=>(fj::[fz]).contains r))&&(U (V 0x49154f4ce40e58d50d5cc8497c88878c66c3642701740) rf ij dt dl)))&&((U (V 0x54c3895063431c24c0) rf rf dv dt)&&(U (V iq) ot lx dw dv)))&&((U (V ab1) re ob dw dn)&&(U (V 0x688647606) ou jm Z Z))))&&(((((U (V 0x7d84d271089064c) ae9 ko dl dl)&&(U (V 0x6966504ce604482301) 357912597 ra Z Z))&&((U (V 0x69671060a3444c21c0) 352321557 vp Z Z)&&(U (V 0x6966504ce60a307) vz vp Z Z)))&&((U (V 0x5842844c11c1) 4792338 vp Z Z)&&([fq,fk,fs,fj].all (fun r=>(fk::[fq,fs,fj]).contains r))))&&(([fq,fs,fj].all (fun r=>(fq::[fs,fj]).contains r))&&(U (V 0x89c79668a5067c41c2) lj ol dw dn))))&&(((((U (V 0x89c798584480) nj jt dw dl)&&(U (V 0x698206080) ad9 xi Z Z))&&((U (V 0x6da3ce5845035424c1480) vq im Z Z)&&(U (V 0x698206080) ae0 jp Z Z)))&&((U (V 0x89c79a7d85065842844821c24c0) jf kf Z Z)&&(U (V 0x89c7db81a798553247) tm tb Z Z)))&&((U (V ve) pg tm Z Z)&&(U (V ab1) re ob Z Z)))))&&((((((((U (V 0x7196d84d048f58d54c7c4783881840) zn vq Z Z)&&(U (V 0x7194d054f58d48c7ca849887786) xg zn Z Z))&&((U (V vg) 79059 kh Z Z)&&(U (V 0x8d68558955d56ca78a749489606) sq s5 Z Z)))&&((U (V 0x79a8d45457454856c3603842) ad6 sq Z Z)&&(U (V 0x85d8db7985d52c9) vj uq Z Z)))&&((U (V 0x5d32c7141) rd wq Z Z)&&(U (V 0x74b688606) vk rd Z Z)))&&(((((U (V wt) 7722845 wz Z Z)&&(U (V iq) ot lx dl dm))&&((U (V 0x7db8597983433c1300) af7 oo Z Z)&&(U (V 0x40c5494c75866046c3641) pt kq Z Z)))&&((U (V iq) lx ot dl dm)&&(U (V ag6) tr kh Z Z)))&&((U (V 0x7595d3141) sc ra Z Z)&&(U (V 0x6982065c5584482) 872418612 vi Z Z))))&&(((((U (V 0x7595d32c7141) vs wx Z Z)&&(U (V 0x64e608307) 29120 sh Z Z))&&((U (V 0x7ca808688707786606344382300) 352322901 ab6 Z Z)&&(U (V 0x89c7d678a60a487) rc ol dl dn)))&&((U (V vf) vn lg dq dl)&&(U (V 0x6d83cc2841831c1240) gx gx dv dm)))&&((U (V iq) lg gx dx dq)&&(U (V 0x58a5494c7) 108186 kq Z Z))))&&(((((U (V ag5) lg gx Z Z)&&(U (V ve) tm pg du dp))&&((U (V vf) vn lg Z Z)&&(U (V 0x6986d85062845842424821c14c1540) xh ra Z Z)))&&((U (V 0x7595d3141) 511180830 ac2 Z Z)&&(U (V 0x71538c40c3cc44c80a8897888c66045046835837424825c0) uj 7722845 Z Z)))&&((U (V 0x5d58d46d44d164e489749788307606686806583882401700) 255591375 uj Z Z)&&(U (V vg) 318768339 ae7 Z Z)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma c4:((((((((((([63,4032,fp,fq,fk,fr,fs,fl,fm,fj].all (fun r=>(fk::[63,4032,fp,fq,fr,fs,fl,fm,fj]).contains r))&&([63,4032,fp,fq,fr,fs,fl,fm,fj].all (fun r=>(fs::[63,4032,fp,fq,fr,fl,fm,fj]).contains r)))&&(([63,4032,fp,fq,fr,fl,fm,fj].all (fun r=>(fj::[63,4032,fp,fq,fr,fl,fm]).contains r))&&([63,4032,fp,fq,fr,fl,fm].all (fun r=>(fr::[63,4032,fp,fq,fl,fm]).contains r))))&&(([63,4032,fp,fq,fl,fm].all (fun r=>(fl::[63,4032,fp,fq,fm]).contains r))&&([63,4032,fp,fq,fm].all (fun r=>(fm::[63,4032,fp,fq]).contains r))))&&(([63,4032,fp,fq].all (fun r=>(4032::[63,fp,fq]).contains r))&&([63,fp,fq].all (fun r=>(fq::[63,fp]).contains r))))&&((((([63,fp].all (fun r=>(fp::[63]).contains r))&&(U (V 0x79680a5068c42c25c0) ku ku dp ds))&&((U (V 0x5cb58a549) ln jb ed dz)&&(U (V 0x3cb34a7493896c87078c3842881) 58254 ln eu ed)))&&((U (V 0x7556d47133cb34a3898c3842881) 3727374 ln eu ed)&&(U (V 0x594553288247343402300) sy kh dv dn)))&&((U (V 0x3cb34a7493097076c68c3881840) 45771 ln eu ed)&&(eu.all (fun a=>dt.contains a)))))&&(((((eu.all (fun a=>dv.contains a))&&(g6 rf 10 14 eu))&&((g6 je 9 14 eb)&&(U (V 0x69858a549506080) lh jp ej ej)))&&((U (V 0x7178d66166558534858857847c3) iv it ee dy)&&(U (V 0x7d46d4553489649788606686806583882700) pn uw ej ee)))&&((U (V 0x71580a8897887c65046045836834826424c0) re uw ej ee)&&(g6 kk 10 14 ej))))&&(((((g6 gc 11 14 fb)&&(fb.all (fun a=>dq.contains a)))&&((g6 ix 11 14 fc)&&(g6 jk 11 14 er)))&&((er.all (fun a=>dl.contains a))&&(U (V 0x74f70e6cd5c95885478048c37c3882841141) tg gm dv dr)))&&((U (V 0x7d854f6cd84c48c5c97478c6583701880) rt lk dv dl)&&(U (V 0x8db81a8597985d35532c72473c5343382300) 48330181485 se dv dn))))&&((((((((U (V 0x8997505cf8cd6ca58a549847385684203) vo gm dt dr)&&(U (V 0x5504cf58d48c7ca6ca889649847707786606) ph iy du dq))&&((du.all (fun a=>a==fl||ew.contains a))&&(U (V vf) kz gz dq dl)))&&((U (V 0x89c7db81a859798553247) kc kc ds du)&&(U (V 0x8a18de6d6694752) yy gp dr dm)))&&((U (V 0x6ca78a7494896065c55458458858c35832c0) 44722028585 ks Z Z)&&(U (V 0x79a8d45457454852c56c3603183842240) ad5 rk dr dl)))&&(((((U (V 0x8db7db81a8597597985535d33c5343382300) 16361779200 um dv dr)&&(U (V iq) nf li Z Z))&&((U (V 0x7595d32c7) px xh Z Z)&&(U (V 0x8df7592c7) yu rq dq dq)))&&(([4032,fk].all (fun r=>(fk::[4032]).contains r))&&([4032].all (fun r=>(4032::[]).contains r))))&&((U (V 0x8df7595d32c7) ph gb Z Z)&&(U (V 0x71969879448e34a58a7ca3c95498494074c7887806) gz ph Z Z))))&&(((((U (V vf) kz gz Z Z)&&(U (V 0x5d52c93c5382300) 3461952 rd Z Z))&&((U (V 0x79b8997d6694814852) tf gp dv dm)&&(U (V 0x89c6d678a68a489206) 469763840 jt dv dl)))&&((U (V 0x81e69838c206) kz iy dx dm)&&(U (V 0x40c38c50a5494c75866046c3702641) tp ua dn dn)))&&((U (V ag2) iy gz Z Z)&&(U (V 0x68a7096086c6784504803583842482880540) 31632654336 re Z Z))))&&((((([4032,fp,fq,fk,fh,fr,fs,fl,fm,fj].all (fun r=>(fs::[4032,fp,fq,fk,fh,fr,fl,fm,fj]).contains r))&&([4032,fp,fq,fk,fh,fr,fl,fm,fj].all (fun r=>(fr::[4032,fp,fq,fk,fh,fl,fm,fj]).contains r)))&&(([4032,fp,fq,fk,fh,fl,fm,fj].all (fun r=>(fj::[4032,fp,fq,fk,fh,fl,fm]).contains r))&&([4032,fp,fq,fk,fh,fl,fm].all (fun r=>(fl::[4032,fp,fq,fk,fh,fm]).contains r))))&&(([4032,fp,fq,fk,fh,fm].all (fun r=>(fm::[4032,fp,fq,fk,fh]).contains r))&&([4032,fp,fq,fk,fh].all (fun r=>(fq::[4032,fp,fk,fh]).contains r))))&&(([4032,fp,fk,fh].all (fun r=>(fh::[4032,fp,fk]).contains r))&&([4032,fp,fk].all (fun r=>(4032::[fp,fk]).contains r))))))&&((((((((U (V 0x75c8d86d68526518914cf7cd78d) rj iv dv dl)&&(g6 li 11 14 fa))&&((fa.all (fun a=>dt.contains a))&&(g6 jk 11 14 ew)))&&((U (V ac5) jk gc dx dm)&&(g6 jk 11 14 ez)))&&((ez.all (fun a=>dx.contains a))&&(U (V 0x81e69838c206080) zm gc dx dm)))&&(((((g6 zm 11 14 ex)&&(ex.all (fun a=>dx.contains a)))&&((g6 jk 11 14 ep)&&(ep.all (fun a=>dx.contains a))))&&((g6 jk 11 14 en)&&(en.all (fun a=>dx.contains a))))&&((g6 zm 11 14 dx)&&(g6 nf 11 14 (B 3963)))))&&((((((B 3963).all (fun a=>dn.contains a))&&(g6 nf 11 14 (B 3951)))&&(((B 3951).all (fun a=>dn.contains a))&&(U (V 0x7967d468d70c1841c2) lj gl Z Z)))&&((U (V 0x6985cb58a506080) sd tk ed dz)&&(U (V 0x6d82c5284183240) kp kp es ed)))&&((U (V 0x8a174b7095c5583) og jx dw dl)&&(U (V 0x8a15c5583480) 44023414825 ul Z Z))))&&(((((U (V 0x8de140) 60129542200 zu dr dm)&&(U (V 0x8df7592c7141) oh fx fe es))&&((g6 oh 10 14 fe)&&(g6 gc 11 14 et)))&&((U (V vd) 53435436145 kx dy dy)&&(U (V 0x8a181e6d66145cb74b709686103080) lp kx dy dy)))&&((U (V 0x8df7595d32c7141) 25087968727 pd ff dy)&&(g6 25087968727 11 14 ff)))))&&((((((((g6 nf 11 14 eo)&&(eo.all (fun a=>dn.contains a)))&&((g6 nf 11 14 dn)&&(U (V 0x8de44c140) zf oo Z Z)))&&((U (V 0x7de4d275171060d) lr ii Z Z)&&(U (V 0x8a18de40f44c103140) yn oo Z Z)))&&((eg.all (fun a=>dr.contains a))&&(eg.all (fun a=>dt.contains a))))&&(((((U (V 0x5cb58a5494c7) 62277267130 ya eg eg)&&(U (V 0x7db4cf649889707606786343583401300480) 184595147 ke dt dl))&&((U (V 0x8a181e8de6d661465375240f38c44c103080140) sp ta Z Z)&&(U (V 0x8de44c6c3641740) rj oo Z Z)))&&((U (V 0x6148d45d14913c58036836c3842380740540) uo ad5 dt dr)&&(U (V 0x81e69838c5cb549506) sr uo dt dt)))&&((U (V 0x5945d240e44c6c3702641740) 3993615 ad1 dl dl)&&(U (V 0x49130b4cb3c9549387346506040080140) 178923 3993615 dt dl))))&&(((((U (V 0x8a140f74b6ca7096476065c55834c1480) lq zd dt dt)&&(U (V 0x8a181e71561440f38c6ca6865c57452c55834824c16411c1) yw lq dt dt))&&((U (V 0x8a17576d671569465340f103) 58902405174 yw dt dt)&&(U (V 0x81e69838c2065c55844824c1) 58888252854 lq dt dt)))&&((U (V 0x8a140f74b5cb6ca58a709549) sk rh ec dz)&&(U (V 0x8df2c7) jr ol dr dn)))&&((U (V 0x85c8d64cb7ca649) yf ko dr dl)&&(U (V 0x4915504cf70f6cd74c8478c62838812412c0) sk s3 dr dm))))&&(((((dr.all (fun a=>a==fp||eg.contains a))&&(U (V 0x81e69838c5cb58a549506) uf ll dr dr))&&((U (V 0x445382300) vh rd Z Z)&&(U (V 0x74b688606445382300) xe rd Z Z)))&&((U (V 0x81a6d48d444f5cf54f74e84e3092c9489608788) 48330365760 wy dt dr)&&(U (V 0x8a171540f74b5cb6ca688508) yj uo dt dt)))&&((U (V 0x89c6167966504cc68a80a3875068c42c24415c0) uk vs Z Z)&&(U (V 0x8578148922c92863c5382400) 30064887552 rd Z Z)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma e0:((((((((((U (V 0x5d55942c92883c5402300) 6657600 rd Z Z)&&(U (V 0x85789254b8085085863c5382400) 30072225792 rd Z Z))&&(U (V 0x48b84b5c95088088c63c5382440) 47244823296 rd Z Z))&&(U (V 0x5d584b8087863c5382300) 13962104832 rd Z Z))&&((((U (V 0x85d89c8db81a7985d544f2c9) ac1 xy Z Z)&&(U (V 0x5cb58a549508) ug uf dr dr))&&([4032,fp,fk,fh].all (fun r=>(fp::[4032,fk,fh]).contains r)))&&((dr.all (fun a=>a==4032||ed.contains a))&&([4032,fk,fh].all (fun r=>(4032::[fk,fh]).contains r)))))&&((((U (V 0x8cd5cc40b7098875867453c56c3841540) rh 178923 dr dt)&&(g6 gb 10 14 ec))&&(g6 fx 10 14 es))&&(U (V 0x8a18df64b6ca7097476064c5583480) kx aa1 Z Z)))&&((((ed.all (fun a=>dr.contains a))&&(ed.all (fun a=>dq.contains a)))&&(g6 fx 10 14 ed))&&((g6 ix 11 14 dy)&&(U (V ag1) gw fx dz ed))))&&(((((((g6 gw 10 14 dz)&&(U (V 0x8df7594cb58a549508141) xz s2 Z Z))&&(U (V 0x79685054c80a3895067c48c43431c22c21414c05c0) si fu Z Z))&&(U (V 0x38c58a5494c7506080) vc ua dn dn))&&((((U (V 0x5524d23431833012413c01c0) s3 s3 dn dm)&&(U (V 0x75570f7ca6495c74c78c6586346784603441481880400300) ym 7190235 dl dn))&&(U (V 0x5c55844c1480) 55616683251 lq dw dl))&&((U (V 0x7da71979475358d60d5cc48c5456c48423c0) sc th du dn)&&(U (V 0x8a181e74b709686103080) oe jc Z Z))))&&((((U (V wr) ku jd dq dx)&&(U (V 0x5d244c140) 14377014 wp dl dl))&&(U (V ab0) 11998593024 sq Z Z))&&((U (V 0x85c6da7967556145d24c57c4642) tk 11998593024 Z Z)&&(U (V 0x5cb58a5084c7) 906194358 wv dq dl))))&&((((U (V 0x69838c5062c55c52845844821c14c1) 869219520 wv dq dl)&&(U (V 0x71240c5cb74b5086884c7647586) 10385856 ww dq dl))&&(U (V 0x8de48b58a508) yl gp dr dm))&&((U (V 0x89c8d64d165054b6ca485604804203381080) 55834791220 vr Z Z)&&(dz.all (fun a=>dl.contains a))))))&&(((((((U (V 0x81e5065c52c5584284482) yk so Z Z)&&(U (V 0x8d675289070c80a6864c53441c2) oe kh dw dn))&&(U (V 0x7d67968148924d2344382400) oi iu ds dl))&&(U (V 0x71580a8897888c66045046835837424825c0) 57811402752 re Z Z))&&((((U (V 0x81689078a3444c21c0) 22548578325 vp Z Z)&&(U (V ab2) 52613349425 ul Z Z))&&([63,fq,fk].all (fun r=>(63::[fq,fk]).contains r)))&&(([fq,fk].all (fun r=>(fq::[fk]).contains r))&&(U (V 0x8de44c48b58a5084c7140) yg ta Z Z))))&&((((U (V 0x8a140f74b6ca6476065c55834c1480) 54774414528 sp Z Z)&&(U (V wt) 903306613 ac1 Z Z))&&(U (V 0x40e5495884c76846c3641) vv kq Z Z))&&(U (V 0x7596d84d148f54c1832c1240) 688036416 af6 Z Z)))&&((((U (V 0x3cc40c38c68a6085885c52c57455041846c44822424c11c1641540) 14646775 ad4 Z Z)&&([63,4032,fp,fq,fk,fh].all (fun r=>(fq::[63,4032,fp,fk,fh]).contains r)))&&([63,4032,fp,fk,fh].all (fun r=>(4032::[63,fp,fk,fh]).contains r)))&&(([63,fp,fk,fh].all (fun r=>(fh::[63,fp,fk]).contains r))&&([63,fp,fk].all (fun r=>(fk::[63,fp]).contains r))))))&&(((((((U (V 0x7595d32c7141) 1039404925 xf Z Z)&&(g6 li 11 14 ea))&&(g6 zr 10 14 ev))&&(g6 gc 11 14 el))&&((((g6 js 9 14 ef)&&(g6 ix 11 14 eh))&&(U (V ag4) po po em ea))&&((g6 po 10 14 em)&&(g6 gc 11 14 dm))))&&((((g6 li 11 14 dt)&&(g6 jk 11 14 du))&&(U (V 0x8a181e40f38c7096086475834824c1) tg ke dw dl))&&((U (V 0x8a181e71561440f38c5834824c1641) 15036112910 ke dw dl)&&(U (V 0x8df5d32c7141) 33294125023 si Z Z))))&&((((g6 gc 11 14 dq)&&(g6 yc 12 14 ds))&&(g6 jk 11 14 dl))&&((U (V 0x81e69838c080) 50164064302 sp Z Z)&&(U (V 0x6d66504cf60a489307) 426088000 xh Z Z)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma j3:((((((((d6 vb 8256 137344 255 0 0 4 Vr)&&(d6 la 1077936152 25772163073 ju 32 33 6 Vs))&&((d6 zp 2281702400 26071794304 rg 2080 2210 7 Ui)&&(d6 it 34363932696 25780289568 ju 2080 2210 7 Ul)))&&((d6 ua 5251096 2736134 gq gy 0x8e38e3861 8 Uo)&&(d6 xt 134225928 33587202 511 0 0 4 Up)))&&((d6 se af3 36491904 ft gy 0x9228a28a2 9 Uq)&&(d6 79040 9280 69760 511 0 0 4 Ur)))&&(((((d6 nf 223356224 304992896 fw fo 0x9a69a49218a28a2 11 Us)&&(d6 gp 5373952000 17180131328 255 0 0 4 Ut))&&((d6 jh ac0 zz ju 2080 2145 6 Uu)&&(d6 kx 35584475208 9126808097 gn jn 0x218e38e3 8 Uv)))&&((d6 jh ac0 zz ju 0 0 6 Uw)&&(d6 pk 3221226584 25769804419 gn jv 0x23861 8 Ux)))&&((d6 sh 16785472 33558656 511 0 0 3 Uz)&&(d6 vc 9304 103043 gq jv 0x238a2 7 Va))))&&(((((d6 gl ab9 4224 255 0 0 4 Vb)&&(d6 ii 35454451712 17993826304 ju 0 0 5 Vc))&&((d6 74880 9216 65664 15 0 0 3 Ge)&&(d6 lh 206569496 270532612 rg 0 0 5 Gh)))&&((d6 xj 138412056 304611330 ju 0 0 4 Gi)&&(d6 kp vy ad3 gn il 0x861860 6 Gj)))&&((d6 aa8 ab8 8623489664 ju 32 32 5 Gl)&&(d6 af8 150995008 2359808 511 0 0 3 Gm))))&&(((((d6 aa6 ab8 8626373248 gq 2080 2273 7 Gn)&&(d6 ae4 134218776 268534272 65535 32 32 5 Go))&&((d6 th 3372228608 8626409472 gq 32 32 7 Gq)&&(d6 yr 34363932672 17993760768 4095 32 32 5 Gr)))&&((d6 jf 89128976 af1 ju 2080 2210 7 Gu)&&(d6 od 38659948568 25780289572 gn il 0x8a18e3 8 Gv)))&&((d6 zo 3376414744 26074677251 ft jv 0x218a2 10 Gw)&&(d6 aa7 3372228672 8623526528 gn il 0x8e38e1 8 Gy))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma j4:((((((((d6 aa2 2151686144 17482448896 32767 32 32 5 Gz)&&(d6 po 3242206272 17482715264 jg gy 0x921862965 10 Ha))&&((d6 jp vy 268435969 rg jv 0x228a2 7 Hc)&&(d6 ae3 138412032 270532608 15 0 0 3 Hd)))&&((d6 ad8 tv 304873479 jg 32 32 10 Hf)&&(d6 gl ab9 4224 255 0 0 3 Hi)))&&((d6 ut 37580972096 137344 ju 32 33 5 Hj)&&(d6 pl 6442460416 17179951232 ju 32 33 6 Hn)))&&(((((d6 ir 6442460432 17179951238 gn jv 0x23861 8 Ho)&&(d6 lu 6649020416 26074415104 gn 2080 2275 8 Hp))&&((d6 lm sw 26575112704 gn jv 0x21861 7 Hy)&&(d6 jj 35584475144 9126805537 ju 0 0 5 If)))&&((d6 jq 35433481304 25769806369 gn il 0x861861 7 Ig)&&(d6 aa5 6644826120 8626110470 gn jv 0x218e3 8 It)))&&((d6 2662410 8200 2654210 255 0 0 4 Je)&&(d6 sj 35437675608 25780554273 ft gi 0x249218628a2 9 Jf))))&&(((((d6 yd 35588669464 26585858081 ft ig 0x9228a08e38e4 9 Jh)&&(d6 L9 6447695120 17180393606 gq 2080 2145 6 Jp))&&((d6 tb 7521436992 17180655744 ue 32 32 6 Jq)&&(d6 jd ab5 aa4 ft il 0x8618e3 8 Jr)))&&((d6 pn af4 2359813 gq 32 32 6 Js)&&(d6 L0 7521445184 17180741760 ft gi 0x228a0861922 8 Jt)))&&((d6 wp 5251088 872455 ue 32 32 6 Ju)&&(d6 wq 1048896 786567 rg 0 0 3 Kb))))&&(((((d6 vr 155189272 304873475 gq jv 0x22860 6 Kc)&&(d6 ta 7521443856 17180741639 ft gy 0x9218a28a0 8 Kd))&&((d6 xo 89130304 268697600 16383 32 32 5 Ke)&&(d6 pg 89130320 af1 ue il 0x8628a0 7 Kg)))&&((d6 jd ab5 aa4 ft gy 0x9218a28a2 9 Kh)&&(d6 St 5373953360 17180217349 jg 2080 2080 8 Ki)))&&((d6 ob 7517249856 807040 gq jv 0x228a0 7 Kk)&&(d6 s3 8264 2921091 ag3 2080 2145 6 Kw))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma j5:((((((((d6 uq 35433480256 8600685056 rg 0 0 3 Lj)&&(d6 wz af4 547621413 ft gy 0x8e38a2821 7 Lk))&&((d6 ot 219160904 36491911 gr gi 0x228a38e38e4 9 Lm)&&(d6 wx 89130320 813959205 ga il 0x8a2820 7 Ln)))&&((d6 ab6 7516201280 20608 rg 32 32 4 Lo)&&(d6 li 89138512 302862471 fw ig 0x9258628e38e0 9 Lp)))&&((d6 xf vw 304874119 fy fo 0x8648628a28a28e0 9 Lz)&&(d6 rf 1057096 2937479 jl jn 0x228e28a3 10 Mc)))&&(((((d6 uw 7605321728 17482645504 gq 32 32 8 Md)&&(d6 kc ab4 zy fw 32 33 10 Mg))&&((d6 kc ab4 zy fw 32 32 10 Mh)&&(d6 rk 35584475200 9137555968 gq jv 0x218a2 6 Mm)))&&((d6 um 39947599880 9137553445 ga gi 0x248e18628a3 8 Mn)&&(d6 af2 af5 2413056 gn 32 32 4 Mt)))&&((d6 tk 72351760 813695012 ju 32 33 5 Nb)&&(d6 kp vy ad3 gn 32 34 8 Nc))))&&(((((d6 pd zh aa3 fw il 0x8a18a2 11 Nf)&&(d6 ya 36511424536 25781043234 gj jn 0x238a38e2 9 Ng))&&((d6 ze 37731967040 9160530560 ft jv 0x21862 8 Nh)&&(d6 zd 37731967048 9160530595 gr gi 0x248e3921861 10 Ni)))&&((d6 rh 34498150400 26585825280 ag3 32 32 8 Nj)&&(d6 yi zi 17993828352 gj 32 32 9 Nl)))&&((d6 ll sw zw gj gy 0x8618e38e3 8 No)&&(d6 ll sw zw gj il 0x8e38e3 8 Np))))&&(((((d6 wy af5 547805696 gj 2080 2210 6 Nq)&&(d6 yx 39947600192 9137740288 fw gy 0x8a28a58a5 9 Nr))&&((d6 yo 35454452800 17994029056 0x3fffffffffffff 2080 2081 7 Ns)&&(d6 yh zi 17994045440 fy jn 0x25861862 9 Nt)))&&((d6 xy 39733691712 25780804096 gr ig 0x924924924821 8 Nu)&&(d6 zj zl 8804352 gn 32 32 4 Nx)))&&((d6 aa1 3242198080 17482645632 gn 2080 2080 6 Oa)&&(d6 7190235 4203608 2986627 gj gy 0x8a49228a0 9 Oc))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z5:(((((d6 lq 37601944640 18028107904 gr 32 32 10 Od)&&(d6 pd zh aa3 fw 32 32 10 Oh))&&((d6 wv 72359952 847986726 jl il 0x8e1860 8 Ok)&&(d6 zg 41876988224 9328768 ga 32 32 7 Ol)))&&((d6 lp 38727057424 17993564196 gn 32 32 7 Oq)&&(d6 zk zl 8652837 gn 32 32 4 Ov)))&&((d6 ad7 84943168 579754112 gj 32 32 6 Ow)&&((d6 ad4 af3 581884544 ac6 fo 0x8649228a29248a2 8 Ox)&&(d6 yc sv 26586094113 wc 32 32 12 Pb))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma c6:(((((((m6 gm sx s7 gq)&&(m6 gx vx vu ft))&&(m6 gc ly ld fw))&&((m6 gb ky lc ft)&&(m6 je tv xr gq)))&&((((m6 gz uc s8 ft)&&((m6 gv ud s9 ft)&&(m6 iz wf va jg)))&&(m6 fx jz kd ga))&&((m6 gw ur uv ga)&&(m6 ix sv zv fw))))&&((((m6 fu iw ip fy)&&(m6 ij su s6 jl))&&(m6 lx 5252440 3003015 gr))&&((m6 im wo vt gj)&&(m6 gk nl ni fv))))&&((((m6 kk vw af0 gj)&&((m6 b6 ie ik fg)&&(m6 gg lf km gf)))&&(m6 ib rl ro fv))&&((m6 gu pf pv gh)&&(m6 ic rm rr ga))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f1:((((((((((c5 gm jv 0x21863 8 Vt)&&(c5 gm 32 32 8 Uj))&&(c5 gm 32 32 8 Uk))&&(c5 gm 32 32 8 Um))&&((((c5 gm il 0x8e3861 8 Un)&&(c5 gx 32 32 9 Uy))&&(c5 gx ig 0x964863924921 9 Gf))&&(c5 gx gi 0x218e4924921 9 Gg)))&&((((c5 gx fo 0x8a3924924924921 9 Gk)&&(c5 gc fo 0x9669a38e49218a2 11 Gp))&&(c5 gb gy 0x922962922 10 Gs))&&(c5 gc 32 32 11 Gt)))&&((((c5 gc 32 32 11 Gx)&&(c5 gc 32 32 11 Hb))&&(c5 je ig 0x9649249248a1 9 He))&&(c5 gc 32 32 11 Hg)))&&(((((((c5 je 32 32 8 Hh)&&(c5 je ia 0x218a18e38e38e3 8 Hk))&&(c5 gc il 0x8a28a3 11 Hl))&&(c5 gc 32 33 11 Hm))&&((((c5 gb 32 32 9 Hq)&&(c5 gb 32 32 9 Hr))&&(c5 gz 32 32 9 Hs))&&(c5 gz 32 32 9 Ht)))&&((((c5 gz 32 33 9 Hu)&&(c5 gz 32 33 9 Hv))&&(c5 gz gi 0x238e2924924 9 Hw))&&(c5 gb 32 32 9 Hx)))&&((((c5 gb gi 0x238e3924861 9 Hz)&&(c5 gc jn 0x248628a2 11 Ia))&&(c5 gv 32 32 9 Ib))&&(c5 gv 32 32 9 Ic))))&&(((((((c5 gv 32 33 9 Id)&&(c5 gv 32 32 9 Ie))&&(c5 gv fo 0x8e38e4924921861 9 Ih))&&(c5 gc ac8 ac7 11 Ii))&&((((c5 iz 32 32 9 Ij)&&(c5 iz 32 33 9 Ik))&&(c5 iz 32 32 9 Il))&&(c5 iz gi 0x24864924922 9 Im)))&&((((c5 fx 32 33 9 In)&&(c5 fx 32 32 9 Io))&&(c5 fx 32 33 9 Ip))&&(c5 fx fo 0x8e49249249248a2 9 Iq)))&&((((c5 fx 32 32 9 Ir)&&(c5 fx 32 32 9 Is))&&(c5 gw 32 32 9 Iu))&&(c5 gw 32 33 9 Iv))))&&(((((((c5 gw 32 32 9 Iw)&&(c5 gw ia 0x249249249228e1 9 Ix))&&(c5 je ig 0x8618e38e38e3 8 Iy))&&(c5 fx jn 0x228628a0 9 Iz))&&((((c5 fx gi 0x249249228a0 9 Ja)&&(c5 fx fo 0x9249249249228e1 9 Jb))&&(c5 fx fo 0x9228e38e38e3861 9 Jc))&&(c5 gc fo 0x9a69a68e1861861 11 Jd)))&&((((c5 ix ia 0x228629a1864966 11 Jg)&&(c5 ix fo 0x8a18668649259a6 11 Ji))&&(c5 ix fo 0x8629a18649269a6 11 Jj))&&(c5 fu 32 33 10 Jk)))&&((((c5 fu 32 33 10 Jl)&&(c5 fu 32 33 10 Jm))&&(c5 fu 32 33 10 Jn))&&(c5 fu 32 33 10 Jo))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f2:((((((((((c5 fu ia 0x259639658618a2 10 Jv)&&(c5 fu 32 33 10 Jw))&&(c5 fu 32 33 10 Jx))&&(c5 fu 32 33 10 Jy))&&((((c5 fu 32 33 10 Jz)&&(c5 fu 32 33 10 Ka))&&(c5 fu ia 0x239249259618a2 10 Kf))&&(c5 fu gi 0x249618a28a0 10 Kj)))&&((((c5 fu gy 0x9658a28e0 10 Kl)&&(c5 fu 32 32 10 Km))&&(c5 fu 32 32 10 Kn))&&(c5 fu gi 0x239259658e3 10 Ko)))&&((((c5 fu ia 0x268659a49228a2 10 Kp)&&(c5 fu fo 0x9669249249228a2 10 Kq))&&(c5 fu fo 0x8e49249248a28a2 10 Kr))&&(c5 ij 32 33 9 Ks)))&&(((((((c5 ij 32 33 9 Kt)&&(c5 ij 32 33 9 Ku))&&(c5 ij 32 33 9 Kv))&&(c5 ij gi 0x228a4924924 9 Kx))&&((((c5 lx 32 32 10 Ky)&&(c5 im il 0x8e18a2 8 Kz))&&(c5 im 32 31 8 La))&&(c5 im jn 0x23860862 8 Lb)))&&((((c5 im 32 33 8 Lc)&&(c5 im ia 0x249249218628a2 8 Ld))&&(c5 gk gi 0x249a68a38e0 11 Le))&&(c5 gk 32 31 11 Lf)))&&((((c5 kk 32 32 8 Lg)&&(c5 kk fo 0x8618618a28a28a2 8 Lh))&&(c5 lx 32 33 9 Li))&&(c5 lx gy 0x8638e38e4 9 Ll))))&&(((((((c5 gk fo 0x9669a18618a28a1 11 Lq)&&(c5 gk 2080 2145 11 Lr))&&(c5 gk 32 33 11 Ls))&&(c5 gk 32 33 11 Lt))&&((((c5 gk 32 33 11 Lu)&&(c5 gk 32 33 11 Lv))&&(c5 gk 32 31 11 Lw))&&(c5 gx ig 0x8618a28a28a2 8 Lx)))&&((((c5 gk gi 0x239259628a2 11 Ly)&&(c5 gk ac4 ac3 11 Ma))&&(c5 b6 gi 0x249678a3924 14 Mb))&&(c5 kk il 0x8618a2 10 Me)))&&((((c5 gg 2080 2210 11 Mf)&&(c5 gg 32 32 11 Mi))&&(c5 gg 2080 2145 11 Mj))&&(c5 gg 32 32 11 Mk))))&&(((((((c5 gg 2080 2146 11 Ml)&&(c5 gb gy 0x8e38e1863 8 Mo))&&(c5 gb 32 32 8 Mp))&&(c5 gb 32 32 8 Mq))&&((((c5 gb 32 31 8 Mr)&&(c5 gb jn 0x228a3861 8 Ms))&&(c5 gg fo 0x9a69a59668a2862 11 Mu))&&(c5 gg 32 33 11 Mv)))&&((((c5 gg 32 34 11 Mw)&&(c5 gg 32 33 11 Mx))&&(c5 gg 32 34 11 My))&&(c5 gg fo 0x9259658a28a28a3 11 Mz)))&&((((c5 b6 fo 0x9278a4924924965 14 Na)&&(c5 fx fo 0x9259a49658e3861 10 Nd))&&(c5 ib 32 34 11 Nk))&&(c5 ib 32 33 11 Nm))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma n0:(((((((c5 ib 32 35 11 Nn)&&(c5 ib ia 0x228a38e48618a2 11 Nv))&&(c5 ib 32 35 11 Nw))&&((c5 ib ia 0x279a49669a28a2 11 Ny)&&(c5 b6 fo 0x8e79648a38e38a4 14 Nz)))&&((((c5 fx ig 0x9258e4961862 10 Ob)&&((c5 gu 32 33 12 Oe)&&(c5 gu 32 33 12 Of)))&&(c5 ic il 0x8e38e1 9 Og))&&((c5 gu 32 33 12 Oi)&&(c5 gu 32 35 12 Oj))))&&((((c5 gu gi 0x259e49e38e3 12 Om)&&(c5 gu 32 34 12 On))&&(c5 ic 32 32 8 Oo))&&((c5 ic gy 0x8e38628a2 8 Op)&&(c5 ic 2080 2081 8 Os))))&&((((c5 ic il 0x8a2862 8 Ot)&&((c5 ic fo 0x9249218628a28a2 8 Ou)&&(c5 gu ag0 af9 12 Oy)))&&(c5 b6 fo 0x9259658628e4924 14 Oz))&&((c5 b6 ig 0x8e38e3924965 14 Pa)&&(c5 b6 ji wh 14 Pc))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 vb 8256 137344 255 0 0 4 [] Vr dm)&&(a5 la 1077936152 25772163073 ju 32 33 6 [] Vs dm))&&(a5 gm sx s7 gq jv 0x21863 8 [] Vt es))&&(a5 zp 2281702400 26071794304 rg 2080 2210 7 [] Ui et))&&((((a5 gm sx s7 gq 32 32 8 [63] Uj ec)&&(a5 gm sx s7 gq 32 32 8 [63,fk] Uk dz))&&(a5 it 34363932696 25780289568 ju 2080 2210 7 [] Ul dy))&&(a5 gm sx s7 gq 32 32 8 [63,fq,fk] Um dy)))&&((((a5 gm sx s7 gq il 0x8e3861 8 [63,fq,fk,fh] Un dr)&&(a5 ua 5251096 2736134 gq gy 0x8e38e3861 8 [] Uo dn))&&(a5 xt 134225928 33587202 511 0 0 4 [] Up dt))&&(a5 se af3 36491904 ft gy 0x9228a28a2 9 [] Uq dt)))&&((((a5 79040 9280 69760 511 0 0 4 [] Ur dn)&&(a5 gp 5373952000 17180131328 255 0 0 4 [] Ut dm))&&(a5 jh ac0 zz ju 2080 2145 6 [] Uu dm))&&(a5 kx 35584475208 9126808097 gn jn 0x218e38e3 8 [] Uv dy)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 jh ac0 zz ju 0 0 6 [] Uw ei)&&(a5 pk 3221226584 25769804419 gn jv 0x23861 8 [] Ux ei))&&(a5 gx vx vu ft 32 32 9 [] Uy fd))&&(a5 sh 16785472 33558656 511 0 0 3 [] Uz Z))&&((((a5 vc 9304 103043 gq jv 0x238a2 7 [] Va dp)&&(a5 gl ab9 4224 255 0 0 4 [] Vb dm))&&(a5 ii 35454451712 17993826304 ju 0 0 5 [] Vc Z))&&(a5 74880 9216 65664 15 0 0 3 [] Ge dq)))&&((((a5 gx vx vu ft ig 0x964863924921 9 [fp] Gf ei)&&(a5 gx vx vu ft gi 0x218e4924921 9 [4032,fp] Gg ey))&&(a5 lh 206569496 270532612 rg 0 0 5 [] Gh Z))&&(a5 xj 138412056 304611330 ju 0 0 4 [] Gi Z)))&&((((a5 kp vy ad3 gn il 0x861860 6 [] Gj Z)&&(a5 aa8 ab8 8623489664 ju 32 32 5 [] Gl du))&&(a5 af8 150995008 2359808 511 0 0 3 [] Gm eb))&&(a5 aa6 ab8 8626373248 gq 2080 2273 7 [] Gn eb)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 ae4 134218776 268534272 65535 32 32 5 [] Go dq)&&(a5 th 3372228608 8626409472 gq 32 32 7 [] Gq dn))&&(a5 yr 34363932672 17993760768 4095 32 32 5 [] Gr dl))&&(a5 gc ly ld fw 32 32 11 [fj] Gt fb))&&((((a5 jf 89128976 af1 ju 2080 2210 7 [] Gu ek)&&(a5 od 38659948568 25780289572 gn il 0x8a18e3 8 [] Gv dz))&&(a5 zo 3376414744 26074677251 ft jv 0x218a2 10 [] Gw ek))&&(a5 gc ly ld fw 32 32 11 [fm,fj] Gx et)))&&((((a5 aa7 3372228672 8623526528 gn il 0x8e38e1 8 [] Gy ea)&&(a5 aa2 2151686144 17482448896 32767 32 32 5 [] Gz dl))&&(a5 po 3242206272 17482715264 jg gy 0x921862965 10 [] Ha ea))&&(a5 gc ly ld fw 32 32 11 [] Hb ea)))&&((((a5 jp vy 268435969 rg jv 0x228a2 7 [] Hc eb)&&(a5 ae3 138412032 270532608 15 0 0 3 [] Hd eb))&&(a5 ad8 tv 304873479 jg 32 32 10 [] Hf eb))&&(a5 gc ly ld fw 32 32 11 [fp] Hg ev)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 je tv xr gq 32 32 8 [] Hh eb)&&(a5 gl ab9 4224 255 0 0 3 [] Hi Z))&&(a5 ut 37580972096 137344 ju 32 33 5 [] Hj ds))&&(a5 je tv xr gq ia 0x218a18e38e38e3 8 [fm] Hk du))&&((((a5 gc ly ld fw il 0x8a28a3 11 [fp,fk] Hl el)&&(a5 gc ly ld fw 32 33 11 [63,fp,fk] Hm ef))&&(a5 pl 6442460416 17179951232 ju 32 33 6 [] Hn ep))&&(a5 ir 6442460432 17179951238 gn jv 0x23861 8 [] Ho ep)))&&((((a5 lu 6649020416 26074415104 gn 2080 2275 8 [] Hp ew)&&(a5 gb ky lc ft 32 32 9 [] Hq ev))&&(a5 gb ky lc ft 32 32 9 [fk] Hr ef))&&(a5 gz uc s8 ft 32 32 9 [] Hs ee)))&&((((a5 gz uc s8 ft 32 32 9 [fj] Ht en)&&(a5 gz uc s8 ft 32 33 9 [fl,fj] Hu eo))&&(a5 gz uc s8 ft 32 33 9 [fs,fl,fj] Hv er))&&(a5 gb ky lc ft 32 32 9 [] Hx dl)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 lm sw 26575112704 gn jv 0x21861 7 [] Hy dm)&&(a5 gc ly ld fw jn 0x248628a2 11 [63,4032,fp,fk] Ia eh))&&(a5 gv ud s9 ft 32 32 9 [] Ib eh))&&(a5 gv ud s9 ft 32 32 9 [fh] Ic ef))&&((((a5 gv ud s9 ft 32 33 9 [4032,fh] Id ea)&&(a5 gv ud s9 ft 32 32 9 [4032,fp,fh] Ie el))&&(a5 jj 35584475144 9126805537 ju 0 0 5 [] If Z))&&(a5 jq 35433481304 25769806369 gn il 0x861861 7 [] Ig Z)))&&((((a5 gv ud s9 ft fo 0x8e38e4924921861 9 [63,4032,fp,fh] Ih dm)&&(a5 iz wf va jg 32 32 9 [] Ij ee))&&(a5 iz wf va jg 32 33 9 [fj] Ik eo))&&(a5 iz wf va jg 32 32 9 [fs,fj] Il en)))&&((((a5 fx jz kd ga 32 33 9 [] In eb)&&(a5 fx jz kd ga 32 32 9 [fk] Io fc))&&(a5 fx jz kd ga 32 33 9 [fk,fh] Ip ej))&&(a5 fx jz kd ga 32 32 9 [] Ir dr)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 fx jz kd ga 32 32 9 [] Is dm)&&(a5 aa5 6644826120 8626110470 gn jv 0x218e3 8 [] It eb))&&(a5 gw ur uv ga 32 32 9 [] Iu ee))&&(a5 gw ur uv ga 32 33 9 [fj] Iv er))&&((((a5 gw ur uv ga 32 32 9 [] Iw dr)&&(a5 je tv xr gq ig 0x8618e38e38e3 8 [] Iy dp))&&(a5 fx jz kd ga jn 0x228628a0 9 [] Iz dw))&&(a5 fx jz kd ga gi 0x249249228a0 9 [] Ja ds)))&&((((a5 2662410 8200 2654210 255 0 0 4 [] Je dt)&&(a5 sj 35437675608 25780554273 ft gi 0x249218628a2 9 [] Jf ds))&&(a5 ix sv zv fw ia 0x228629a1864966 11 [] Jg dy))&&(a5 yd 35588669464 26585858081 ft ig 0x9228a08e38e4 9 [] Jh ds)))&&((((a5 ix sv zv fw fo 0x8a18668649259a6 11 [fz] Ji eh)&&(a5 fu iw ip fy 32 33 10 [] Jk fa))&&(a5 fu iw ip fy 32 33 10 [fp] Jl ez))&&(a5 fu iw ip fy 32 33 10 [63,fp] Jm ep)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((((((a5 fu iw ip fy 32 33 10 [63,fp,fh] Jn en)&&(a5 fu iw ip fy 32 33 10 [63,fp,fq,fh] Jo ex))&&(a5 L9 6447695120 17180393606 gq 2080 2145 6 [] Jp dx))&&(a5 tb 7521436992 17180655744 ue 32 32 6 [] Jq Z))&&((((a5 jd ab5 aa4 ft il 0x8618e3 8 [] Jr dx)&&(a5 pn af4 2359813 gq 32 32 6 [] Js Z))&&(a5 L0 7521445184 17180741760 ft gi 0x228a0861922 8 [] Jt Z))&&(a5 wp 5251088 872455 ue 32 32 6 [] Ju dl)))&&((((a5 fu iw ip fy 32 33 10 [fl] Jw el)&&(a5 fu iw ip fy 32 33 10 [63,fl] Jx eh))&&(a5 fu iw ip fy 32 33 10 [63,fh,fl] Jy ea))&&(a5 fu iw ip fy 32 33 10 [63,fp,fh,fl] Jz em)))&&((((a5 fu iw ip fy 32 33 10 [63,fp,fq,fh,fl] Ka ef)&&(a5 wq 1048896 786567 rg 0 0 3 [] Kb Z))&&(a5 vr 155189272 304873475 gq jv 0x22860 6 [] Kc Z))&&(a5 ta 7521443856 17180741639 ft gy 0x9218a28a0 8 [] Kd Z)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((((((a5 xo 89130304 268697600 16383 32 32 5 [] Ke dp)&&(a5 pg 89130320 af1 ue il 0x8628a0 7 [] Kg dp))&&(a5 jd ab5 aa4 ft gy 0x9218a28a2 9 [] Kh dp))&&(a5 St 5373953360 17180217349 jg 2080 2080 8 [] Ki dp))&&((((a5 fu iw ip fy gi 0x249618a28a0 10 [fr,fl] Kj dp)&&(a5 ob 7517249856 807040 gq jv 0x228a0 7 [] Kk dn))&&(a5 fu iw ip fy gy 0x9658a28e0 10 [fr,fl,fj] Kl dn))&&(a5 fu iw ip fy 32 32 10 [fr,fs,fl,fj] Km ds)))&&((((a5 fu iw ip fy 32 32 10 [fh,fr,fs,fl,fj] Kn dt)&&(a5 fu iw ip fy ia 0x268659a49228a2 10 [fp,fq,fh,fr,fs,fl,fj] Kp dq))&&(a5 ij su s6 jl 32 33 9 [] Ks dz))&&(a5 ij su s6 jl 32 33 9 [fz] Kt ee)))&&((((a5 ij su s6 jl 32 33 9 [fj,fz] Ku eo)&&(a5 ij su s6 jl 32 33 9 [fs,fj,fz] Kv er))&&(a5 s3 8264 2921091 ag3 2080 2145 6 [] Kw dm))&&(a5 lx 5252440 3003015 gr 32 32 10 [] Ky dv)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((((((a5 im wo vt gj il 0x8e18a2 8 [] Kz dp)&&(a5 im wo vt gj 32 31 8 [fj] La dn))&&(a5 im wo vt gj jn 0x23860862 8 [fs,fj] Lb dl))&&(a5 im wo vt gj 32 33 8 [fq,fs,fj] Lc du))&&((((a5 gk nl ni fv gi 0x249a68a38e0 11 [] Le dw)&&(a5 gk nl ni fv 32 31 11 [63] Lf dt))&&(a5 kk vw af0 gj 32 32 8 [] Lg dw))&&(a5 kk vw af0 gj fo 0x8618618a28a28a2 8 [63] Lh Z)))&&((((a5 lx 5252440 3003015 gr 32 33 9 [] Li ea)&&(a5 uq 35433480256 8600685056 rg 0 0 3 [] Lj Z))&&(a5 wz af4 547621413 ft gy 0x8e38a2821 7 [] Lk Z))&&(a5 lx 5252440 3003015 gr gy 0x8638e38e4 9 [fp] Ll dm)))&&((((a5 ot 219160904 36491911 gr gi 0x228a38e38e4 9 [] Lm dm)&&(a5 wx 89130320 813959205 ga il 0x8a2820 7 [] Ln Z))&&(a5 ab6 7516201280 20608 rg 32 32 4 [] Lo Z))&&(a5 li 89138512 302862471 fw ig 0x9258628e38e0 9 [] Lp Z)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:(((((((a5 gk nl ni fv fo 0x9669a18618a28a1 11 [63,fp] Lq dl)&&(a5 gk nl ni fv 2080 2145 11 [63,fp,fq] Lr dq))&&(a5 gk nl ni fv 32 33 11 [63,4032,fp,fq] Ls dv))&&(a5 gk nl ni fv 32 33 11 [63,4032,fp,fq,fm] Lt dx))&&((((a5 gk nl ni fv 32 33 11 [63,4032,fp,fq,fl,fm] Lu dm)&&(a5 gk nl ni fv 32 33 11 [63,4032,fp,fq,fr,fl,fm] Lv dp))&&(a5 gk nl ni fv 32 31 11 [63,4032,fp,fq,fr,fl,fm,fj] Lw dn))&&(a5 gx vx vu ft ig 0x8618a28a28a2 8 [] Lx Z)))&&((((a5 gk nl ni fv gi 0x239259628a2 11 [63,4032,fp,fq,fr,fs,fl,fm,fj] Ly du)&&(a5 xf vw 304874119 fy fo 0x8648628a28a28e0 9 [] Lz Z))&&(a5 uw 7605321728 17482645504 gq 32 32 8 [] Md ee))&&(a5 kk vw af0 gj il 0x8618a2 10 [] Me ej)))&&((((a5 gg lf km gf 2080 2210 11 [] Mf dt)&&(a5 kc ab4 zy fw 32 33 10 [] Mg ew))&&(a5 kc ab4 zy fw 32 32 10 [fl] Mh du))&&(a5 gg lf km gf 32 32 11 [fp] Mi du)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 gg lf km gf 2080 2145 11 [fp,fk] Mj dq)&&(a5 gg lf km gf 32 32 11 [4032,fp,fk] Mk ds))&&(a5 gg lf km gf 2080 2146 11 [4032,fp,fk,fh] Ml dl))&&(a5 rk 35584475200 9137555968 gq jv 0x218a2 6 [] Mm dl))&&((((a5 um 39947599880 9137553445 ga gi 0x248e18628a3 8 [] Mn dr)&&(a5 gb ky lc ft gy 0x8e38e1863 8 [] Mo dq))&&(a5 gb ky lc ft 32 32 8 [4032] Mp du))&&(a5 gb ky lc ft 32 32 8 [4032,fk] Mq ds)))&&((((a5 gb ky lc ft 32 31 8 [4032,fk,fh] Mr dl)&&(a5 gb ky lc ft jn 0x228a3861 8 [4032,fq,fk,fh] Ms Z))&&(a5 af2 af5 2413056 gn 32 32 4 [] Mt Z))&&(a5 gg lf km gf 32 33 11 [4032,fp,fq,fk,fh,fm] Mv dx)))&&((((a5 gg lf km gf 32 34 11 [4032,fp,fq,fk,fh,fl,fm] Mw dp)&&(a5 gg lf km gf 32 33 11 [4032,fp,fq,fk,fh,fl,fm,fj] Mx dm))&&(a5 gg lf km gf 32 34 11 [4032,fp,fq,fk,fh,fr,fl,fm,fj] My dn))&&(a5 tk 72351760 813695012 ju 32 33 5 [] Nb dz)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 fx jz kd ga fo 0x9259a49658e3861 10 [] Nd es)&&(a5 pd zh aa3 fw il 0x8a18a2 11 [] Nf dy))&&(a5 ze 37731967040 9160530560 ft jv 0x21862 8 [] Nh dt))&&(a5 rh 34498150400 26585825280 ag3 32 32 8 [] Nj dz))&&((((a5 ib rl ro fv 32 34 11 [] Nk ec)&&(a5 yi zi 17993828352 gj 32 32 9 [] Nl dy))&&(a5 ib rl ro fv 32 33 11 [fk] Nm dy))&&(a5 ib rl ro fv 32 35 11 [fk,fh] Nn ed)))&&((((a5 ll sw zw gj gy 0x8618e38e3 8 [] No eg)&&(a5 ll sw zw gj il 0x8e38e3 8 [fp] Np dr))&&(a5 wy af5 547805696 gj 2080 2210 6 [] Nq dr))&&(a5 yo 35454452800 17994029056 0x3fffffffffffff 2080 2081 7 [] Ns Z)))&&((((a5 yh zi 17994045440 fy jn 0x25861862 9 [] Nt eg)&&(a5 xy 39733691712 25780804096 gr ig 0x924924924821 8 [] Nu Z))&&(a5 ib rl ro fv 32 35 11 [4032,fp,fk,fh] Nw dz))&&(a5 zj zl 8804352 gn 32 32 4 [] Nx Z)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 aa1 3242198080 17482645632 gn 2080 2080 6 [] Oa Z)&&(a5 7190235 4203608 2986627 gj gy 0x8a49228a0 9 [] Oc dn))&&(a5 lq 37601944640 18028107904 gr 32 32 10 [] Od dl))&&(a5 gu pf pv gh 32 33 12 [] Oe es))&&((((a5 gu pf pv gh 32 33 12 [63] Of eg)&&(a5 pd zh aa3 fw 32 32 10 [] Oh ec))&&(a5 gu pf pv gh 32 33 12 [63,fp] Oi ec))&&(a5 gu pf pv gh 32 35 12 [63,fp,fk] Oj dy)))&&((((a5 wv 72359952 847986726 jl il 0x8e1860 8 [] Ok dl)&&(a5 zg 41876988224 9328768 ga 32 32 7 [] Ol dq))&&(a5 gu pf pv gh 32 34 12 [63,4032,fp,fk,fh] On dz))&&(a5 ic rm rr ga 32 32 8 [] Oo du)))&&((((a5 ic rm rr ga gy 0x8e38628a2 8 [fk] Op dl)&&(a5 lp 38727057424 17993564196 gn 32 32 7 [] Oq dw))&&(a5 ic rm rr ga 2080 2081 8 [fq,fk] Os dw))&&(a5 ic rm rr ga il 0x8a2862 8 [63,fq,fk] Ot ds)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J6:((((a5 ic rm rr ga fo 0x9249218628a28a2 8 [63,fq,fk,fh] Ou Z)&&(a5 zk zl 8652837 gn 32 32 4 [] Ov Z))&&(a5 ad7 84943168 579754112 gj 32 32 6 [] Ow Z))&&((a5 ad4 af3 581884544 ac6 fo 0x8649228a29248a2 8 [] Ox Z)&&(a5 yc sv 26586094113 wc 32 32 12 [] Pb ds)))=AB:=by decide +kernel
lemma s0:Y vb dm 4:=d9 (N (F (F j3))) a4 (F (F q0))
lemma s1:Y jx dl 4:=X (N (F (F (F b4)))) s0
lemma g3:Y ko dl 4:=X (O (F (F (F b4)))) s1
lemma Vu:Y pe dw 4:=X (N (I (F (F b4)))) g3
lemma M4:Y rq dq 4:=X (O (I (F (F b4)))) g3
lemma q1R:Y 26850099200 dm 4:=X (N (G (F (F b4)))) M4
lemma V3:Y la dm 6:=d9 (O (F (F j3))) (H q1R a4) (I (F q0))
lemma Vv:Y ye dr 6:=X (O (G (F (F b4)))) V3
lemma V4:Y it dr 6:=X (N (E (F (F b4)))) V3
lemma q1S:a3 gm es 8 []:=d0 (c7 (F (F c6)) (F (F (F f1)))) (H (b8 (O (E (F (F b4)))) Vu) (H (b8 (N (F (I (F b4)))) Vv) (H (b8 (N (F (I (F b4)))) V4) a4))) (G (F q0))
lemma q1m:Y s4 dn 4:=X (O (F (I (F b4)))) g3
lemma q1n:Y zp et 7:=d9 (N (I (F j3))) (H (b8 (N (I (I (F b4)))) M4) (H (b8 (O (I (I (F b4)))) q1m) a4)) (E (F q0))
lemma v6:Y jb dz 7:=X (N (G (I (F b4)))) q1n
lemma U5:Y jb ec 7:=X (O (G (I (F b4)))) v6
lemma q1o:a3 gm ec 8 [63]:=d0 (c7 (F (F c6)) (I (F (F f1)))) (H U5 a4) (F (I q0))
lemma q1p:a3 gm dz 8 [63,fk]:=d0 (c7 (F (F c6)) (G (F (F f1)))) (H v6 a4) (I (I q0))
lemma Di:Y ui dr 4:=X (N (E (I (F b4)))) s1
lemma q1q:Y 42960158760 ds 4:=X (O (E (I (F b4)))) s1
lemma Dj:Y it dy 7:=d9 (O (I (F j3))) (H (b8 (N (F (G (F b4)))) Di) (H (b8 (O (F (G (F b4)))) q1q) a4)) (G (I q0))
lemma q1r:a3 gm dy 8 [63,fq,fk]:=d0 (c7 (F (F c6)) (E (F (F f1)))) (H Dj a4) (E (I q0))
lemma Dk:Y uh dr 4:=X (N (I (G (F b4)))) s0
lemma q1s:a3 gm dr 8 [63,fq,fk,fh]:=d0 (c7 (F (F c6)) (F (I (F f1)))) (H V4 (H Vv (H Di (H Dk a4)))) (F (G q0))
lemma q1t:a3 gm dr 8 [63,fq,fk]:=d5 fh (O (I (G (F b4)))) q1r (d4 (N (G (G (F b4)))) q1s)
lemma q1u:a3 gm dr 8 [63,fk]:=d5 fq (O (G (G (F b4)))) q1p (d4 (N (E (G (F b4)))) q1t)
lemma q1v:a3 gm dr 8 [63]:=d5 fk (O (E (G (F b4)))) q1o (d4 (N (F (E (F b4)))) q1u)
lemma q1w:a3 gm dr 8 []:=d5 63 (O (F (E (F b4)))) q1S (d4 (N (I (E (F b4)))) q1v)
lemma G5:Y gm dr 8:=l9 q1w
lemma Vd:Y ae6 dn 8:=X (O (I (E (F b4)))) G5
lemma G6:Y iv dl 6:=X (N (G (E (F b4)))) V3
lemma G7:Y ii dl 6:=X (O (G (E (F b4)))) G6
lemma M0:Y kq dt 6:=X (N (E (E (F b4)))) G7
lemma Ve:Y kq dn 6:=X (O (E (E (F b4)))) M0
lemma D1:Y kh dn 6:=X (N (F (F (I b4)))) V3
lemma q1x:Y vm dn 6:=X (O (F (F (I b4)))) D1
lemma q1y:Y 90134 dn 4:=X (N (I (F (I b4)))) s0
lemma z6:Y rz dn 4:=X (O (I (F (I b4)))) s0
lemma Dl:Y ag8 dn 4:=X (N (G (F (I b4)))) z6
lemma q1z:Y 57358 dn 4:=X (O (G (F (I b4)))) z6
lemma q1A:Y 3727360 dn 4:=X (N (E (F (I b4)))) z6
lemma G8:Y ua dn 8:=d9 (N (G (F j3))) (H Ve (H q1x (H q1y (H Dl (H q1z (H q1A a4)))))) (I (G q0))
lemma Dm:Y xm dn 8:=X (O (E (F (I b4)))) G8
lemma q1B:Y vo dn 8:=X (N (F (I (I b4)))) Dm
lemma q1C:Y 511303680 dn 8:=X (O (F (I (I b4)))) G8
lemma Dn:Y pt dt 6:=X (N (I (I (I b4)))) G6
lemma Vf:Y jm dt 6:=X (O (I (I (I b4)))) D1
lemma q1D:Y sf dt 6:=X (N (G (I (I b4)))) M0
lemma q1E:Y ou dt 6:=X (O (G (I (I b4)))) G6
lemma q1F:Y vv dt 6:=X (N (E (I (I b4)))) G6
lemma Vg:Y xt dt 4:=d9 (O (G (F j3))) a4 (G (G q0))
lemma Vh:Y sh dt 4:=X (O (E (I (I b4)))) Vg
lemma q1G:Y se dt 9:=d9 (N (E (F j3))) (H Dn (H Vf (H q1D (H q1E (H q1F (H Vh a4)))))) (E (G q0))
lemma Do:Y vl dn 9:=X (N (F (G (I b4)))) q1G
lemma Vi:Y se dn 9:=X (O (F (G (I b4)))) Do
lemma q1H:Y tr dn 6:=X (N (I (G (I b4)))) D1
lemma Vj:Y jm dn 6:=X (O (I (G (I b4)))) D1
lemma U6:Y 79040 dn 4:=d9 (O (E (F j3))) a4 (F (E q0))
lemma q1I:Y vz dn 4:=X (N (G (G (I b4)))) U6
lemma q1J:Y 29120 dn 4:=X (O (G (G (I b4)))) U6
set_option maxHeartbeats 0 in
lemma q1l:a5 nf 223356224 304992896 fw fo 0x9a69a49218a28a2 11 [] Us dn=AB:=by decide +kernel
lemma G9:Y nf dn 11:=d9 (N (F (I j3))) (H Vd (H q1B (H q1C (H Dm (H Vi (H q1H (H Vj (H Dl (H q1I (H q1J a4)))))))))) q1l
lemma H0:Y li dt 11:=X (N (E (G (I b4)))) G9
lemma q1K:a3 b6 fd 14 fd:=g9 g7 h7 (O (E (G (I b4)))) (b8 (N (F (E (I b4)))) H0)
lemma u0:Y gp dm 4:=d9 (O (F (I j3))) a4 (I (E q0))
lemma U7:Y jy dr 4:=X (O (F (E (I b4)))) u0
lemma D2:Y rb dl 4:=X (N (I (E (I b4)))) g3
lemma U8:Y og ds 4:=X (O (I (E (I b4)))) D2
lemma q1L:Y 43620764160 ds 4:=X (N (G (E (I b4)))) s1
lemma q1M:Y 43620761640 ds 4:=X (O (G (E (I b4)))) Vg
lemma Vk:Y zu dm 4:=X (N (E (E (I b4)))) U6
lemma Dp:Y 1625 dm 4:=X (O (E (E (I b4)))) u0
lemma U9:Y jh dm 6:=d9 (N (I (I j3))) (H Vk (H Dp a4)) (G (E q0))
lemma V0:Y jj ds 6:=X (N (F (F (G b4)))) U9
lemma M1:Y kx dy 8:=d9 (O (I (I j3))) (H (b8 (N (F (G (F b4)))) U7) (H (b8 (O (F (G (F b4)))) U8) (H (b8 (O (F (G (F b4)))) q1L) (H (b8 (O (F (G (F b4)))) q1M) (H (b8 (O (F (G (F b4)))) V0) a4))))) (E (E q0))
lemma q1N:Y td ei 8:=X (O (F (F (G b4)))) M1
lemma Vl:Y jh ei 6:=d9 (N (G (I j3))) a4 (F (F q1))
lemma x6:Y iu dl 6:=X (N (I (F (G b4)))) U9
lemma D3:Y oj dn 6:=X (O (I (F (G b4)))) x6
lemma Dq:Y kg dp 6:=X (N (G (F (G b4)))) D3
lemma q1O:Y s4 dp 4:=X (O (G (F (G b4)))) s1
lemma Vm:Y pk ei 8:=d9 (O (G (I j3))) (H Vl (H (b8 (N (E (F (G b4)))) Dq) (H (b8 (N (E (F (G b4)))) q1O) a4))) (I (F q1))
lemma Vn:Y tp dt 8:=X (O (E (F (G b4)))) G5
lemma q1P:a3 gx fd 9 []:=d0 (c7 (I (F c6)) (I (I (F f1)))) (H (b8 (N (F (E (I b4)))) Vn) a4) (G (F q1))
lemma Vo:Y 108160 dp 4:=X (N (F (I (G b4)))) z6
lemma Dr:Y 77843 dp 4:=X (O (F (I (G b4)))) z6
lemma Vp:a9 sh 3:=k4 (N (E (I j3))) a4 (E (F q1))
lemma Ds:a9 ul 3:=b9 (X (N (I (I (G b4)))) (a6 Vp))
lemma Dt:a9 xq 3:=b9 (X (O (I (I (G b4)))) (a6 Ds))
lemma H1:a9 vp 3:=b9 (X (N (G (I (G b4)))) (a6 Dt))
lemma q1Q:a9 74898 3:=b9 (X (O (G (I (G b4)))) (a6 H1))
lemma V1:Y vc dp 7:=d9 (O (E (I j3))) (H Vo (H Dr (H (a8 3071 q1Q) a4))) (F (I q1))
lemma v7:Y gl dm 4:=d9 (N (F (G j3))) a4 (I (I q1))
lemma D4:Y ub dl 4:=X (N (E (I (G b4)))) v7
lemma u4:Y gp dl 4:=X (O (E (I (G b4)))) D4
lemma M2:Y kl dq 4:=X (N (F (G (G b4)))) u4
lemma Du:Y nh dp 4:=X (O (F (G (G b4)))) M2
lemma z7:Y jt dl 4:=X (N (I (G (G b4)))) u0
lemma Vq:Y kl dp 4:=X (O (I (G (G b4)))) z7
lemma y4:Y gl dn 4:=X (N (G (G (G b4)))) v7
lemma V2:Y nj dp 4:=X (O (G (G (G b4)))) y4
lemma v8:a9 ii 5:=k4 (O (F (G j3))) a4 (G (I q1))
lemma r0:a9 jm 5:=b9 (X (N (E (G (G b4)))) (a6 v8))
lemma x4:a9 kh 5:=b9 (X (O (E (G (G b4)))) (a6 r0))
lemma J9:a9 tu 5:=b9 (X (N (F (E (G b4)))) (a6 x4))
lemma Ap:Y lk dm 7:=X (O (F (E (G b4)))) V1
lemma K0:Y tq dl 7:=X (N (I (E (G b4)))) Ap
lemma Aq:Y xp dq 7:=X (O (I (E (G b4)))) K0
lemma Pd:Y 1625 dq 4:=X (N (G (E (G b4)))) u4
lemma Pe:Y 74880 dq 3:=d9 (N (I (G j3))) a4 (E (I q1))
lemma fI:a3 gx ei 9 [fp]:=d0 (c7 (I (F c6)) (G (I (F f1)))) (H (b8 (N (E (F (G b4)))) V1) (H (b8 (N (E (F (G b4)))) Du) (H (b8 (N (E (F (G b4)))) Vq) (H (b8 (N (E (F (G b4)))) V2) (H (a8 3069 J9) (H (b8 (O (G (E (G b4)))) Aq) (H (b8 (O (G (E (G b4)))) Pd) (H (b8 (O (G (E (G b4)))) Pe) a4)))))))) (F (G q1))
lemma Ar:Y py dp 4:=X (N (E (E (G b4)))) u0
lemma C6:a9 kq 5:=b9 (X (O (E (E (G b4)))) (a6 r0))
lemma Pf:a9 ae2 5:=b9 (X (N (F (F (E b4)))) (a6 C6))
lemma Pg:Y ae1 dw 7:=X (O (F (F (E b4)))) Ap
lemma fJ:a3 gx ey 9 [4032,fp]:=d0 (c7 (I (F c6)) (E (I (F f1)))) (H (b8 (N (I (F (E b4)))) V1) (H (b8 (N (I (F (E b4)))) Du) (H (b8 (N (I (F (E b4)))) Ar) (H (b8 (N (I (F (E b4)))) V2) (H (b8 (N (I (F (E b4)))) Dr) (H (a8 3070 Pf) (H (b8 (O (I (F (E b4)))) Pg) a4))))))) (I (G q1))
lemma fK:Y 436209280 dp 4:=X (N (G (F (E b4)))) z6
lemma fL:Y 318767123 dp 4:=X (O (G (F (E b4)))) D2
lemma As:a9 lh 5:=k4 (O (I (G j3))) a4 (G (G q1))
lemma K1:a9 jp 5:=b9 (X (N (E (F (E b4)))) (a6 As))
lemma Ph:a9 xj 4:=k4 (N (G (G j3))) a4 (E (G q1))
lemma Pi:a9 ae7 4:=b9 (X (O (E (F (E b4)))) (a6 Ph))
lemma Q8:a9 s5 4:=b9 (X (N (F (I (E b4)))) (a6 Pi))
lemma Pj:a9 ad2 4:=b9 (X (O (F (I (E b4)))) (a6 Q8))
lemma Q9:a9 vi 4:=b9 (X (N (I (I (E b4)))) (a6 Q8))
lemma At:a9 xd 4:=b9 (X (O (I (I (E b4)))) (a6 Q9))
lemma Pk:a9 sd 4:=b9 (X (N (G (I (E b4)))) (a6 Q9))
lemma R0:a9 kp 6:=k4 (O (G (G j3))) (H K1 (H Pj (H At (H Pk a4)))) (F (E q1))
lemma Au:a9 xi 6:=b9 (X (O (G (I (E b4)))) (a6 R0))
lemma Av:a9 xl 6:=b9 (X (N (E (I (E b4)))) (a6 Au))
set_option maxHeartbeats 0 in
lemma dN:a5 gx vx vu ft fo 0x8a3924924924921 9 [63,4032,fp] Gk dp=AB:=by decide +kernel
lemma fM:a3 gx dp 9 [63,4032,fp]:=d0 (c7 (I (F c6)) (F (G (F f1)))) (H V1 (H Du (H Ar (H Vq (H fK (H Vo (H V2 (H fL (H (a8 3071 J9) (H (a8 3071 Av) a4)))))))))) dN
lemma fN:a3 gx dp 9 [4032,fp]:=d5 63 (O (E (I (E b4)))) fJ (d4 (N (F (G (E b4)))) fM)
lemma fP:a3 gx dp 9 [fp]:=d5 4032 (O (F (G (E b4)))) fI (d4 (N (I (G (E b4)))) fN)
lemma fQ:a3 gx dp 9 []:=d5 fp (O (I (G (E b4)))) q1P (d4 (N (G (G (E b4)))) fP)
lemma Aw:Y gx dp 9:=l9 fQ
lemma Ax:Y lg dl 9:=X (O (G (G (E b4)))) Aw
lemma R1:Y gx dq 9:=X (N (E (G (E b4)))) Ax
lemma fR:Y 11995709440 du 4:=X (O (E (G (E b4)))) y4
lemma fS:Y aa8 du 5:=d9 (N (E (G j3))) (H fR a4) (I (E q1))
lemma fT:Y af8 eb 3:=d9 (O (E (G j3))) a4 (G (E q1))
lemma fU:Y aa6 eb 7:=d9 (N (F (E j3))) (H (b8 (N (F (E (E b4)))) fS) (H fT a4)) (E (E q1))
lemma fV:Y rk dy 7:=X (O (F (E (E b4)))) fU
lemma fW:Y 27263080000 ei 7:=X (N (I (E (E b4)))) fV
lemma Pl:Y ae8 dq 4:=X (O (I (E (E b4)))) M4
lemma Pm:Y ae5 dq 4:=X (N (G (E (E b4)))) s1
lemma fX:Y ae4 dq 5:=d9 (O (F (E j3))) (H Pm a4) (F (F q2))
set_option maxHeartbeats 0 in
lemma dP:a5 gc ly ld fw fo 0x9669a38e49218a2 11 [] Gp ei=AB:=by decide +kernel
lemma fY:a3 gc ei 11 []:=d0 (c7 (G (F c6)) (I (G (F f1)))) (H q1N (H Vm (H (b8 (O (G (E (G b4)))) R1) (H Vl (H (b8 (N (E (F (G b4)))) Dq) (H fW (H (b8 (O (G (E (G b4)))) Aq) (H (b8 (O (G (E (G b4)))) Pl) (H (b8 (O (G (E (G b4)))) M4) (H (b8 (O (G (E (G b4)))) fX) a4)))))))))) dP
lemma fZ:Y 11995754496 dn 6:=X (O (G (E (E b4)))) D3
lemma Ay:Y th dn 7:=d9 (N (I (E j3))) (H fZ a4) (I (F q2))
lemma Pn:Y px du 7:=X (N (E (E (E b4)))) Ay
lemma gA:Y ln ec 7:=X (O (E (E (E b4)))) U5
lemma Po:Y yv dl 4:=X (N (F (F (F b3)))) s1
lemma gB:Y yr dl 5:=d9 (O (I (E j3))) (H Po a4) (G (F q2))
lemma gC:Y 43631249920 du 5:=X (O (F (F (F b3)))) gB
set_option maxHeartbeats 0 in
lemma dQ:a5 gb ky lc ft gy 0x922962922 10 [] Gs ec=AB:=by decide +kernel
lemma Pp:Y gb ec 10:=d9 (c7 (N (E (F c6))) (G (G (F f1)))) (H U5 (H (a8 2031 v8) (H (b8 (N (I (F (F b3)))) Pn) (H (b8 (O (I (F (F b3)))) U7) (H gA (H (b8 (N (I (F (F b3)))) gC) a4)))))) dQ
lemma gD:Y iy fb 10:=X (N (G (F (F b3)))) Pp
lemma gE:a3 gc fb 11 [fj]:=d0 (c7 (G (F c6)) (E (G (F f1)))) (H gD a4) (E (F q2))
lemma gF:Y rn ek 7:=X (O (G (F (F b3)))) U5
lemma Pq:Y lj dp 4:=X (N (E (F (F b3)))) y4
lemma Pr:Y ts dp 4:=X (O (E (F (F b3)))) u0
lemma Ps:Y jf ek 7:=d9 (N (G (E j3))) (H (b8 (N (F (I (F b3)))) Pq) (H (b8 (N (F (I (F b3)))) Pr) a4)) (F (I q2))
lemma gG:Y jo ek 7:=X (O (F (I (F b3)))) Ps
lemma gH:Y ri dr 4:=X (N (I (I (F b3)))) u0
lemma B5:a9 jc 5:=b9 (X (O (I (I (F b3)))) (a6 C6))
lemma Pt:a9 yz 5:=b9 (X (N (G (I (F b3)))) (a6 B5))
lemma Az:Y od dz 8:=d9 (O (G (E j3))) (H (b8 (O (G (I (F b3)))) Di) (H (b8 (O (G (I (F b3)))) gH) (H (b8 (O (G (I (F b3)))) V4) (H (a8 2039 Pt) a4)))) (I (I q2))
lemma gI:Y 29444014107 ek 8:=X (N (E (I (F b3)))) Az
lemma gJ:Y zo ek 10:=d9 (N (E (E j3))) (H gF (H gG (H gI a4))) (G (I q2))
lemma gK:Y gv et 10:=X (O (E (I (F b3)))) gJ
lemma gL:a3 gc et 11 [fm,fj]:=d0 (c7 (G (F c6)) (F (E (F f1)))) (H gK a4) (E (I q2))
lemma Ba:Y wg dm 4:=X (N (F (G (F b3)))) v7
lemma gM:Y 323825664 ea 7:=X (O (F (G (F b3)))) v6
lemma gN:Y aa7 ea 8:=d9 (O (E (E j3))) (H (b8 (N (I (G (F b3)))) Dn) (H (b8 (N (I (G (F b3)))) Vh) (H (b8 (O (I (G (F b3)))) Ba) (H (b8 (O (I (G (F b3)))) v7) a4)))) (F (G q2))
lemma gO:Y td ea 8:=X (N (G (G (F b3)))) gN
lemma K2:Y io em 8:=X (O (G (G (F b3)))) Az
lemma gP:Y io ea 8:=X (N (E (G (F b3)))) K2
lemma gQ:Y aa2 dl 5:=d9 (N (F (F j4))) (H D2 a4) (I (G q2))
lemma gR:Y 51130560 dt 5:=X (O (E (G (F b3)))) gQ
lemma Pu:Y po ea 10:=d9 (O (F (F j4))) (H (b8 (O (I (G (F b3)))) v7) (H (b8 (O (I (G (F b3)))) Ba) (H gM (H gO (H gP (H (b8 (N (I (G (F b3)))) gR) a4)))))) (G (G q2))
lemma gS:Y 11995755211 ea 10:=X (N (F (E (F b3)))) Pu
lemma gT:a3 gc ea 11 []:=d0 (c7 (G (F c6)) (I (E (F f1)))) (H gS a4) (E (G q2))
lemma Bb:Y ng dl 4:=X (O (F (E (F b3)))) z7
lemma Bc:Y kl dv 4:=X (N (I (E (F b3)))) Bb
lemma K3:Y lv dl 4:=X (O (I (E (F b3)))) u4
lemma Pv:Y nh dv 4:=X (N (G (E (F b3)))) K3
lemma Pw:Y sg dv 4:=X (O (G (E (F b3)))) M2
lemma Px:Y jp eb 7:=d9 (N (I (F j4))) (H (b8 (N (E (E (F b3)))) Bc) (H (b8 (N (E (E (F b3)))) Pv) (H (b8 (N (E (E (F b3)))) Pw) a4))) (F (E q2))
lemma R2:Y jp ej 7:=X (O (E (E (F b3)))) Px
lemma Py:Y lh eb 7:=X (N (F (F (I b3)))) R2
lemma Bd:Y jo du 6:=X (O (F (F (I b3)))) x6
lemma Pz:Y ng du 4:=X (N (I (F (I b3)))) Bb
lemma Qa:Y py du 4:=X (O (I (F (I b3)))) D4
lemma gU:Y kr dv 4:=X (N (G (F (I b3)))) u0
lemma Qb:Y tw dv 4:=X (O (G (F (I b3)))) D4
lemma Qc:Y tn du 4:=X (N (E (F (I b3)))) D4
lemma gV:Y ae3 eb 3:=d9 (O (I (F j4))) a4 (I (E q2))
set_option maxHeartbeats 0 in
lemma dR:a5 je tv xr gq ig 0x9649249248a1 9 [] He eb=AB:=by decide +kernel
lemma R3:Y je eb 9:=d9 (c7 (O (E (F c6))) (G (E (F f1)))) (H Py (H (b8 (N (F (E (E b4)))) Bd) (H (b8 (N (F (E (E b4)))) Pz) (H (b8 (N (F (E (E b4)))) Qa) (H (b8 (N (E (E (F b3)))) gU) (H (b8 (N (E (E (F b3)))) Qb) (H (b8 (N (F (E (E b4)))) Qc) (H gV a4)))))))) dR
lemma gW:Y ad8 eb 10:=d9 (N (G (F j4))) (H R3 a4) (G (E q2))
lemma Qd:Y zr ev 10:=X (O (E (F (I b3)))) gW
lemma gX:a3 gc ev 11 [fp]:=d0 (c7 (G (F c6)) (E (E (F f1)))) (H Qd a4) (E (E q2))
lemma gY:Y 318844947 el 7:=X (N (F (I (I b3)))) v6
lemma Qe:Y ja el 8:=X (O (F (I (I b3)))) K2
lemma F3:Y ke dl 8:=X (N (I (I (I b3)))) G8
lemma Qf:Y rt dw 8:=X (O (I (I (I b3)))) F3
lemma gZ:a3 je eb 8 []:=d0 (c7 (O (E (F c6))) (F (F (I f1)))) (H Py a4) (F (F q3))
lemma Qg:Y kr du 4:=X (N (G (I (I b3)))) D4
lemma hE:Y ts du 4:=X (O (G (I (I b3)))) u4
lemma C7:Y ol dn 4:=X (N (E (I (I b3)))) z7
lemma Be:Y gl dq 4:=X (O (E (I (I b3)))) C7
lemma hH:Y lj du 4:=X (N (F (G (I b3)))) Be
lemma Qh:Y jf du 6:=X (O (F (G (I b3)))) x6
lemma Qi:a9 gl 3:=k4 (O (G (F j4))) a4 (I (F q3))
lemma Qj:Y ut ds 5:=d9 (N (E (F j4))) (H (a8 4063 Qi) a4) (G (F q3))
lemma hJ:Y 221511693 du 5:=X (N (I (G (I b3)))) Qj
lemma hQ:a3 je du 8 [fm]:=d0 (c7 (O (E (F c6))) (I (F (I f1)))) (H Qg (H Qc (H Qa (H Pz (H hE (H hH (H Qh (H hJ (H Bd a4))))))))) (E (F q3))
lemma hU:a3 je du 8 []:=d5 fm (O (I (G (I b3)))) gZ (d4 (N (G (G (I b3)))) hQ)
lemma hV:Y je du 8:=l9 hU
lemma K4:Y js dm 8:=X (O (G (G (I b3)))) hV
lemma hW:a3 gc el 11 [fp,fk]:=d0 (c7 (G (F c6)) (G (F (I f1)))) (H gY (H Qe (H (b8 (N (E (G (I b3)))) Qf) (H (b8 (O (E (G (I b3)))) K4) a4)))) (F (I q3))
lemma Qk:Y js ef 9:=X (N (F (E (I b3)))) R3
lemma hX:a3 gc ef 11 [63,fp,fk]:=d0 (c7 (G (F c6)) (E (F (I f1)))) (H Qk a4) (I (I q3))
lemma hY:Y tc ds 6:=X (O (F (E (I b3)))) x6
lemma hZ:Y 23622321536 ds 4:=X (N (I (E (I b3)))) K3
lemma iA:Y pl ep 6:=d9 (O (E (F j4))) (H (b8 (O (I (E (I b3)))) hZ) a4) (G (I q3))
lemma iB:Y 21474918420 ds 4:=X (N (G (E (I b3)))) z6
lemma R4:Y ir ep 8:=d9 (N (F (I j4))) (H (b8 (O (I (E (I b3)))) hY) (H iA (H (b8 (O (I (E (I b3)))) iB) a4))) (E (I q3))
lemma Bf:Y ja eh 8:=X (O (G (E (I b3)))) R4
lemma iC:Y pw eh 8:=X (N (E (E (I b3)))) Vm
lemma iD:Y tf du 4:=X (O (E (E (I b3)))) u4
lemma R5:Y lu ew 8:=d9 (O (F (I j4))) (H (b8 (N (F (F (G b3)))) Qg) (H (b8 (N (F (F (G b3)))) iD) a4)) (F (G q3))
lemma iE:Y lm ev 8:=X (O (F (F (G b3)))) R5
lemma iH:a3 gb ev 9 []:=d0 (c7 (N (E (F c6))) (F (I (I f1)))) (H iE a4) (I (G q3))
lemma iI:Y lm ef 8:=X (N (I (F (G b3)))) R5
lemma iJ:a3 gb ef 9 [fk]:=d0 (c7 (N (E (F c6))) (I (I (I f1)))) (H iI a4) (G (G q3))
lemma R6:Y sn dy 8:=X (O (I (F (G b3)))) M1
lemma Ql:Y L6 ee 8:=X (N (G (F (G b3)))) R6
lemma iK:a3 gz ee 9 []:=d0 (c7 (F (I c6)) (G (I (I f1)))) (H Ql a4) (E (G q3))
lemma iM:Y lu en 8:=X (O (G (F (G b3)))) R5
lemma iN:a3 gz en 9 [fj]:=d0 (c7 (F (I c6)) (E (I (I f1)))) (H iM a4) (F (E q3))
lemma Qm:Y rn eo 7:=X (N (E (F (G b3)))) v6
lemma iO:a3 gz eo 9 [fl,fj]:=d0 (c7 (F (I c6)) (F (G (I f1)))) (H Qm a4) (I (E q3))
lemma Qn:Y rn er 7:=X (O (E (F (G b3)))) v6
lemma iP:a3 gz er 9 [fs,fl,fj]:=d0 (c7 (F (I c6)) (I (G (I f1)))) (H Qn a4) (G (E q3))
lemma Qo:Y kr dl 4:=X (N (F (I (G b3)))) D4
lemma Bg:Y uz dl 4:=X (O (F (I (G b3)))) U6
lemma R7:Y te dl 4:=X (N (I (I (G b3)))) Bg
lemma C8:a9 oo 5:=b9 (X (O (I (I (G b3)))) (a6 B5))
lemma F4:a9 iv 5:=b9 (X (N (G (I (G b3)))) (a6 C8))
lemma Bh:a9 xn 5:=b9 (X (O (G (I (G b3)))) (a6 F4))
lemma Bi:a9 sf 5:=b9 (X (N (E (I (G b3)))) (a6 r0))
set_option maxHeartbeats 0 in
lemma dS:a5 gz uc s8 ft gi 0x238e2924924 9 [fs,fl,fm,fj] Hw dl=AB:=by decide +kernel
lemma iQ:a3 gz dl 9 [fs,fl,fm,fj]:=d0 (c7 (F (I c6)) (G (G (I f1)))) (H Qo (H K3 (H D2 (H R7 (H x6 (H (a8 4087 Bh) (H (a8 4087 Bi) a4))))))) dS
lemma iR:a3 gz dl 9 [fs,fl,fj]:=d5 fm (O (E (I (G b3)))) iP (d4 (N (F (G (G b3)))) iQ)
lemma iS:a3 gz dl 9 [fl,fj]:=d5 fs (O (F (G (G b3)))) iO (d4 (N (I (G (G b3)))) iR)
lemma iT:a3 gz dl 9 [fj]:=d5 fl (O (I (G (G b3)))) iN (d4 (N (G (G (G b3)))) iS)
lemma iU:a3 gz dl 9 []:=d5 fj (O (G (G (G b3)))) iK (d4 (N (E (G (G b3)))) iT)
lemma Bj:Y gz dl 9:=l9 iU
lemma R8:Y iy dq 9:=X (O (E (G (G b3)))) Bj
lemma R9:Y gb ds 9:=X (N (F (E (G b3)))) R8
lemma iV:a3 gb eh 9 [4032,fk]:=x3 [4032,fk] (b8 (O (F (E (G b3)))) R9)
lemma Bk:Y lk dl 8:=X (N (I (E (G b3)))) G5
lemma iW:Y gb dl 9:=d9 (c7 (N (E (F c6))) (E (G (I f1)))) (H Bk a4) (E (E q3))
lemma iX:a3 gb em 9 [4032,fk,fh]:=x3 [4032,fk,fh] (b8 (O (I (E (G b3)))) iW)
lemma S0:Y ss dm 5:=X (N (G (E (G b3)))) Qj
lemma Qp:Y zt dm 5:=X (O (G (E (G b3)))) S0
lemma Qq:Y yp dm 5:=X (N (E (E (G b3)))) S0
lemma iY:Y lm dm 7:=d9 (N (I (I j4))) (H Qp (H S0 (H Qq a4))) (F (F q4))
lemma iZ:Y rc dm 4:=X (O (E (E (G b3)))) u4
lemma jA:Y jt dm 4:=X (N (F (F (E b3)))) u4
set_option maxHeartbeats 0 in
lemma dT:a5 gb ky lc ft gi 0x238e3924861 9 [4032,fq,fk,fh] Hz dm=AB:=by decide +kernel
lemma jB:a3 gb dm 9 [4032,fq,fk,fh]:=d0 (c7 (N (E (F c6))) (F (E (I f1)))) (H iY (H Ap (H iZ (H jA (H Qp (H Qq (H S0 a4))))))) dT
lemma jC:a3 gb dm 9 [4032,fk,fh]:=d5 fq (O (F (F (E b3)))) iX (d4 (N (I (F (E b3)))) jB)
lemma jD:a3 gb dm 9 [4032,fk]:=d5 fh (O (I (F (E b3)))) iV (d4 (N (G (F (E b3)))) jC)
lemma jE:a3 gb dm 9 [fk]:=d5 4032 (O (G (F (E b3)))) iJ (d4 (N (E (F (E b3)))) jD)
lemma jF:a3 gb dm 9 []:=d5 fk (O (E (F (E b3)))) iH (d4 (N (F (I (E b3)))) jE)
lemma jG:Y gb dm 9:=l9 jF
lemma S1:Y iy dm 9:=X (O (F (I (E b3)))) jG
lemma jH:Y kg ds 6:=X (N (I (I (E b3)))) x6
lemma jI:a3 gc eh 11 [63,4032,fp,fk]:=d0 (c7 (G (F c6)) (I (E (I f1)))) (H Bf (H iC (H (b8 (O (I (I (E b3)))) K4) (H (b8 (O (I (I (E b3)))) S1) (H (b8 (O (F (E (G b3)))) jH) a4))))) (I (F q4))
lemma jJ:a3 gv eh 9 []:=d0 (c7 (N (I (I c6))) (G (E (I f1)))) (H Bf a4) (G (F q4))
lemma Qr:Y ja ef 8:=X (N (G (I (E b3)))) R4
lemma jK:a3 gv ef 9 [fh]:=d0 (c7 (N (I (I c6))) (E (E (I f1)))) (H Qr a4) (E (F q4))
lemma Qs:Y 45771 ea 7:=X (O (G (I (E b3)))) v6
lemma jL:a3 gv ea 9 [4032,fh]:=d0 (c7 (N (I (I c6))) (F (F (G f1)))) (H Qs a4) (F (I q4))
lemma jM:a3 gv el 9 [4032,fp,fh]:=d0 (c7 (N (I (I c6))) (I (F (G f1)))) (H (b8 (N (E (G (I b3)))) Qf) a4) (I (I q4))
lemma Bl:Y uu dm 7:=X (N (E (I (E b3)))) Ay
lemma Bm:a9 jj 5:=k4 (O (I (I j4))) a4 (G (I q4))
lemma B6:a9 kf 5:=b9 (X (O (E (I (E b3)))) (a6 Bm))
lemma Bn:a9 xk 5:=b9 (X (N (F (G (E b3)))) (a6 B6))
lemma K5:a9 jo 5:=b9 (X (O (F (G (E b3)))) (a6 Bn))
lemma Qt:a9 jh 5:=b9 (X (N (I (G (E b3)))) (a6 K5))
lemma S2:a9 sl 5:=b9 (X (O (I (G (E b3)))) (a6 C6))
lemma S3:a9 so 5:=b9 (X (N (G (G (E b3)))) (a6 B6))
lemma Qu:a9 kv 5:=b9 (X (O (G (G (E b3)))) (a6 S3))
lemma C9:a9 jq 7:=k4 (N (G (I j4))) (H Qt (H B5 (H S2 (H Qu a4)))) (E (I q4))
lemma jN:a9 pk 7:=b9 (X (N (E (G (E b3)))) (a6 C9))
lemma Bo:a9 pw 7:=b9 (X (O (E (G (E b3)))) (a6 C9))
lemma z4:a9 io 7:=b9 (X (N (F (E (E b3)))) (a6 Bo))
lemma F5:a9 ja 7:=b9 (X (O (F (E (E b3)))) (a6 z4))
lemma Qv:Y 715 dm 4:=X (N (I (E (E b3)))) s0
lemma Bp:Y 45760 dm 4:=X (O (I (E (E b3)))) s0
lemma Qw:a9 aa9 5:=b9 (X (N (G (E (E b3)))) (a6 B5))
lemma Bq:a9 kg 5:=b9 (X (O (G (E (E b3)))) (a6 S3))
lemma jO:a3 gv dm 9 [63,4032,fp,fh]:=d0 (c7 (N (I (I c6))) (G (F (G f1)))) (H Bl (H (a8 4031 jN) (H (a8 4031 F5) (H Dp (H Qv (H Bp (H v7 (H (a8 4031 C8) (H (a8 4031 Qw) (H (a8 4031 Bq) a4)))))))))) (F (G q4))
lemma jP:a3 gv dm 9 [4032,fp,fh]:=d5 63 (N (E (E (E b3)))) jM (d4 (O (E (E (E b3)))) jO)
lemma jQ:a3 gv dm 9 [4032,fh]:=d5 fp (N (F (F (F b7)))) jL (d4 (O (F (F (F b7)))) jP)
lemma jR:a3 gv dm 9 [fh]:=d5 4032 (O (G (F (E b3)))) jK (d4 (N (I (F (F b7)))) jQ)
lemma jS:a3 gv dm 9 []:=d5 fh (O (I (F (E b3)))) jJ (d4 (O (I (F (F b7)))) jR)
lemma Br:Y gv dm 9:=l9 jS
lemma jT:Y 29444124699 dm 9:=X (N (G (F (F b7)))) Br
lemma Bs:Y gx dm 9:=X (O (G (F (F b7)))) Aw
lemma Qx:Y sg dm 4:=X (N (E (F (F b7)))) v7
lemma jU:Y nj dm 4:=X (O (E (F (F b7)))) M2
lemma jV:a9 20719861779 5:=b9 (X (N (F (I (F b7)))) (a6 F4))
set_option maxHeartbeats 0 in
lemma dU:a5 gc ly ld fw ac8 ac7 11 [63,4032,fp,fk,fh] Ii dm=AB:=by decide +kernel
lemma jW:a3 gc dm 11 [63,4032,fp,fk,fh]:=d0 (c7 (G (F c6)) (E (F (G f1)))) (H K4 (H jT (H S1 (H Br (H Bs (H (a8 4031 Bo) (H (a8 4031 F5) (H Qx (H Bp (H Ba (H v7 (H jU (H (a8 4031 Qw) (H (a8 4031 jV) (H (a8 4031 J9) a4))))))))))))))) dU
lemma jX:a3 gc dm 11 [63,4032,fp,fk]:=d5 fh (O (I (F (E b3)))) jI (d4 (O (F (I (F b7)))) jW)
lemma jY:a3 gc dm 11 [63,fp,fk]:=d5 4032 (O (G (F (E b3)))) hX (d4 (N (I (I (F b7)))) jX)
lemma jZ:a3 gc dm 11 [fp,fk]:=d5 63 (N (E (E (E b3)))) hW (d4 (O (I (I (F b7)))) jY)
lemma kA:a3 gc dm 11 [fp]:=d5 fk (O (E (F (E b3)))) gX (d4 (N (G (I (F b7)))) jZ)
lemma kB:a3 gc dm 11 []:=d5 fp (N (F (F (F b7)))) gT (d4 (N (G (G (E b4)))) kA)
lemma K6:Y gc dm 11:=l9 kB
lemma kC:a3 gc ef 11 [fs,fm,fj]:=x3 [fs,fm,fj] (b8 (O (G (I (F b7)))) K6)
lemma kD:a3 iz ee 9 []:=d0 (c7 (O (I (I c6))) (F (I (G f1)))) (H Ql a4) (I (G q4))
lemma kE:Y iu eo 7:=X (N (E (I (F b7)))) Ps
lemma kF:a3 iz eo 9 [fj]:=d0 (c7 (O (I (I c6))) (I (I (G f1)))) (H kE a4) (G (G q4))
lemma Qy:Y ir ex 8:=X (O (E (I (F b7)))) R4
lemma Qz:Y kn en 8:=X (N (F (G (F b7)))) Qy
lemma kG:a3 iz en 9 [fs,fj]:=d0 (c7 (O (I (I c6))) (G (I (G f1)))) (H Qz a4) (E (G q4))
lemma Ra:Y oc dl 4:=X (O (F (G (F b7)))) Be
lemma kH:a9 374865942 4:=b9 (X (N (I (G (F b7)))) (a6 Q8))
set_option maxHeartbeats 0 in
lemma dV:a5 iz wf va jg gi 0x24864924922 9 [fs,fl,fj] Im dl=AB:=by decide +kernel
lemma kI:a3 iz dl 9 [fs,fl,fj]:=d0 (c7 (O (I (I c6))) (E (I (G f1)))) (H x6 (H D2 (H R7 (H K3 (H Ra (H K0 (H (a8 4087 kH) a4))))))) dV
lemma kJ:a3 iz dl 9 [fs,fj]:=d5 fl (O (I (G (G b3)))) kG (d4 (O (I (G (F b7)))) kI)
lemma kK:a3 iz dl 9 [fj]:=d5 fs (O (F (G (G b3)))) kF (d4 (N (G (G (F b7)))) kJ)
lemma kL:a3 iz dl 9 []:=d5 fj (O (G (G (G b3)))) kD (d4 (N (E (G (G b3)))) kK)
lemma kM:Y iz dl 9:=l9 kL
lemma kN:Y 20719940819 dq 9:=X (O (G (G (F b7)))) kM
lemma kO:Y gv dq 9:=X (N (E (G (F b7)))) Br
lemma kP:a3 fx eb 9 []:=d0 (c7 (G (I c6)) (F (G (G f1)))) (H Px a4) (F (E q4))
lemma Rb:Y kt ds 8:=X (O (E (G (F b7)))) F3
lemma kQ:a3 fx fc 9 [fk]:=d0 (c7 (G (I c6)) (I (G (G f1)))) (H (b8 (N (F (E (F b7)))) Rb) a4) (I (E q4))
lemma kR:a3 fx ej 9 [fk,fh]:=d0 (c7 (G (I c6)) (G (G (G f1)))) (H R2 a4) (G (E q4))
lemma kS:Y jj dv 6:=X (O (F (E (F b7)))) x6
lemma kT:Y jc dv 6:=X (N (I (E (F b7)))) G7
lemma kU:Y 939527680 dv 4:=X (O (I (E (F b7)))) D2
lemma kV:Y jy dv 4:=X (N (G (E (F b7)))) z7
lemma kW:Y tz dv 4:=X (O (G (E (F b7)))) u4
lemma kX:Y 1625 dv 4:=X (N (E (E (F b7)))) z7
lemma dW:a5 fx jz kd ga fo 0x8e49249249248a2 9 [63,fk,fh] Iq dv=AB:=by decide +kernel
lemma kY:a3 fx dv 9 [63,fk,fh]:=d0 (c7 (G (I c6)) (E (G (G f1)))) (H kS (H kT (H kU (H Bc (H Pv (H kV (H Pw (H kW (H kX (H (a8 3583 S2) a4)))))))))) dW
lemma kZ:a3 fx dv 9 [fk,fh]:=d5 63 (O (E (E (F b7)))) kR (d4 (N (F (F (I b7)))) kY)
lemma lA:a3 fx dv 9 [fk]:=d5 fh (O (F (F (I b7)))) kQ (d4 (N (I (F (I b7)))) kZ)
lemma lB:a3 fx dv 9 []:=d5 fk (O (I (F (I b7)))) kP (d4 (N (F (I (E b3)))) lA)
lemma Bt:Y fx dv 9:=l9 lB
lemma lC:Y fx dp 9:=X (N (G (F (I b7)))) Bt
lemma lD:a3 fx dp 9 []:=x3 [] lC
lemma lE:a3 fx dv 9 [fj]:=x3 [fj] Bt
lemma Bu:Y ke dp 8:=X (O (G (F (I b7)))) Vd
lemma Rc:Y kt dr 8:=X (N (E (F (I b7)))) Bu
lemma Rd:Y fx dr 9:=d9 (c7 (G (I c6)) (F (E (G f1)))) (H Rc a4) (E (E q4))
lemma lF:a3 fx dr 9 [fm,fj]:=x3 [fm,fj] Rd
lemma lG:Y fx dm 9:=d9 (c7 (G (I c6)) (I (E (G f1)))) (H K4 a4) (F (F q5))
lemma lH:a3 fx dm 9 [fm,fj,fz]:=x3 [fm,fj,fz] lG
lemma lI:Y 10907811840 du 4:=X (O (E (F (I b7)))) s0
lemma lJ:Y 15267266574 dv 6:=X (N (F (I (I b7)))) U9
lemma lK:Y aa5 eb 8:=d9 (O (G (I j4))) (H (b8 (N (F (E (E b4)))) lI) (H (b8 (N (E (E (F b3)))) Qb) (H (b8 (N (E (E (F b3)))) lJ) a4))) (I (F q5))
lemma lL:Y lp ee 8:=X (O (F (I (I b7)))) lK
lemma lM:a3 gw ee 9 []:=d0 (c7 (N (E (I c6))) (G (E (G f1)))) (H lL a4) (G (F q5))
lemma lN:Y jb er 7:=X (N (I (I (I b7)))) v6
lemma lO:a3 gw er 9 [fj]:=d0 (c7 (N (E (I c6))) (E (E (G f1)))) (H lN a4) (E (F q5))
lemma lP:Y gw dr 9:=d9 (c7 (N (E (I c6))) (F (F (E f1)))) (H G5 a4) (F (I q5))
lemma lQ:a3 gw dz 9 [fm,fj]:=x3 [fm,fj] (b8 (O (G (I (F b3)))) lP)
lemma lR:a9 od 7:=b9 (X (O (I (I (I b7)))) (a6 C9))
lemma lS:a9 it 5:=b9 (X (N (G (I (I b7)))) (a6 C6))
lemma lT:a9 477216796 6:=b9 (X (O (G (I (I b7)))) (a6 Av))
lemma Re:a9 ac2 6:=b9 (X (N (E (I (I b7)))) (a6 lT))
lemma Rf:Y ri dl 4:=X (O (E (I (I b7)))) u4
lemma lU:Y 26178748416 dl 4:=X (N (F (G (I b7)))) g3
lemma lV:Y tw dl 4:=X (O (F (G (I b7)))) C7
set_option maxHeartbeats 0 in
lemma dX:a5 gw ur uv ga ia 0x249249249228e1 9 [fm,fj,fz] Ix dl=AB:=by decide +kernel
lemma lW:a3 gw dl 9 [fm,fj,fz]:=d0 (c7 (N (E (I c6))) (I (F (E f1)))) (H (a8 4087 lR) (H (a8 4087 lS) (H (a8 4087 Re) (H Rf (H D4 (H Qo (H Bb (H lU (H lV a4))))))))) dX
lemma lX:a3 gw dl 9 [fm,fj]:=d5 fz (N (I (G (I b7)))) lQ (d4 (O (I (G (I b7)))) lW)
lemma lY:a3 gw dl 9 [fj]:=d5 fm (O (E (I (G b3)))) lO (d4 (N (G (G (I b7)))) lX)
lemma lZ:a3 gw dl 9 []:=d5 fj (O (G (G (G b3)))) lM (d4 (N (E (G (G b3)))) lY)
lemma mA:Y gw dl 9:=l9 lZ
lemma mB:Y fx du 9:=X (O (G (G (I b7)))) mA
lemma mC:a3 fx du 9 [fr,fm,fj,fz]:=x3 [fr,fm,fj,fz] mB
lemma mD:Y ng dp 4:=X (N (E (G (I b7)))) v7
lemma mE:Y tn dp 4:=X (O (E (G (I b7)))) u0
lemma mF:Y kr dp 4:=X (N (F (E (I b7)))) u0
lemma S4:Y jf dp 6:=X (O (F (E (I b7)))) D3
lemma mG:Y jo dp 6:=X (N (I (E (I b7)))) U9
lemma mH:Y je dp 8:=d9 (c7 (O (E (F c6))) (G (F (E f1)))) (H mD (H Pq (H mE (H Ar (H mF (H Pr (H S4 (H mG a4)))))))) (I (I q5))
lemma mI:Y js dw 8:=X (O (I (E (I b7)))) mH
lemma Bv:Y jw dw 6:=X (N (G (E (I b7)))) G7
lemma Rg:Y jc dw 6:=X (O (G (E (I b7)))) G7
lemma mJ:Y kt dw 7:=X (N (E (E (I b7)))) K0
lemma Rh:Y fx dw 9:=d9 (c7 (G (I c6)) (E (F (E f1)))) (H mI (H Bv (H Rg (H mJ (H (a8 4094 R0) a4))))) (G (I q5))
lemma mK:a3 fx dw 9 [fk,fr,fm,fj,fz]:=x3 [fk,fr,fm,fj,fz] Rh
lemma K7:Y kv ds 6:=X (O (E (E (I b7)))) x6
lemma Ri:Y jy ds 4:=X (N (F (F (G b7)))) u4
lemma mL:Y tz ds 4:=X (O (F (F (G b7)))) z7
lemma Rj:Y lw ds 4:=X (N (I (F (G b7)))) Be
lemma mM:Y jr ds 4:=X (O (I (F (G b7)))) v7
lemma mN:Y fx ds 9:=d9 (c7 (G (I c6)) (F (I (E f1)))) (H Rb (H V0 (H K7 (H Ri (H mL (H Rj (H mM a4))))))) (E (I q5))
lemma mO:a3 fx ds 9 [63,fk,fr,fm,fj,fz]:=x3 [63,fk,fr,fm,fj,fz] mN
lemma Rk:Y jr dq 4:=X (N (G (F (G b7)))) u4
lemma Rl:Y zx dq 4:=X (O (G (F (G b7)))) g3
lemma mP:Y nh dq 4:=X (N (E (F (G b7)))) u0
set_option maxHeartbeats 0 in
lemma dY:a5 fx jz kd ga fo 0x9249249249228e1 9 [63,fk,fh,fr,fm,fj,fz] Jb dq=AB:=by decide +kernel
lemma mQ:a3 fx dq 9 [63,fk,fh,fr,fm,fj,fz]:=d0 (c7 (G (I c6)) (I (I (E f1)))) (H (a8 4093 C9) (H (a8 4093 S2) (H (a8 4093 R0) (H (a8 4093 Pk) (H (a8 4093 At) (H Rk (H Rl (H M2 (H mP (H Pd a4)))))))))) dY
lemma mR:a9 62159585337 7:=b9 (X (O (E (F (G b7)))) (a6 C9))
lemma mS:a9 27262976025 5:=b9 (X (N (F (I (G b7)))) (a6 K5))
lemma F6:a9 jw 5:=b9 (X (O (F (I (G b7)))) (a6 B5))
set_option maxHeartbeats 0 in
lemma dZ:a5 fx jz kd ga fo 0x9228e38e38e3861 9 [63,4032,fk,fh,fr,fm,fj,fz] Jc Z=AB:=by decide +kernel
lemma mT:a3 fx Z 9 [63,4032,fk,fh,fr,fm,fj,fz]:=d0 (c7 (G (I c6)) (G (I (E f1)))) (H (a6 mR) (H (a6 C9) (H (a6 K1) (H (a6 mS) (H (a6 F6) (H (a6 S2) (H (a6 Qt) (H (a6 B5) (H (a6 R0) (H (a6 Pj) a4)))))))))) dZ
lemma mU:a3 fx Z 9 [63,fk,fh,fr,fm,fj,fz]:=d5 4032 (N (I (I (G b7)))) mQ (d4 (O (I (I (G b7)))) mT)
lemma mV:a3 fx Z 9 [63,fk,fr,fm,fj,fz]:=d5 fh (N (G (I (G b7)))) mO (d4 (O (G (I (G b7)))) mU)
lemma mW:a3 fx Z 9 [fk,fr,fm,fj,fz]:=d5 63 (N (E (I (G b7)))) mK (d4 (O (E (I (G b7)))) mV)
lemma mX:a3 fx Z 9 [fr,fm,fj,fz]:=d5 fk (N (F (G (G b7)))) mC (d4 (O (F (G (G b7)))) mW)
lemma mY:a3 fx Z 9 [fm,fj,fz]:=d5 fr (N (I (G (G b7)))) lH (d4 (O (I (G (G b7)))) mX)
lemma mZ:a3 fx Z 9 [fm,fj]:=d5 fz (N (G (G (G b7)))) lF (d4 (O (I (G (I b7)))) mY)
lemma nA:a3 fx Z 9 [fj]:=d5 fm (O (G (G (G b7)))) lE (d4 (N (G (G (I b7)))) mZ)
lemma nB:a3 fx Z 9 []:=d5 fj (N (E (G (G b7)))) lD (d4 (N (E (G (G b3)))) nA)
lemma S5:a9 fx 9:=b9 (l9 nB)
lemma S6:a9 oh 9:=b9 (X (O (E (G (G b7)))) (a6 S5))
lemma nC:Y 19327427712 dq 4:=X (N (F (E (G b7)))) R7
lemma nD:Y 37449 dq 4:=X (O (F (E (G b7)))) s1
set_option maxHeartbeats 0 in
lemma eA:a5 gc ly ld fw fo 0x9a69a68e1861861 11 [fr,fs,fm,fj] Jd dq=AB:=by decide +kernel
lemma nE:a3 gc dq 11 [fr,fs,fm,fj]:=d0 (c7 (G (F c6)) (E (I (E f1)))) (H kN (H R1 (H R8 (H kO (H (a8 4093 S6) (H Aq (H Pm (H Pl (H nC (H nD a4)))))))))) eA
lemma nF:a3 gc dq 11 [fs,fm,fj]:=d5 fr (N (I (E (G b7)))) kC (d4 (O (I (E (G b7)))) nE)
lemma nG:a3 gc dq 11 [fm,fj]:=d5 fs (N (G (E (G b7)))) gL (d4 (O (G (E (G b7)))) nF)
lemma nH:a3 gc dq 11 [fj]:=d5 fm (N (E (E (G b7)))) gE (d4 (N (G (G (I b7)))) nG)
lemma nI:a3 gc dq 11 []:=d5 fj (O (E (E (G b7)))) fY (d4 (N (E (G (G b3)))) nH)
lemma F7:Y gc dq 11:=l9 nI
lemma Bw:Y jk du 11:=X (N (F (F (E b7)))) F7
lemma nJ:a3 b6 ek 14 ek:=g9 g7 h7 (O (F (F (E b7)))) (b8 (N (I (F (E b7)))) Bw)
lemma nK:Y 425985625 ey 9:=X (O (I (F (E b7)))) R3
lemma nL:a3 b6 ey 14 ey:=g9 g7 h7 (N (G (F (E b7)))) nK
lemma nM:a3 b6 ei 14 ei:=g9 g7 h7 (O (G (F (E b7)))) (b8 (O (G (E (G b4)))) F7)
lemma Rm:Y it ds 6:=X (N (E (F (E b7)))) M0
lemma Rn:Y la ds 6:=X (O (E (F (E b7)))) M0
lemma Ro:Y ks ds 7:=X (N (F (I (E b7)))) Bl
lemma nN:Y 2662410 dt 4:=d9 (N (E (I j4))) a4 (F (G q5))
lemma Bx:Y we ds 4:=X (O (F (I (E b7)))) nN
lemma By:Y sj ds 9:=d9 (O (E (I j4))) (H Rm (H Rn (H K7 (H (a8 4063 C9) (H Ro (H U8 (H Bx a4))))))) (I (G q5))
lemma Rp:Y pe ds 4:=X (N (I (I (E b7)))) s1
lemma Bz:Y gm ds 8:=X (O (I (I (E b7)))) G8
lemma nO:a3 ix dy 11 []:=d0 (c7 (O (E (I c6))) (F (G (E f1)))) (H (b8 (O (F (G (F b4)))) U8) (H (a8 2015 v8) (H (b8 (O (F (G (F b4)))) K7) (H (b8 (O (F (G (F b4)))) By) (H (a8 2015 S5) (H (b8 (O (F (G (F b4)))) Rp) (H (b8 (O (F (G (F b4)))) Bz) (H (b8 (O (F (G (F b4)))) R9) (H M1 a4))))))))) (G (G q5))
lemma Ca:Y pu ds 4:=X (N (G (I (E b7)))) Bg
lemma Rq:a9 zq 5:=b9 (X (O (G (I (E b7)))) (a6 F4))
lemma nP:Y yd ds 9:=d9 (N (F (G j4))) (H Ca (H (a8 4063 v8) (H (a8 4063 F6) (H (a8 4063 Rq) (H Bz (H V0 (H Rn (H Ri a4)))))))) (E (G q5))
lemma nQ:a3 ix eh 11 [fz]:=d0 (c7 (O (E (I c6))) (I (G (E f1)))) (H (b8 (O (F (E (G b3)))) Ca) (H (b8 (O (F (E (G b3)))) Bx) (H (a8 3999 F6) (H (b8 (O (F (E (G b3)))) K7) (H (b8 (O (F (E (G b3)))) V0) (H (b8 (O (F (E (G b3)))) By) (H (b8 (O (F (E (G b3)))) Rj) (H (b8 (O (F (E (G b3)))) R9) (H (b8 (O (F (E (G b3)))) nP) (H (b8 (O (I (I (E b3)))) K4) a4)))))))))) (F (E q5))
set_option maxHeartbeats 0 in
lemma eB:a5 ix sv zv fw fo 0x8629a18649269a6 11 [fr,fz] Jj ds=AB:=by decide +kernel
lemma nR:a3 ix ds 11 [fr,fz]:=d0 (c7 (O (E (I c6))) (G (G (E f1)))) (H Ca (H U8 (H Bx (H K7 (H Rm (H By (H (a8 4063 S5) (H Rp (H Bz (H R9 a4)))))))))) eB
lemma nS:a3 ix ds 11 [fz]:=d5 fr (N (E (I (E b7)))) nQ (d4 (O (E (I (E b7)))) nR)
lemma nT:a3 ix ds 11 []:=d5 fz (N (F (G (E b7)))) nO (d4 (O (F (G (E b7)))) nS)
lemma K8:Y ix ds 11:=l9 nT
lemma nU:a3 b6 (B 3039) 14 (B 3039):=g9 g7 h7 (N (I (G (E b7)))) (b8 (O (I (G (E b7)))) K8)
lemma Cb:Y jk dl 11:=X (N (G (G (E b7)))) F7
lemma nV:a3 b6 ee 14 ee:=g9 g7 h7 (O (G (G (E b7)))) (b8 (N (E (G (E b7)))) Cb)
lemma K9:a9 gw 9:=b9 (X (O (E (G (E b7)))) (a6 S5))
lemma S7:a9 s2 9:=b9 (X (N (F (E (E b7)))) (a6 K9))
lemma nW:Y ir fa 8:=X (O (F (E (E b7)))) K2
lemma nX:a3 fu fa 10 []:=d0 (c7 (F (G c6)) (E (G (E f1)))) (H nW a4) (I (E q5))
lemma nY:Y ir ez 8:=X (N (I (E (E b7)))) K2
lemma nZ:a3 fu ez 10 [fp]:=d0 (c7 (F (G c6)) (F (E (E f1)))) (H nY a4) (G (E q5))
lemma oA:a3 fu ep 10 [63,fp]:=d0 (c7 (F (G c6)) (I (E (E f1)))) (H R4 a4) (E (E q5))
lemma oB:a3 fu en 10 [63,fp,fh]:=d0 (c7 (F (G c6)) (G (E (E f1)))) (H Qz a4) (F (F q6))
lemma oC:a3 fu ex 10 [63,fp,fq,fh]:=d0 (c7 (F (G c6)) (E (E (E f1)))) (H Qy a4) (I (F q6))
lemma F8:a9 kn 7:=b9 (X (O (I (E (E b7)))) (a6 Bo))
lemma L1:a9 ir 7:=b9 (X (N (G (E (E b7)))) (a6 z4))
lemma Cc:Y ux dx 4:=X (O (G (E (E b7)))) v7
lemma Cd:Y uy dx 4:=X (N (E (E (E b7)))) y4
lemma oD:Y L9 dx 6:=d9 (O (F (G j4))) (H Cd (H Cc a4)) (G (F q6))
lemma Ce:a9 tb 6:=k4 (N (I (G j4))) (H B6 a4) (E (F q6))
lemma Cf:Y jd dx 8:=d9 (O (I (G j4))) (H Cc (H Cd (H oD (H (a8 3839 Ce) a4)))) (F (I q6))
lemma Rr:a9 pl 5:=b9 (X (O (E (E (E b7)))) (a6 B6))
lemma oE:a9 1597824 3:=b9 (X (N (F (F (F c8)))) (a6 H1))
lemma L2:a9 sy 5:=b9 (X (O (F (F (F c8)))) (a6 r0))
lemma S8:a9 pn 6:=k4 (N (G (G j4))) (H L2 a4) (I (I q6))
lemma Cg:a9 ob 6:=b9 (X (N (I (F (F c8)))) (a6 S8))
lemma oF:a9 iu 5:=b9 (X (O (I (F (F c8)))) (a6 B6))
lemma oG:a9 L0 8:=k4 (O (G (G j4))) (H Rr (H oE (H Cg (H Ce (H z4 (H r0 (H oF a4))))))) (G (I q6))
lemma Rs:Y ab7 dx 4:=X (N (G (F (F c8)))) y4
lemma Ch:a9 vm 5:=b9 (X (O (G (F (F c8)))) (a6 x4))
lemma S9:Y wp dl 6:=d9 (N (E (G j4))) (H (a8 4087 Ch) a4) (E (I q6))
lemma Ci:Y ww dl 6:=X (N (E (F (F c8)))) S9
lemma oH:Y 1864135 dx 6:=X (O (E (F (F c8)))) Ci
lemma oI:Y oc dx 4:=X (N (F (I (F c8)))) Rs
set_option maxHeartbeats 0 in
lemma eC:a5 fu iw ip fy ia 0x259639658618a2 10 [63,4032,fp,fq,fh] Jv dx=AB:=by decide +kernel
lemma oJ:a3 fu dx 10 [63,4032,fp,fq,fh]:=d0 (c7 (F (G c6)) (F (F (F f2)))) (H (a8 3839 F8) (H (a8 3839 L1) (H Cf (H (a8 3839 oG) (H Cd (H Rs (H oH (H Cc (H oI a4))))))))) eC
lemma oK:a3 fu dx 10 [63,fp,fq,fh]:=d5 4032 (O (F (I (F c8)))) oC (d4 (N (I (I (F c8)))) oJ)
lemma oL:a3 fu dx 10 [63,fp,fh]:=d5 fq (O (I (I (F c8)))) oB (d4 (N (G (I (F c8)))) oK)
lemma oM:a3 fu dx 10 [63,fp]:=d5 fh (O (G (I (F c8)))) oA (d4 (N (E (I (F c8)))) oL)
lemma oN:a3 fu dx 10 [fp]:=d5 63 (O (E (I (F c8)))) nZ (d4 (N (F (G (F c8)))) oM)
lemma oO:a3 fu dx 10 []:=d5 fp (O (F (G (F c8)))) nX (d4 (N (G (G (E b4)))) oN)
lemma oP:a3 fu el 10 [fl]:=d0 (c7 (F (G c6)) (I (F (F f2)))) (H Qe a4) (F (G q6))
lemma oQ:a3 fu eh 10 [63,fl]:=d0 (c7 (F (G c6)) (G (F (F f2)))) (H Bf a4) (I (G q6))
lemma Rt:Y jq ed 8:=X (N (I (G (F c8)))) Az
lemma oR:Y ja ea 8:=X (O (I (G (F c8)))) Rt
lemma oS:a3 fu ea 10 [63,fh,fl]:=d0 (c7 (F (G c6)) (E (F (F f2)))) (H oR a4) (G (G q6))
lemma oT:a3 fu em 10 [63,fp,fh,fl]:=d0 (c7 (F (G c6)) (F (I (F f2)))) (H K2 a4) (E (G q6))
lemma oU:a3 fu ef 10 [63,fp,fq,fh,fl]:=d0 (c7 (F (G c6)) (I (I (F f2)))) (H Qr a4) (F (E q6))
lemma oV:a9 20401172499 5:=b9 (X (N (G (G (F c8)))) (a6 C8))
lemma Cj:a9 pp 5:=b9 (X (O (G (G (F c8)))) (a6 F4))
lemma T0:a9 oi 5:=b9 (X (N (E (G (F c8)))) (a6 S3))
lemma T1:a9 wq 3:=k4 (O (E (G j4))) a4 (I (E q6))
lemma Ru:a9 af6 3:=b9 (X (O (E (G (F c8)))) (a6 T1))
lemma Ck:a9 vr 6:=k4 (N (F (E j4))) (H K5 (H Ph (H Ru a4))) (G (E q6))
lemma D0:a9 ra 6:=b9 (X (N (F (E (F c8)))) (a6 Ck))
lemma Rv:a9 yq 6:=b9 (X (O (F (E (F c8)))) (a6 D0))
lemma L3:a9 ks 6:=b9 (X (N (I (E (F c8)))) (a6 Rv))
lemma Cl:a9 pm 6:=b9 (X (O (I (E (F c8)))) (a6 L3))
lemma oW:a9 pu 3:=b9 (X (N (G (E (F c8)))) (a6 Dt))
lemma Cm:a9 ta 8:=k4 (O (F (E j4))) (H F8 (H oV (H Cj (H T0 (H Cl (H oW a4)))))) (E (E q6))
lemma oX:Y lw dm 4:=X (O (G (E (F c8)))) y4
lemma oY:Y rc dp 4:=X (N (E (E (F c8)))) y4
lemma Rw:Y xo dp 5:=d9 (N (I (E j4))) (H oY a4) (F (F q7))
lemma oZ:Y 22554084672 dm 5:=X (O (E (E (F c8)))) Rw
set_option maxHeartbeats 0 in
lemma eD:a5 fu iw ip fy ia 0x239249259618a2 10 [63,4032,fp,fq,fh,fl] Kf dm=AB:=by decide +kernel
lemma pA:a3 fu dm 10 [63,4032,fp,fq,fh,fl]:=d0 (c7 (F (G c6)) (G (I (F f2)))) (H (a8 4031 F5) (H (a8 4031 z4) (H (a8 4031 Cm) (H oX (H v7 (H oZ (H (a8 4031 Cj) (H (a8 4031 x4) (H (a8 4031 Cl) a4))))))))) eD
lemma pB:a3 fu dm 10 [63,fp,fq,fh,fl]:=d5 4032 (O (G (F (E b3)))) oU (d4 (N (F (F (I c8)))) pA)
lemma pC:a3 fu dm 10 [63,fp,fh,fl]:=d5 fq (O (F (F (E b3)))) oT (d4 (O (F (F (I c8)))) pB)
lemma pD:a3 fu dm 10 [63,fh,fl]:=d5 fp (N (F (F (F b7)))) oS (d4 (N (I (F (I c8)))) pC)
lemma pE:a3 fu dm 10 [63,fl]:=d5 fh (O (I (F (E b3)))) oQ (d4 (O (I (F (I c8)))) pD)
lemma pF:a3 fu dm 10 [fl]:=d5 63 (N (E (E (E b3)))) oP (d4 (N (G (F (I c8)))) pE)
lemma pG:Y rp dp 6:=X (O (G (F (I c8)))) D3
lemma pH:Y tc dp 6:=X (N (E (F (I c8)))) D3
lemma pI:Y kf dp 6:=X (O (E (F (I c8)))) D3
lemma pJ:Y 335545620 dp 4:=X (N (F (I (I c8)))) y4
lemma Rx:Y pg dp 7:=d9 (O (I (E j4))) (H S4 (H pJ (H V2 (H Rw a4)))) (I (F q7))
lemma Ry:Y aa0 dp 7:=X (O (F (I (I c8)))) Rx
lemma pK:Y 20406075392 dp 4:=X (N (I (I (I c8)))) Bg
lemma Rz:Y jd dp 9:=d9 (N (G (E j4))) (H pG (H pH (H Dq (H pI (H Ry (H pK a4)))))) (G (F q7))
lemma pL:Y pm dp 7:=X (O (I (I (I c8)))) Bl
lemma pM:Y St dp 8:=d9 (O (G (E j4))) (H pL (H Ry a4)) (E (F q7))
lemma pN:Y 90134 dp 4:=X (N (G (I (I c8)))) z6
lemma pO:a3 fu dp 10 [fr,fl]:=d0 (c7 (F (G c6)) (E (I (F f2)))) (H Rz (H (a8 3071 F8) (H (a8 3071 L1) (H (a8 3071 z4) (H pM (H pN (H (a8 3071 x4) a4))))))) (F (I q7))
lemma pP:Y oc dn 4:=X (O (G (I (I c8)))) y4
lemma Sa:Y ob dn 7:=d9 (N (E (E j4))) (H Vj (H pP (H y4 a4))) (I (I q7))
lemma pQ:Y lv dn 4:=X (N (E (I (I c8)))) C7
lemma pR:a3 fu dn 10 [fr,fl,fj]:=d0 (c7 (F (G c6)) (F (G (F f2)))) (H Do (H D3 (H (a8 3967 F8) (H Sa (H pQ (H C7 a4)))))) (G (I q7))
lemma Cn:Y ku ds 9:=X (O (E (I (I c8)))) Rz
lemma pS:Y jd ds 9:=X (N (F (G (I c8)))) Cn
lemma pT:a3 fu ds 10 [fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (I (G (F f2)))) (H pS a4) (E (I q7))
lemma pU:Y vl dt 9:=X (O (F (G (I c8)))) Do
lemma pV:a3 fu dt 10 [fh,fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (G (G (F f2)))) (H pU a4) (F (G q7))
lemma pW:Y pp dl 6:=X (N (I (G (I c8)))) G6
set_option maxHeartbeats 0 in
lemma eE:a5 fu iw ip fy gi 0x239259658e3 10 [fp,fh,fr,fs,fl,fj] Ko dl=AB:=by decide +kernel
lemma pX:a3 fu dl 10 [fp,fh,fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (E (G (F f2)))) (H x6 (H pW (H Ra (H u4 (H K3 (H (a8 4087 x4) (H S9 a4))))))) eE
lemma pY:Y 12483 dq 4:=X (O (I (G (I c8)))) g3
lemma pZ:Y jd dq 8:=X (N (G (G (I c8)))) Cf
lemma qA:a3 fu dq 10 [fp,fq,fh,fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (F (E (F f2)))) (H (a8 4093 L1) (H (a8 4093 F5) (H (a8 4093 z4) (H (a8 4093 r0) (H (a8 4093 x4) (H (a8 4093 T1) (H pY (H pZ (H Pe a4))))))))) (I (G q7))
lemma Sb:a9 rp 5:=b9 (X (O (G (G (I c8)))) (a6 B6))
lemma Sc:a9 91542 5:=b9 (X (N (E (G (I c8)))) (a6 x4))
lemma qB:Y lw dw 4:=X (O (E (G (I c8)))) z7
set_option maxHeartbeats 0 in
lemma eF:a5 fu iw ip fy fo 0x9669249249228a2 10 [4032,fp,fq,fh,fr,fs,fl,fj] Kq dw=AB:=by decide +kernel
lemma qC:a3 fu dw 10 [4032,fp,fq,fh,fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (I (E (F f2)))) (H (a8 4094 F8) (H (a8 4094 L1) (H (a8 4094 F5) (H (a8 4094 T0) (H (a8 4094 Sb) (H (a8 4094 Sc) (H (a8 4094 r0) (H (a8 4094 Bq) (H (a8 4094 T1) (H qB a4)))))))))) eF
set_option maxHeartbeats 0 in
lemma eG:a5 fu iw ip fy fo 0x8e49249248a28a2 10 [63,4032,fp,fq,fh,fr,fs,fl,fj] Kr Z=AB:=by decide +kernel
lemma qD:a3 fu Z 10 [63,4032,fp,fq,fh,fr,fs,fl,fj]:=d0 (c7 (F (G c6)) (G (E (F f2)))) (H (a6 F8) (H (a6 L1) (H (a6 F5) (H (a6 z4) (H (a6 T0) (H (a6 Sb) (H (a6 Rr) (H (a6 r0) (H (a6 Bq) (H (a6 Cl) a4)))))))))) eG
lemma qE:a3 fu Z 10 [4032,fp,fq,fh,fr,fs,fl,fj]:=d5 63 (N (E (I (G b7)))) qC (d4 (N (F (E (I c8)))) qD)
lemma qF:a3 fu Z 10 [fp,fq,fh,fr,fs,fl,fj]:=d5 4032 (N (I (I (G b7)))) qA (d4 (O (F (E (I c8)))) qE)
lemma qG:a3 fu Z 10 [fp,fh,fr,fs,fl,fj]:=d5 fq (N (I (E (I c8)))) pX (d4 (O (I (E (I c8)))) qF)
lemma qH:a3 fu Z 10 [fh,fr,fs,fl,fj]:=d5 fp (N (G (E (I c8)))) pV (d4 (O (G (E (I c8)))) qG)
lemma qI:a3 fu Z 10 [fr,fs,fl,fj]:=d5 fh (N (G (I (G b7)))) pT (d4 (N (E (E (I c8)))) qH)
lemma qJ:a3 fu Z 10 [fr,fl,fj]:=d5 fs (O (E (E (I c8)))) pR (d4 (N (F (F (G c8)))) qI)
lemma qK:a3 fu Z 10 [fr,fl]:=d5 fj (N (E (G (G b7)))) pO (d4 (O (F (F (G c8)))) qJ)
lemma qL:a3 fu Z 10 [fl]:=d5 fr (N (I (G (G b7)))) pF (d4 (N (I (F (G c8)))) qK)
lemma qM:a3 fu Z 10 []:=d5 fl (O (I (F (G c8)))) oO (d4 (N (G (F (G c8)))) qL)
lemma T2:a9 fu 10:=b9 (l9 qM)
lemma qN:a3 ij dz 9 []:=d0 (c7 (I (G c6)) (E (E (F f2)))) (H v6 a4) (G (G q7))
lemma qO:Y lr ee 7:=X (O (G (F (G c8)))) Dj
lemma qP:a3 ij ee 9 [fz]:=d0 (c7 (I (G c6)) (F (F (I f2)))) (H qO a4) (E (G q7))
lemma qQ:a3 ij eo 9 [fj,fz]:=d0 (c7 (I (G c6)) (I (F (I f2)))) (H Qm a4) (F (E q7))
lemma qR:a3 ij er 9 [fs,fj,fz]:=d0 (c7 (I (G c6)) (G (F (I f2)))) (H Qn a4) (I (E q7))
lemma qS:Y lr dl 6:=X (N (E (F (G c8)))) G7
lemma T3:Y s3 dm 6:=d9 (O (E (E j4))) (H Bp (H Qv a4)) (G (E q7))
lemma Sd:Y ad1 dl 6:=X (O (E (F (G c8)))) T3
lemma eH:a5 ij su s6 jl gi 0x228a4924924 9 [fs,fm,fj,fz] Kx dl=AB:=by decide +kernel
lemma qT:a3 ij dl 9 [fs,fm,fj,fz]:=d0 (c7 (I (G c6)) (E (F (I f2)))) (H R7 (H s1 (H D2 (H Po (H g3 (H qS (H Sd a4))))))) eH
lemma qU:a3 ij dl 9 [fs,fj,fz]:=d5 fm (O (E (I (G b3)))) qR (d4 (N (F (I (G c8)))) qT)
lemma qV:a3 ij dl 9 [fj,fz]:=d5 fs (O (F (G (G b3)))) qQ (d4 (O (F (I (G c8)))) qU)
lemma qW:a3 ij dl 9 [fz]:=d5 fj (O (G (G (G b3)))) qP (d4 (N (I (I (G c8)))) qV)
lemma qX:a3 ij dl 9 []:=d5 fz (N (I (G (I b7)))) qN (d4 (O (F (G (E b7)))) qW)
lemma qY:Y ij dl 9:=l9 qX
lemma Se:Y rf dt 9:=X (O (I (I (G c8)))) qY
lemma Sf:Y rf dv 9:=X (N (G (I (G c8)))) Se
lemma qZ:Y lx dv 10:=d9 (c7 (G (G c6)) (F (I (I f2)))) (H Sf a4) (E (E q7))
lemma Sg:Y ot dw 10:=X (O (G (I (G c8)))) qZ
lemma Sh:Y re dw 7:=X (N (E (I (G c8)))) Sa
lemma rA:a3 im dp 8 []:=d0 (c7 (N (E (G c6))) (I (I (I f2)))) (H (a8 3071 Bh) (H (a8 3071 Ch) (H S4 (H Dr a4)))) (F (F q8))
lemma rB:a3 im dn 8 [fj]:=d0 (c7 (N (E (G c6))) (G (I (I f2)))) (H Dm a4) (I (F q8))
lemma F9:a9 ou 5:=b9 (X (O (E (I (G c8)))) (a6 r0))
lemma Si:Y ae9 dl 4:=X (N (F (G (G c8)))) g3
lemma rC:a3 im dl 8 [fs,fj]:=d0 (c7 (N (E (G c6))) (E (I (I f2)))) (H (a8 4087 F9) (H (a8 4087 D0) (H K0 (H S9 (H Si a4))))) (G (F q8))
lemma rD:a3 im du 8 [fq,fs,fj]:=d0 (c7 (N (E (G c6))) (F (G (I f2)))) (H Qh a4) (E (F q8))
lemma rE:a9 357912597 6:=b9 (X (O (F (G (G c8)))) (a6 D0))
lemma rF:a9 352321557 3:=b9 (X (N (I (G (G c8)))) (a6 H1))
lemma rG:a9 vz 3:=b9 (X (O (I (G (G c8)))) (a6 H1))
lemma rH:a9 4792338 3:=b9 (X (N (G (G (G c8)))) (a6 H1))
set_option maxHeartbeats 0 in
lemma eI:a5 im wo vt gj ia 0x249249218628a2 8 [fq,fk,fs,fj] Ld Z=AB:=by decide +kernel
lemma rI:a3 im Z 8 [fq,fk,fs,fj]:=d0 (c7 (N (E (G c6))) (I (G (I f2)))) (H (a6 F9) (H (a6 Bh) (H (a6 Ch) (H (a6 rE) (H (a6 D0) (H (a6 rF) (H (a6 rG) (H (a6 Dt) (H (a6 rH) a4))))))))) eI
lemma rJ:a3 im Z 8 [fq,fs,fj]:=d5 fk (N (F (G (G b7)))) rD (d4 (O (G (G (G c8)))) rI)
lemma rK:a3 im Z 8 [fs,fj]:=d5 fq (N (I (E (I c8)))) rC (d4 (N (E (G (G c8)))) rJ)
lemma rL:a3 im Z 8 [fj]:=d5 fs (O (E (E (I c8)))) rB (d4 (N (G (G (F b7)))) rK)
lemma rM:a3 im Z 8 []:=d5 fj (N (E (G (G b7)))) rA (d4 (N (E (G (G b3)))) rL)
lemma G0:a9 im 8:=b9 (l9 rM)
lemma rN:Y lj dw 4:=X (O (E (G (G c8)))) C7
lemma rO:Y nj dw 4:=X (N (F (E (G c8)))) z7
lemma Sj:a9 ad9 6:=b9 (X (O (F (E (G c8)))) (a6 Au))
lemma rP:a3 gk dw 11 []:=d0 (c7 (O (E (G c6))) (G (G (I f2)))) (H Sg (H Pg (H Sh (H (a8 4094 G0) (H rN (H rO (H (a8 4094 Sj) a4))))))) (F (I q8))
lemma rQ:a3 gk dt 11 [63]:=d0 (c7 (O (E (G c6))) (E (G (I f2)))) (H H0 a4) (I (I q8))
lemma T4:a9 vq 8:=b9 (X (N (I (E (G c8)))) (a6 G0))
lemma rR:a3 kk dw 8 []:=d0 (c7 (F (E c6)) (F (E (I f2)))) (H Sh a4) (G (I q8))
lemma Sk:a9 ae0 5:=b9 (X (O (I (E (G c8)))) (a6 K1))
lemma T5:a9 jf 5:=b9 (X (N (G (E (G c8)))) (a6 B6))
lemma Sl:a9 tm 6:=b9 (X (O (G (E (G c8)))) (a6 Ce))
lemma Co:a9 pg 6:=b9 (X (N (E (E (G c8)))) (a6 Sl))
lemma Cp:a9 re 6:=b9 (X (O (E (E (G c8)))) (a6 Cg))
lemma rS:a3 kk Z 8 [63]:=d0 (c7 (F (E c6)) (I (E (I f2)))) (H (a6 Sk) (H (a6 K1) (H (a6 As) (H (a6 K5) (H (a6 T5) (H (a6 Bn) (H (a6 Co) (H (a6 Sl) (H (a6 Cp) (H (a6 S8) a4)))))))))) (E (I q8))
lemma rT:a3 kk Z 8 []:=d5 63 (N (E (I (G b7)))) rR (d4 (N (I (E (F b4)))) rS)
lemma Cq:a9 kk 8:=b9 (l9 rT)
lemma Sm:a9 zn 8:=b9 (X (N (F (F (E c8)))) (a6 T4))
lemma Cr:a9 xg 8:=b9 (X (O (F (F (E c8)))) (a6 Sm))
lemma rU:a3 lx ea 9 []:=d0 (c7 (G (G c6)) (G (E (I f2)))) (H Qs a4) (F (G q8))
lemma Cs:a9 79059 5:=b9 (X (N (I (F (E c8)))) (a6 x4))
lemma T6:a9 sq 4:=b9 (X (O (I (F (E c8)))) (a6 Q8))
lemma Sn:a9 ad6 4:=b9 (X (N (G (F (E c8)))) (a6 T6))
lemma So:a9 uq 3:=k4 (N (F (F j5))) a4 (I (G q8))
lemma T7:a9 vj 3:=b9 (X (O (G (F (E c8)))) (a6 So))
lemma y3:a9 rd 3:=b9 (X (N (E (F (E c8)))) (a6 T1))
lemma T8:a9 vk 3:=b9 (X (O (E (F (E c8)))) (a6 y3))
lemma Sp:a9 wz 7:=k4 (O (F (F j5))) (H L2 (H S8 (H At (H Sn (H T7 (H T8 a4)))))) (G (G q8))
lemma Sq:a9 7722845 7:=b9 (X (N (F (I (E c8)))) (a6 Sp))
lemma rV:a3 lx dm 9 [fp]:=d0 (c7 (G (G c6)) (E (E (I f2)))) (H Dp (H (a8 4031 L2) (H (a8 4031 r0) (H (a8 4031 Cs) (H (a8 4031 x4) (H (a8 4031 Sq) a4)))))) (E (G q8))
lemma rW:a3 lx dm 9 []:=d5 fp (N (F (F (F b7)))) rU (d4 (N (G (G (E b4)))) rV)
lemma rX:Y lx dm 9:=l9 rW
lemma rY:Y ot dl 9:=X (O (F (I (E c8)))) rX
lemma Sr:a9 af7 5:=b9 (X (N (I (I (E c8)))) (a6 C8))
lemma Ct:a9 pt 5:=b9 (X (O (I (I (E c8)))) (a6 C6))
lemma rZ:Y ot dm 9:=d9 (N (I (F j5))) (H Qx (H (a8 4031 Sr) (H (a8 4031 Ct) (H (a8 4031 F9) (H (a8 4031 r0) (H (a8 4031 S8) (H T3 a4))))))) (F (E q8))
lemma sA:Y lx dl 9:=X (N (G (I (E c8)))) rZ
lemma Ss:a9 tr 5:=b9 (X (O (G (I (E c8)))) (a6 x4))
lemma Su:a9 sc 6:=b9 (X (N (E (I (E c8)))) (a6 D0))
lemma sB:a9 872418612 4:=b9 (X (O (E (I (E c8)))) (a6 Q9))
lemma Sv:a9 wx 7:=k4 (O (I (F j5))) (H Co (H Su (H sB (H Q9 a4)))) (I (E q8))
lemma T9:a9 vs 7:=b9 (X (N (F (G (E c8)))) (a6 Sv))
lemma Sw:a9 29120 3:=b9 (X (O (F (G (E c8)))) (a6 Vp))
lemma sC:a9 ab6 4:=k4 (N (G (F j5))) (H Sw a4) (G (E q8))
lemma sD:a9 352322901 4:=b9 (X (N (I (G (E c8)))) (a6 sC))
lemma Sx:a9 li 9:=k4 (O (G (F j5))) (H G0 (H Ss (H Cs (H r0 (H Co (H T9 (H Sw (H sD a4)))))))) (E (E q8))
lemma sE:Y rc dl 4:=X (O (I (G (E c8)))) C7
lemma sF:a3 gk dl 11 [63,fp]:=d0 (c7 (O (E (G c6))) (F (F (G f2)))) (H Ax (H (a8 4087 T4) (H (a8 4087 Cq) (H (a8 4087 Cr) (H rY (H sA (H (a8 4087 Sx) (H Si (H sE (H (a8 4087 F9) a4)))))))))) (F (F q9))
lemma sG:Y vn dq 9:=X (N (G (G (E c8)))) Ax
lemma sH:a3 gk dq 11 [63,fp,fq]:=d0 (c7 (O (E (G c6))) (I (F (G f2)))) (H sG (H R1 a4)) (I (F q9))
lemma sI:Y gx dv 9:=X (O (G (G (E c8)))) Bs
lemma sJ:a3 gk dv 11 [63,4032,fp,fq]:=d0 (c7 (O (E (G c6))) (G (F (G f2)))) (H sI a4) (G (F q9))
lemma sK:Y lg dx 9:=X (N (E (G (E c8)))) R1
lemma sL:a3 gk dx 11 [63,4032,fp,fq,fm]:=d0 (c7 (O (E (G c6))) (E (F (G f2)))) (H sK a4) (E (F q9))
lemma sM:a3 gk dm 11 [63,4032,fp,fq,fl,fm]:=d0 (c7 (O (E (G c6))) (F (I (G f2)))) (H Bs a4) (F (I q9))
lemma sN:a3 gk dp 11 [63,4032,fp,fq,fr,fl,fm]:=d0 (c7 (O (E (G c6))) (I (I (G f2)))) (H Aw a4) (I (I q9))
lemma sO:a3 gk dn 11 [63,4032,fp,fq,fr,fl,fm,fj]:=d0 (c7 (O (E (G c6))) (G (I (G f2)))) (H G9 a4) (G (I q9))
lemma sP:a9 108186 5:=b9 (X (O (E (G (E c8)))) (a6 C6))
lemma Cu:a9 gx 8:=k4 (c7 (I (F c6)) (E (I (G f2)))) (H Sr (H Pf (H Ct (H sP (H J9 (H Cs (H Av (H Au a4)))))))) (E (I q9))
lemma Cv:a9 lg 8:=b9 (X (N (F (E (E c8)))) (a6 Cu))
lemma sQ:Y tm du 7:=X (O (F (E (E c8)))) Rx
lemma sR:a3 gk du 11 [63,4032,fp,fq,fr,fs,fl,fm,fj]:=d0 (c7 (O (E (G c6))) (F (G (G f2)))) (H (a8 4079 Cv) (H (a8 4079 Cu) (H (a8 4079 G0) (H (a8 4079 Ss) (H (a8 4079 Sk) (H Bd (H sQ a4))))))) (F (G q9))
lemma sS:a9 vn 8:=b9 (X (N (I (E (E c8)))) (a6 Cv))
lemma Cw:a9 xh 6:=b9 (X (O (I (E (E c8)))) (a6 D0))
lemma sT:a9 511180830 6:=b9 (X (N (G (E (E c8)))) (a6 Re))
lemma Cx:a9 uj 7:=b9 (X (O (G (E (E c8)))) (a6 Sq))
lemma sU:a9 255591375 7:=b9 (X (N (E (E (E c8)))) (a6 Cx))
lemma sV:a9 318768339 4:=b9 (X (O (E (E (E c8)))) (a6 Pi))
lemma Sy:a9 xf 9:=k4 (N (E (F j5))) (H Cq (H L2 (H Cw (H Sj (H Ck (H D0 (H sT (H sU (H sV (H T9 a4)))))))))) (I (G q9))
set_option maxHeartbeats 0 in
lemma eJ:a5 gk nl ni fv ac4 ac3 11 [63,4032,fp,fq,fk,fr,fs,fl,fm,fj] Ma Z=AB:=by decide +kernel
lemma sW:a3 gk Z 11 [63,4032,fp,fq,fk,fr,fs,fl,fm,fj]:=d0 (c7 (O (E (G c6))) (I (G (G f2)))) (H (a6 Cv) (H (a6 T4) (H (a6 sS) (H (a6 Cu) (H (a6 Cq) (H (a6 Cr) (H (a6 G0) (H (a6 Sy) (H (a6 As) (H (a6 K5) (H (a6 K1) (H (a6 Bi) (H (a6 L2) (H (a6 T5) (H (a6 Sc) (H (a6 Bn) a4)))))))))))))))) eJ
lemma sX:a3 gk Z 11 [63,4032,fp,fq,fr,fs,fl,fm,fj]:=d5 fk (N (F (G (G b7)))) sR (d4 (N (F (F (F c4)))) sW)
lemma sY:a3 gk Z 11 [63,4032,fp,fq,fr,fl,fm,fj]:=d5 fs (O (E (E (I c8)))) sO (d4 (O (F (F (F c4)))) sX)
lemma sZ:a3 gk Z 11 [63,4032,fp,fq,fr,fl,fm]:=d5 fj (N (E (G (G b7)))) sN (d4 (N (I (F (F c4)))) sY)
lemma tA:a3 gk Z 11 [63,4032,fp,fq,fl,fm]:=d5 fr (N (I (G (G b7)))) sM (d4 (O (I (F (F c4)))) sZ)
lemma tB:a3 gk Z 11 [63,4032,fp,fq,fm]:=d5 fl (O (I (F (G c8)))) sL (d4 (N (G (F (F c4)))) tA)
lemma tC:a3 gk Z 11 [63,4032,fp,fq]:=d5 fm (O (G (G (G b7)))) sJ (d4 (O (G (F (F c4)))) tB)
lemma tD:a3 gk Z 11 [63,fp,fq]:=d5 4032 (N (I (I (G b7)))) sH (d4 (N (E (F (F c4)))) tC)
lemma tE:a3 gk Z 11 [63,fp]:=d5 fq (N (I (E (I c8)))) sF (d4 (O (E (F (F c4)))) tD)
lemma tF:a3 gk Z 11 [63]:=d5 fp (N (G (E (I c8)))) rQ (d4 (N (F (I (F c4)))) tE)
lemma tG:a3 gk Z 11 []:=d5 63 (N (E (I (G b7)))) rP (d4 (N (I (E (F b4)))) tF)
lemma Sz:a9 gk 11:=b9 (l9 tG)
lemma tH:Y ku dp 9:=X (O (F (I (F c4)))) Cn
abbrev Ga:=m5 b6 ie Mb dp
abbrev dF:=C4 b6 ie ik fg gi
abbrev fE:List i0:=[⟨0,Nat.sub 0x249678a3924 (f7 Ga),Ga⟩]
lemma eK:fE.all (dF 14)=AB:=by decide +kernel
lemma tI:a3 b6 dp 14 dp:=H3 (c7 (N (I (E c6))) (G (G (G f2)))) (H (a8 3071 S7) (H (a8 3071 S6) (H (a8 3071 T2) (H (a8 3071 Sz) (H S4 (H Bu (H tH a4))))))) eK
lemma L4:Y ln ed 7:=X (N (I (I (F c4)))) v6
lemma tJ:Y 58254 eu 7:=X (O (I (I (F c4)))) L4
lemma tK:Y 3727374 eu 7:=X (N (G (I (F c4)))) L4
lemma tL:Y sy dv 6:=X (O (G (I (F c4)))) D1
lemma tM:Y 45771 eu 7:=X (N (E (I (F c4)))) L4
lemma eL:a5 rf 1057096 2937479 jl jn 0x228e28a3 10 [] Mc eu=AB:=by decide +kernel
lemma tN:Y rf eu 10:=d9 (O (E (F j5))) (H (b8 (O (E (I (F c4)))) Vf) (H tJ (H tK (H (b8 (N (F (G (F c4)))) tL) (H tM a4))))) eL
lemma tO:a3 b6 eu 14 eu:=g9 g7 h7 (O (F (G (F c4)))) tN
lemma tP:a3 b6 eb 14 eb:=g9 g7 h7 (N (I (G (F c4)))) R3
lemma tQ:Y lh ej 7:=X (O (I (G (F c4)))) R2
lemma tR:Y iv ee 7:=X (N (G (G (F c4)))) Dj
lemma Ta:Y uw ee 8:=d9 (N (F (I j5))) (H tR a4) (G (G q9))
lemma tS:Y pn ej 8:=X (O (G (G (F c4)))) Ta
lemma tT:Y re ej 8:=X (N (E (G (F c4)))) Ta
lemma tU:Y kk ej 10:=d9 (c7 (F (E c6)) (E (G (G f2)))) (H tQ (H R2 (H tS (H tT a4)))) (E (G q9))
lemma tV:a3 b6 ej 14 ej:=g9 g7 h7 (O (E (G (F c4)))) tU
lemma tW:a3 b6 fb 14 fb:=g9 g7 h7 (N (F (E (F c4)))) (b8 (O (F (E (F c4)))) F7)
lemma tX:a3 b6 fc 14 fc:=g9 g7 h7 (N (I (E (F c4)))) (b8 (N (F (E (F b7)))) K8)
lemma tY:a3 b6 er 14 er:=g9 g7 h7 (O (I (E (F c4)))) (b8 (N (G (E (F c4)))) Cb)
lemma tZ:Y tg dv 8:=X (O (G (E (F c4)))) G5
lemma uA:Y rt dv 8:=X (N (E (E (F c4)))) Bk
lemma uB:Y 48330181485 dv 9:=X (O (E (E (F c4)))) Vi
lemma uC:Y vo dt 8:=X (N (F (F (I c4)))) G5
lemma uD:a3 gg dt 11 []:=d0 (c7 (O (I (E c6))) (F (E (G f2)))) (H Vn (H uC a4)) (F (E q9))
lemma uE:a3 kc ew 10 []:=d0 (O (F (I j5))) (H R5 a4) (I (E q9))
lemma uF:Y ph du 9:=X (O (F (F (I c4)))) R8
lemma uG:a3 kc du 10 [fl]:=d0 (N (I (I j5))) (H uF a4) (G (E q9))
lemma uH:a3 kc du 10 []:=d5 fl (N (I (F (I c4)))) uE (d4 (N (G (F (G c8)))) uG)
lemma Tb:Y kc du 10:=l9 uH
lemma uI:a3 gg du 11 [fp]:=d0 (c7 (O (I (E c6))) (I (E (G f2)))) (H Tb a4) (E (E q9))
lemma uJ:Y kz dq 9:=X (O (I (F (I c4)))) Bj
lemma uK:a3 gg dq 11 [fp,fk]:=d0 (c7 (O (I (E c6))) (G (E (G f2)))) (H uJ (H R8 a4)) (F (F p7))
lemma uL:Y kc ds 10:=X (N (G (F (I c4)))) Tb
lemma uM:a3 gg ds 11 [4032,fp,fk]:=d0 (c7 (O (I (E c6))) (E (E (G f2)))) (H uL a4) (I (F p7))
lemma uN:a3 gg dl 11 [4032,fp,fk,fh]:=d0 (c7 (O (I (E c6))) (F (F (E f2)))) (H F3 (H Bj a4)) (G (F p7))
lemma Tc:Y yy dr 4:=X (O (G (F (I c4)))) u0
lemma uO:a9 44722028585 6:=b9 (X (N (E (F (I c4)))) (a6 L3))
lemma uQ:Y rk dl 6:=d9 (O (I (I j5))) (H (a8 4087 T7) (H (a8 4087 So) (H (a8 4087 T6) a4))) (E (F p7))
lemma Td:Y ad5 dr 6:=X (O (E (F (I c4)))) uQ
lemma Te:Y um dr 8:=d9 (N (G (I j5))) (H Tc (H (a8 2047 Bm) (H (a8 2047 Pt) (H (a8 2047 uO) (H Td (H (a8 2047 Sn) (H (a8 2047 T8) a4))))))) (F (I p7))
lemma uR:Y 16361779200 dv 8:=X (N (F (I (I c4)))) Te
lemma uS:a9 nf 9:=b9 (X (O (F (I (I c4)))) (a6 Sx))
lemma Cy:a9 px 6:=b9 (X (N (I (I (I c4)))) (a6 Cw))
lemma Tf:Y yu dq 4:=X (O (I (I (I c4)))) M4
lemma uT:a3 gb dq 8 []:=d0 (c7 (N (E (F c6))) (I (F (E f2)))) (H Rk (H (a8 4093 Cy) (H (a8 4093 L3) (H Tf (H Rl (H M2 a4)))))) (I (I p7))
lemma uU:a3 gb du 8 [4032]:=d0 (c7 (N (E (F c6))) (G (F (E f2)))) (H Pn a4) (G (I p7))
lemma uV:a3 gb ds 8 [4032,fk]:=d0 (c7 (N (E (F c6))) (E (F (E f2)))) (H Ro a4) (E (I p7))
lemma uW:a3 gb dl 8 [4032,fk,fh]:=d0 (c7 (N (E (F c6))) (F (I (E f2)))) (H Bk a4) (F (G p7))
lemma uX:a3 gb Z 8 [4032,fq,fk,fh]:=d0 (c7 (N (E (F c6))) (I (I (E f2)))) (H (a6 L3) (H (a6 Cy) (H (a6 T6) (H (a6 v8) (H (a6 Rq) a4))))) (I (G p7))
lemma uY:a3 gb Z 8 [4032,fk,fh]:=d5 fq (N (I (E (I c8)))) uW (d4 (N (I (F (E b3)))) uX)
lemma uZ:a3 gb Z 8 [4032,fk]:=d5 fh (N (G (I (G b7)))) uV (d4 (N (G (F (E b3)))) uY)
lemma vA:a3 gb Z 8 [4032]:=d5 fk (N (F (G (G b7)))) uU (d4 (N (G (I (I c4)))) uZ)
lemma vB:a3 gb Z 8 []:=d5 4032 (N (I (I (G b7)))) uT (d4 (O (G (I (I c4)))) vA)
lemma Cz:a9 gb 8:=b9 (l9 vB)
lemma Da:a9 ph 8:=b9 (X (N (E (I (I c4)))) (a6 Cz))
lemma Tg:a9 gz 8:=b9 (X (O (E (I (I c4)))) (a6 Da))
lemma Db:a9 kz 8:=b9 (X (N (F (G (I c4)))) (a6 Tg))
lemma Th:a9 3461952 3:=b9 (X (O (F (G (I c4)))) (a6 y3))
lemma vC:a9 af2 4:=k4 (O (G (I j5))) (H Th a4) (G (G p7))
lemma vD:Y tf dv 4:=X (N (I (G (I c4)))) u0
lemma vE:Y 469763840 dv 4:=X (O (I (G (I c4)))) z7
set_option maxHeartbeats 0 in
lemma eM:a5 gg lf km gf fo 0x9a69a59668a2862 11 [4032,fp,fq,fk,fh] Mu dv=AB:=by decide +kernel
lemma vF:a3 gg dv 11 [4032,fp,fq,fk,fh]:=d0 (c7 (O (I (E c6))) (G (I (E f2)))) (H uR (H (a8 3583 uS) (H (a8 3583 Da) (H (a8 3583 Db) (H (a8 3583 vC) (H (a8 3583 Cj) (H (a8 3583 x4) (H vD (H Bc (H vE a4)))))))))) eM
lemma vG:Y kz dx 9:=X (N (G (G (I c4)))) S1
lemma vH:a3 gg dx 11 [4032,fp,fq,fk,fh,fm]:=d0 (c7 (O (I (E c6))) (E (I (E f2)))) (H vG a4) (E (G p7))
lemma vI:a3 gg dp 11 [4032,fp,fq,fk,fh,fl,fm]:=d0 (c7 (O (I (E c6))) (F (G (E f2)))) (H Bu a4) (F (E p7))
lemma vJ:a3 gg dm 11 [4032,fp,fq,fk,fh,fl,fm,fj]:=d0 (c7 (O (I (E c6))) (I (G (E f2)))) (H S1 a4) (I (E p7))
lemma vK:Y tp dn 8:=X (O (G (G (I c4)))) G8
lemma vL:a3 gg dn 11 [4032,fp,fq,fk,fh,fr,fl,fm,fj]:=d0 (c7 (O (I (E c6))) (G (G (E f2)))) (H vK a4) (G (E p7))
lemma vM:a9 iy 8:=b9 (X (N (E (G (I c4)))) (a6 Tg))
lemma vN:a9 31632654336 6:=b9 (X (O (E (G (I c4)))) (a6 Cp))
set_option maxHeartbeats 0 in
lemma eN:a5 gg lf km gf fo 0x9259658a28a28a3 11 [4032,fp,fq,fk,fh,fr,fs,fl,fm,fj] Mz Z=AB:=by decide +kernel
lemma vO:a3 gg Z 11 [4032,fp,fq,fk,fh,fr,fs,fl,fm,fj]:=d0 (c7 (O (I (E c6))) (E (G (E f2)))) (H (a6 z4) (H (a6 Db) (H (a6 vM) (H (a6 Cr) (H (a6 Sm) (H (a6 Da) (H (a6 J9) (H (a6 F4) (H (a6 F9) (H (a6 vN) a4)))))))))) eN
lemma vQ:a3 gg Z 11 [4032,fp,fq,fk,fh,fr,fl,fm,fj]:=d5 fs (O (E (E (I c8)))) vL (d4 (N (F (E (I c4)))) vO)
lemma vR:a3 gg Z 11 [4032,fp,fq,fk,fh,fl,fm,fj]:=d5 fr (N (I (G (G b7)))) vJ (d4 (O (F (E (I c4)))) vQ)
lemma vS:a3 gg Z 11 [4032,fp,fq,fk,fh,fl,fm]:=d5 fj (N (E (G (G b7)))) vI (d4 (N (I (E (I c4)))) vR)
lemma vT:a3 gg Z 11 [4032,fp,fq,fk,fh,fm]:=d5 fl (O (I (F (G c8)))) vH (d4 (O (I (E (I c4)))) vS)
lemma vU:a3 gg Z 11 [4032,fp,fq,fk,fh]:=d5 fm (O (G (G (G b7)))) vF (d4 (N (G (E (I c4)))) vT)
lemma vV:a3 gg Z 11 [4032,fp,fk,fh]:=d5 fq (N (I (E (I c8)))) uN (d4 (O (G (E (I c4)))) vU)
lemma vW:a3 gg Z 11 [4032,fp,fk]:=d5 fh (N (G (I (G b7)))) uM (d4 (N (E (E (I c4)))) vV)
lemma vX:a3 gg Z 11 [fp,fk]:=d5 4032 (N (I (I (G b7)))) uK (d4 (O (E (E (I c4)))) vW)
lemma vY:a3 gg Z 11 [fp]:=d5 fk (N (F (G (G b7)))) uI (d4 (N (G (I (F b7)))) vX)
lemma vZ:a3 gg Z 11 []:=d5 fp (N (G (E (I c8)))) uD (d4 (N (G (G (E b4)))) vY)
lemma Ti:a9 gg 11:=b9 (l9 vZ)
lemma wA:Y rj dv 6:=X (N (F (F (G c4)))) G6
abbrev Gb:=m5 b6 ie Na dv
abbrev dG:=C4 b6 ie ik fg fo
abbrev fF:List i0:=[⟨0,Nat.sub 0x9278a4924924965 (f7 Gb),Gb⟩]
lemma eO:fF.all (dG 14)=AB:=by decide +kernel
lemma wB:a3 b6 dv 14 dv:=H3 (c7 (N (I (E c6))) (F (E (E f2)))) (H tZ (H uA (H Sf (H (a8 3583 K9) (H (a8 3583 S6) (H Bt (H uB (H (a8 3583 Ti) (H wA (H (a8 3583 S7) a4)))))))))) eO
lemma wC:a3 b6 fa 14 fa:=g9 g7 h7 (O (F (F (G c4)))) (b8 (N (I (F (G c4)))) H0)
lemma wD:a3 b6 ew 14 ew:=g9 g7 h7 (O (I (F (G c4)))) (b8 (N (F (F (G b3)))) Bw)
lemma Dc:Y jk dx 11:=X (N (G (F (G c4)))) K6
lemma wE:a3 b6 ez 14 ez:=g9 g7 h7 (O (G (F (G c4)))) (b8 (N (E (F (G c4)))) Dc)
lemma Tj:Y zm dx 11:=X (O (E (F (G c4)))) K6
lemma wF:a3 b6 ex 14 ex:=g9 g7 h7 (N (F (I (G c4)))) (b8 (O (F (I (G c4)))) Tj)
lemma wG:a3 b6 ep 14 ep:=g9 g7 h7 (N (I (I (G c4)))) (b8 (O (I (I (G c4)))) Dc)
lemma wH:a3 b6 en 14 en:=g9 g7 h7 (N (G (I (G c4)))) (b8 (O (G (I (G c4)))) Dc)
lemma wI:a3 b6 dx 14 dx:=g9 g7 h7 (N (E (I (G c4)))) Tj
lemma wJ:a3 b6 (B 3963) 14 (B 3963):=g9 g7 h7 (O (E (I (G c4)))) (b8 (N (F (G (G c4)))) G9)
lemma wK:a3 b6 (B 3951) 14 (B 3951):=g9 g7 h7 (O (F (G (G c4)))) (b8 (N (I (G (G c4)))) G9)
lemma wL:a9 lj 3:=b9 (X (O (I (G (G c4)))) (a6 Qi))
lemma wM:Y tk dz 5:=d9 (N (E (I j5))) (H (a8 2039 wL) a4) (E (E p7))
lemma Tk:Y sd ed 5:=X (N (G (G (G c4)))) wM
set_option maxHeartbeats 0 in
lemma eP:a5 kp vy ad3 gn 32 34 8 [] Nc ed=AB:=by decide +kernel
lemma Tl:Y kp ed 8:=d9 (O (E (I j5))) (H Tk a4) eP
lemma wN:Y kp es 8:=X (O (G (G (G c4)))) Tl
lemma wO:Y og dw 4:=X (N (E (G (G c4)))) s1
lemma wP:a9 44023414825 3:=b9 (X (O (E (G (G c4)))) (a6 Ds))
lemma wQ:Y 60129542200 dr 4:=X (N (F (E (G c4)))) Vk
lemma Tm:Y fx es 10:=d9 (c7 (G (I c6)) (I (E (E f2)))) (H wN (H (b8 (N (F (I (F b4)))) Rc) (H (b8 (O (E (F (F b4)))) Bv) (H (b8 (O (E (F (F b4)))) Rg) (H (b8 (O (E (F (F b4)))) Vu) (H (b8 (O (E (F (F b4)))) wO) (H (a8 2046 Qu) (H (a8 2046 wP) (H (b8 (N (F (I (F b4)))) wQ) (H (a8 2046 Bm) a4)))))))))) (F (F p8))
lemma wR:Y oh fe 10:=X (O (F (E (G c4)))) Tm
lemma wS:a3 b6 fe 14 fe:=g9 g7 h7 (N (I (E (G c4)))) wR
lemma wT:a3 b6 et 14 et:=g9 g7 h7 (O (I (E (G c4)))) (b8 (N (I (I (F b4)))) F7)
lemma wU:Y 53435436145 dy 8:=X (N (G (E (G c4)))) M1
lemma wV:Y lp dy 8:=X (O (G (E (G c4)))) M1
lemma wW:Y pd dy 11:=d9 (N (F (G j5))) (H R6 (H wU (H (b8 (O (F (G (F b4)))) Cn) (H wV a4)))) (I (F p8))
lemma wX:Y 25087968727 ff 11:=X (N (E (E (G c4)))) wW
lemma wY:a3 b6 ff 14 ff:=g9 g7 h7 (O (E (E (G c4)))) wX
lemma wZ:a3 b6 eo 14 eo:=g9 g7 h7 (N (F (F (E c4)))) (b8 (O (F (F (E c4)))) G9)
lemma xA:a3 b6 dn 14 dn:=g9 g7 h7 (N (I (F (E c4)))) G9
lemma Tn:a9 zf 5:=b9 (X (O (I (F (E c4)))) (a6 C8))
lemma To:a9 lr 5:=b9 (X (N (G (F (E c4)))) (a6 v8))
lemma Tp:a9 yn 5:=b9 (X (O (G (F (E c4)))) (a6 C8))
set_option maxHeartbeats 0 in
lemma eQ:a5 ya 36511424536 25781043234 gj jn 0x238a38e2 9 [] Ng eg=AB:=by decide +kernel
lemma xB:Y ya eg 9:=d9 (O (F (G j5))) (H (b8 (N (E (F (E c4)))) V4) (H (a8 2043 Tn) (H (a8 2043 To) (H (b8 (O (E (F (E c4)))) M0) (H (a8 2043 Tp) a4))))) eQ
lemma xC:Y 62277267130 eg 9:=X (N (F (I (E c4)))) xB
lemma xD:Y 184595147 dt 8:=X (O (F (I (E c4)))) F3
lemma U0:a9 sp 8:=b9 (X (N (I (I (E c4)))) (a6 Cm))
lemma Tq:a9 rj 5:=b9 (X (O (I (I (E c4)))) (a6 C8))
lemma Dd:Y uo dt 6:=X (N (G (I (E c4)))) Td
lemma U1:Y sr dt 6:=X (O (G (I (E c4)))) Dd
lemma xE:Y ze dt 8:=d9 (N (I (G j5))) (H (a8 4091 Tq) (H Dn (H U1 a4))) (G (F p8))
lemma xF:Y 3993615 dl 6:=X (N (E (I (E c4)))) Sd
lemma Tr:Y 178923 dt 6:=X (O (E (I (E c4)))) xF
set_option maxHeartbeats 0 in
lemma eR:a5 zd 37731967048 9160530595 gr gi 0x248e3921861 10 [] Ni dt=AB:=by decide +kernel
lemma xG:Y zd dt 10:=d9 (O (I (G j5))) (H xD (H (a8 4091 U0) (H xE (H (a8 4091 Tn) (H Tr (H U1 (H (a8 4091 Tq) a4))))))) eR
lemma U2:Y lq dt 10:=X (N (F (G (E c4)))) xG
lemma Ts:Y yw dt 10:=X (O (F (G (E c4)))) U2
lemma xH:Y 58902405174 dt 10:=X (N (I (G (E c4)))) Ts
lemma xI:Y 58888252854 dt 10:=X (O (I (G (E c4)))) U2
lemma xJ:Y rh dz 8:=d9 (N (G (G j5))) (H v6 a4) (E (F p8))
lemma xK:Y sk ec 8:=X (N (G (G (E c4)))) xJ
lemma xL:a3 ib ec 11 []:=d0 (c7 (G (E c6)) (G (E (E f2)))) (H xK a4) (F (I p8))
lemma xM:Y yi dy 9:=d9 (O (G (G j5))) (H R6 a4) (I (I p8))
lemma xN:a3 ib dy 11 [fk]:=d0 (c7 (G (E c6)) (E (E (E f2)))) (H xM a4) (G (I p8))
lemma xO:a3 ib ed 11 [fk,fh]:=d0 (c7 (G (E c6)) (F (F n0))) (H L4 a4) (E (I p8))
lemma L5:Y jr dr 4:=X (O (G (G (E c4)))) C7
lemma Tt:Y yf dr 4:=X (N (E (G (E c4)))) g3
lemma xP:Y sk dr 6:=X (O (E (G (E c4)))) T3
lemma xQ:a3 ll eg 8 []:=d0 (N (E (G j5))) (H (b8 (N (E (F (E c4)))) U7) (H (b8 (N (E (F (E c4)))) Dk) (H (b8 (N (E (F (E c4)))) L5) (H (b8 (N (E (F (E c4)))) Tt) (H (b8 (O (E (F (E c4)))) U1) (H (b8 (N (E (F (E c4)))) xP) a4)))))) (F (G p8))
lemma xR:a3 ll dr 8 [fp]:=d0 (O (E (G j5))) (H U7 (H Dk (H L5 (H Tt a4)))) (I (G p8))
lemma xS:a3 ll dr 8 []:=d5 fp (N (F (E (E c4)))) xQ (d4 (N (G (G (E b4)))) xR)
lemma Tu:Y ll dr 8:=l9 xS
lemma De:Y uf dr 8:=X (O (F (E (E c4)))) Tu
lemma G1:a9 vh 3:=b9 (X (N (I (E (E c4)))) (a6 y3))
lemma Df:a9 xe 3:=b9 (X (O (I (E (E c4)))) (a6 y3))
lemma Tv:Y wy dr 6:=d9 (N (F (E j5))) (H (a8 2047 T7) (H (a8 2047 G1) a4)) (G (G p8))
lemma xT:Y 48330365760 dt 6:=X (N (G (E (E c4)))) Tv
set_option maxHeartbeats 0 in
lemma eS:a5 yx 39947600192 9137740288 fw gy 0x8a28a58a5 9 [] Nr eg=AB:=by decide +kernel
lemma xU:Y yx eg 9:=d9 (O (F (E j5))) (H (a8 2043 G1) (H (b8 (O (E (F (E c4)))) Dd) (H (a8 2043 Df) (H (b8 (O (E (F (E c4)))) xT) (H (b8 (N (E (F (E c4)))) Tv) (H (b8 (O (E (F (E c4)))) U1) a4)))))) eS
lemma Tw:Y yj dt 6:=X (O (G (E (E c4)))) Dd
lemma xV:a9 yo 7:=k4 (N (I (E j5))) (H v8 (H Rv a4)) (E (G p8))
lemma Dg:a9 uk 7:=b9 (X (N (E (E (E c4)))) (a6 T9))
lemma xW:Y yh eg 9:=d9 (O (I (E j5))) (H (b8 (O (E (F (E c4)))) Tw) (H (a8 2043 xV) (H (a8 2043 Cx) (H (a8 2043 Dg) (H (a8 2043 G1) a4))))) (F (E p8))
lemma xX:a9 30064887552 3:=b9 (X (O (E (E (E c4)))) (a6 y3))
lemma xY:a9 6657600 3:=b9 (X (F (F (F e0))) (a6 y3))
lemma xZ:a9 30072225792 3:=b9 (X (I (F (F e0))) (a6 y3))
lemma yA:a9 47244823296 3:=b9 (X (G (F (F e0))) (a6 y3))
lemma yB:a9 13962104832 3:=b9 (X (E (F (F e0))) (a6 y3))
lemma yC:a9 xy 8:=k4 (N (G (E j5))) (H L3 (H Dg (H xX (H xY (H xZ (H yA (H Th (H yB a4)))))))) (I (E p8))
lemma Tx:a9 ac1 8:=b9 (X (F (I (F e0))) (a6 yC))
lemma Dh:Y ug dr 8:=X (I (I (F e0))) De
set_option maxHeartbeats 0 in
lemma eT:a5 ib rl ro fv ia 0x228a38e48618a2 11 [4032,fk,fh] Nv eg=AB:=by decide +kernel
lemma yD:a3 ib eg 11 [4032,fk,fh]:=d0 (c7 (G (E c6)) (I (F n0))) (H (b8 (N (E (F (E c4)))) De) (H (b8 (N (E (F (E c4)))) Tu) (H xU (H xW (H (b8 (O (E (F (E c4)))) Tw) (H (a8 2043 Dg) (H (a8 2043 Cx) (H (a8 2043 Tx) (H (b8 (N (E (F (E c4)))) Dh) a4))))))))) eT
lemma yE:a3 ib dz 11 [4032,fp,fk,fh]:=d0 (c7 (G (E c6)) (G (F n0))) (H v6 a4) (G (E p8))
lemma yF:a9 zj 4:=k4 (O (G (E j5))) (H G1 a4) (E (E p8))
set_option maxHeartbeats 0 in
lemma eU:a5 ib rl ro fv ia 0x279a49669a28a2 11 [4032,fp,fq,fk,fh] Ny dr=AB:=by decide +kernel
lemma yG:a3 ib dr 11 [4032,fp,fq,fk,fh]:=d0 (c7 (G (E c6)) (N (E (F n0)))) (H Dh (H De (H (a8 2047 Cz) (H Tc (H L5 (H (a8 2047 v8) (H (a8 2047 Cy) (H (a8 2047 yF) (H (a8 2047 Df) a4))))))))) eU
lemma yH:a3 ib dr 11 [4032,fp,fk,fh]:=d5 fq (O (G (G (F b4)))) yE (d4 (O (G (E (I c4)))) yG)
lemma yI:a3 ib dr 11 [4032,fk,fh]:=d5 fp (N (F (E (E c4)))) yD (d4 (G (I (F e0))) yH)
lemma yJ:a3 ib dr 11 [fk,fh]:=d5 4032 (N (E (I (F e0)))) xO (d4 (O (E (I (F e0)))) yI)
lemma yK:a3 ib dr 11 [fk]:=d5 fh (O (I (G (F b4)))) xN (d4 (N (I (F (I b7)))) yJ)
lemma yL:a3 ib dr 11 []:=d5 fk (O (E (G (F b4)))) xL (d4 (N (F (I (E b3)))) yK)
lemma Ty:Y ib dr 11:=l9 yL
lemma yM:Y rh dr 6:=X (F (G (F e0))) Tr
abbrev Gc:=m5 b6 ie Nz eg
abbrev dH:=C4 b6 ie ik fg fo
abbrev fG:List i0:=[⟨0,Nat.sub 0x8e79648a38e38a4 (f7 Gc),Gc⟩]
lemma eV:fG.all (dH 14)=AB:=by decide +kernel
lemma yN:a3 b6 eg 14 eg:=H3 (c7 (N (I (E c6))) (O (E (F n0)))) (H xC (H (b8 (O (E (F (E c4)))) H0) (H (b8 (O (E (F (E c4)))) Ts) (H (b8 (O (E (F (E c4)))) xH) (H (b8 (O (E (F (E c4)))) xI) (H (b8 (N (E (F (E c4)))) Ty) (H (b8 (O (E (F (E c4)))) Se) (H (b8 (N (E (F (E c4)))) Dh) (H (b8 (N (E (F (E c4)))) yM) (H (b8 (O (E (F (E c4)))) U2) a4)))))))))) eV
lemma yO:a3 b6 ec 14 ec:=g9 g7 h7 (I (G (F e0))) Pp
lemma yP:a3 b6 es 14 es:=g9 g7 h7 (G (G (F e0))) Tm
lemma yQ:a9 aa1 6:=k4 (N (E (E j5))) (H F4 (H B6 a4)) (F (F p9))
lemma yR:a9 kx 6:=b9 (X (E (G (F e0))) (a6 yQ))
set_option maxHeartbeats 0 in
lemma eW:a5 fx jz kd ga ig 0x9258e4961862 10 [] Ob ed=AB:=by decide +kernel
lemma Tz:Y fx ed 10:=d9 (c7 (G (I c6)) (F (I n0))) (H L4 (H Rt (H Tl (H (b8 (F (E (F e0))) L5) (H Tk (H (a8 2045 yR) (H (b8 (I (E (F e0))) Tf) (H (a8 2045 B5) a4)))))))) eW
lemma yS:a3 b6 ed 14 ed:=g9 g7 h7 (G (E (F e0))) Tz
lemma yT:a3 b6 dy 14 dy:=g9 g7 h7 (N (E (E (F e0)))) (b8 (O (F (G (F b4)))) K8)
lemma yU:Y gw dz 10:=X (O (E (E (F e0)))) Tz
lemma yV:a3 b6 dz 14 dz:=g9 g7 h7 (F (F (I e0))) yU
lemma Ua:a9 xz 9:=b9 (X (I (F (I e0))) (a6 S7))
lemma U3:a9 si 10:=b9 (X (G (F (I e0))) (a6 T2))
lemma yW:Y vc dn 8:=X (E (F (I e0))) G8
lemma yX:Y s3 dn 6:=X (F (I (I e0))) T3
lemma yY:Y 7190235 dn 9:=d9 (O (E (E j5))) (H yW (H Ve (H D1 (H Dl (H z6 (H yX a4)))))) (I (F p9))
lemma Ub:Y ym dl 9:=X (I (I (I e0))) yY
lemma yZ:Y lq dl 10:=d9 (N (F z5)) (H Ub a4) (G (F p9))
lemma zA:Y 55616683251 dw 10:=X (G (I (I e0))) yZ
lemma zB:a3 gu es 12 []:=d0 (c7 (N (E (E c6))) (N (I (I n0)))) (H (b8 (O (E (F (F b4)))) zA) a4) (E (F p9))
lemma zC:a3 gu eg 12 [63]:=d0 (c7 (N (E (E c6))) (O (I (I n0)))) (H (b8 (O (E (F (E c4)))) U2) a4) (F (I p9))
lemma Uc:Y sc du 7:=X (N (E (I (I e0)))) Ay
lemma U4:a9 oe 5:=b9 (X (O (E (I (I e0)))) (a6 B5))
set_option maxHeartbeats 0 in
lemma eX:a5 ic rm rr ga il 0x8e38e1 9 [] Og ec=AB:=by decide +kernel
lemma zD:Y ic ec 9:=d9 (c7 (O (E (E c6))) (G (I n0))) (H (b8 (N (I (F (F b3)))) Uc) (H (a8 2031 U4) (H (a8 2031 F6) (H (a8 2031 v8) a4)))) eX
lemma zE:Y pd ec 10:=d9 (O (F z5)) (H zD a4) (I (I p9))
lemma zF:a3 gu ec 12 [63,fp]:=d0 (c7 (N (E (E c6))) (N (E (I n0)))) (H zE a4) (G (I p9))
lemma zG:a3 gu dy 12 [63,fp,fk]:=d0 (c7 (N (E (E c6))) (O (E (I n0)))) (H R6 a4) (E (I p9))
lemma zH:Y ku dq 8:=X (F (G (I e0))) Cf
lemma zI:Y 14377014 dl 6:=X (I (G (I e0))) S9
lemma zJ:a9 11998593024 4:=b9 (X (G (G (I e0))) (a6 T6))
lemma zK:a9 tk 4:=b9 (X (N (E (G (I e0)))) (a6 zJ))
lemma Ud:Y wv dl 8:=d9 (N (I z5)) (H K0 (H Ci (H zI (H (a8 4087 zK) a4)))) (F (G p9))
lemma zL:Y 906194358 dq 8:=X (O (E (G (I e0)))) Ud
lemma zM:Y 869219520 dq 8:=X (F (E (I e0))) Ud
lemma zN:Y 10385856 dq 6:=X (I (E (I e0))) Ci
lemma zO:Y zg dq 7:=d9 (O (I z5)) (H zN a4) (I (G p9))
lemma Ue:Y yl dr 4:=X (G (E (I e0))) u0
lemma zP:a9 55834791220 6:=b9 (X (N (E (E (I e0)))) (a6 Ck))
lemma eY:a5 gu pf pv gh gi 0x259e49e38e3 12 [63,fp,fk,fh] Om ed=AB:=by decide +kernel
lemma zQ:a3 gu ed 12 [63,fp,fk,fh]:=d0 (c7 (N (E (E c6))) (F (G n0))) (H (b8 (I (E (F e0))) zH) (H (b8 (I (E (F e0))) zL) (H (b8 (I (E (F e0))) zM) (H (b8 (F (E (F e0))) L5) (H (b8 (I (E (F e0))) zO) (H (b8 (F (E (F e0))) Ue) (H (a8 2045 zP) a4))))))) eY
lemma zR:a3 gu dz 12 [63,4032,fp,fk,fh]:=d0 (c7 (N (E (E c6))) (I (G n0))) (H (b8 (O (E (E (I e0)))) Ub) a4) (G (G p9))
lemma zS:a3 ic du 8 []:=d0 (c7 (O (E (E c6))) (G (G n0))) (H Uc a4) (E (G p9))
lemma Uf:a9 yk 5:=b9 (X (F (F (G e0))) (a6 S3))
lemma zT:a3 ic dl 8 [fk]:=d0 (c7 (O (E (E c6))) (N (E (G n0)))) (H (a8 4087 Uf) (H (a8 4087 T0) (H (a8 4087 T5) (H G7 (H u4 (H Rf a4)))))) (F (E p9))
lemma zU:Y oe dw 6:=X (I (F (G e0))) D1
lemma zV:Y lp dw 7:=d9 (N (G z5)) (H zU a4) (I (E p9))
lemma zW:a3 ic dw 8 [fq,fk]:=d0 (c7 (O (E (E c6))) (O (E (G n0)))) (H Bv (H zV a4)) (G (E p9))
lemma zX:Y oi ds 6:=X (G (F (G e0))) x6
lemma zY:a3 ic ds 8 [63,fq,fk]:=d0 (c7 (O (E (E c6))) (F (E n0))) (H (a8 4063 U4) (H zX (H (a8 4063 F6) (H (a8 4063 v8) a4)))) (E (E p9))
lemma zZ:a9 57811402752 6:=b9 (X (E (F (G e0))) (a6 Cp))
lemma qa:a9 22548578325 3:=b9 (X (F (I (G e0))) (a6 H1))
lemma qb:a9 52613349425 3:=b9 (X (I (I (G e0))) (a6 Ds))
lemma qc:a3 ic Z 8 [63,fq,fk,fh]:=d0 (c7 (O (E (E c6))) (N (I (E n0)))) (H (a6 U4) (H (a6 Uf) (H (a6 F6) (H (a6 v8) (H (a6 T5) (H (a6 zZ) (H (a6 Su) (H (a6 qa) (H (a6 qb) (H (a6 T8) a4)))))))))) (F J6)
lemma qd:a3 ic Z 8 [63,fq,fk]:=d5 fh (N (G (I (G b7)))) zY (d4 (N (G (G (F b4)))) qc)
lemma qe:a3 ic Z 8 [fq,fk]:=d5 63 (N (E (I (G b7)))) zW (d4 (G (I (G e0))) qd)
lemma qf:a3 ic Z 8 [fk]:=d5 fq (N (I (E (I c8)))) zT (d4 (N (E (I (G e0)))) qe)
lemma qg:a3 ic Z 8 []:=d5 fk (N (F (G (G b7)))) zS (d4 (N (F (I (E b3)))) qf)
lemma Ug:a9 ic 8:=b9 (l9 qg)
lemma Uh:a9 yg 8:=b9 (X (O (E (I (G e0)))) (a6 Cm))
lemma qh:a9 54774414528 8:=b9 (X (F (G (G e0))) (a6 U0))
lemma qi:a9 903306613 8:=b9 (X (I (G (G e0))) (a6 Tx))
lemma qj:a9 zk 4:=k4 (O (G z5)) (H y3 a4) (I J6)
lemma qk:a9 vv 5:=b9 (X (G (G (G e0))) (a6 C6))
lemma ql:a9 688036416 3:=b9 (X (E (G (G e0))) (a6 Ru))
lemma qm:a9 ad7 6:=k4 (N (E z5)) (H r0 a4) (G J6)
lemma qn:a9 ad4 8:=k4 (N (O (E z5))) (H Bi (H qk (H Df (H G1 (H r0 (H F9 (H Ct (H T7 (H ql (H qm a4)))))))))) (N (E J6))
lemma qo:a9 14646775 8:=b9 (X (F (E (G e0))) (a6 qn))
set_option maxHeartbeats 0 in
lemma eZ:a5 gu pf pv gh ag0 af9 12 [63,4032,fp,fq,fk,fh] Oy dr=AB:=by decide +kernel
lemma qp:a3 gu dr 12 [63,4032,fp,fq,fk,fh]:=d0 (c7 (N (E (E c6))) (O (I (E n0)))) (H (a8 2047 Ug) (H (a8 2047 Uh) (H (a8 2047 qh) (H (a8 2047 U4) (H (a8 2047 v8) (H (a8 2047 qi) (H (a8 2047 r0) (H (a8 2047 qj) (H (a8 2047 T8) (H (a8 2047 qo) (H (a8 2047 Sv) (H Ue (H (a8 2047 Cg) (H (a8 2047 G1) a4)))))))))))))) eZ
lemma qq:a3 gu dr 12 [63,4032,fp,fk,fh]:=d5 fq (O (G (G (F b4)))) zR (d4 (I (E (G e0))) qp)
lemma qr:a3 gu dr 12 [63,fp,fk,fh]:=d5 4032 (N (E (I (F e0)))) zQ (d4 (G (E (G e0))) qq)
lemma qs:a3 gu dr 12 [63,fp,fk]:=d5 fh (O (I (G (F b4)))) zG (d4 (N (E (E (G e0)))) qr)
lemma qt:a3 gu dr 12 [63,fp]:=d5 fk (O (E (G (F b4)))) zF (d4 (O (E (E (G e0)))) qs)
lemma qu:a3 gu dr 12 [63]:=d5 fp (N (F (E (E c4)))) zC (d4 (N (F (I (F c4)))) qt)
lemma qv:a3 gu dr 12 []:=d5 63 (O (F (E (F b4)))) zB (d4 (N (I (E (F b4)))) qu)
lemma qw:Y gu dr 12:=l9 qv
lemma qx:a9 1039404925 9:=b9 (X (F (F (E e0))) (a6 Sy))
def Al:List J:=[⟨63,wi,nx,wj,nv,ny,0x1000000,0,0x1000000,0x41041040041041⟩,⟨4032,tx,nr,ty,nq,nt,0x1041000000040,0,0x1041000000040,0x40000041041001⟩,⟨0x3f000,ti,mz,tj,my,nd,0x41040000041041,0,0x41040000041041,0x1041000000⟩,⟨0xfc0000,ru,mq,rv,mo,mr,0x1000001001,0,0x1000001001,0x41040041040040⟩,⟨0x3f000000,ox,me,oy,md,mf,0x40000,0,0x40000,0x41041041001041⟩,⟨0xfc0000000,ma,pb,mb,lz,pc,0x40000000000000,0,0x40000000000000,0x1041041041041⟩,⟨0x41041041,ov,mw,ow,mv,mx,65,0,65,0x41041041041000⟩,⟨0x82082082,oq,ml,os,mj,mm,0x41040001041041,0,0x41040001041041,0x1040000000⟩,⟨0x104104104,nz,nn,oa,nm,np,0x1000001000,0,0x1000001000,0x41040041040041⟩,⟨0x208208208,oz,mt,pa,ms,mu,0x40040000000,0,0x40040000000,0x41001001041041⟩,⟨0x410410410,rx,mh,ry,mg,mi,0x1001000000000,0,0x1001000000000,0x40040041041041⟩]
set_option maxHeartbeats 0 in
lemma cZ:Al=m5 b6 ie Oz dr:=by decide +kernel
abbrev dI:=C4 b6 ie ik fg fo
abbrev An:List i0:=[⟨0,Nat.sub 0x9259658628e4924 (f7 Al),Al⟩]
abbrev i5:=An.flatMap (fun s=>n3 b6 fg fo 13 (AB,s))
abbrev n4:=Ae b6 ie ik fg fo 13
abbrev k6:=Ae b6 ie ik fg fo 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:(i5.take 1).all (n4)=AB:=by decide +kernel
abbrev P9:=((i5.drop 1).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:(P9.take 6).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:((P9.drop 6).take 8).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:(P9.drop 14).all (k6)=AB:=by decide +kernel
lemma aO:P9.all (k6)=AB:=x7 Zp (l4 Zq Zr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:((i5.drop 1).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 1).take 1) (by decide +kernel) aO
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:((i5.drop 2).take 1).all (n4)=AB:=by decide +kernel
abbrev Q0:=((i5.drop 3).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:(Q0.take 7).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zt:((Q0.drop 7).take 9).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:(Q0.drop 16).all (k6)=AB:=by decide +kernel
lemma aP:Q0.all (k6)=AB:=x7 Zs (l4 Zt Zu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:((i5.drop 3).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 3).take 1) (by decide +kernel) aP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:((i5.drop 4).take 2).all (n4)=AB:=by decide +kernel
abbrev Z7:=((i5.drop 6).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zv:(Z7.take 8).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zw:(Z7.drop 8).all (k6)=AB:=by decide +kernel
lemma aQ:Z7.all (k6)=AB:=x7 Zv Zw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:((i5.drop 6).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 6).take 1) (by decide +kernel) aQ
abbrev Z8:=((i5.drop 7).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:(Z8.take 21).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:(Z8.drop 21).all (k6)=AB:=by decide +kernel
lemma aR:Z8.all (k6)=AB:=x7 Zx Zy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:((i5.drop 7).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 7).take 1) (by decide +kernel) aR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:((i5.drop 8).take 2).all (n4)=AB:=by decide +kernel
abbrev Z9:=((i5.drop 10).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:(Z9.take 7).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:(Z9.drop 7).all (k6)=AB:=by decide +kernel
lemma aS:Z9.all (k6)=AB:=x7 Zz aA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:((i5.drop 10).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 10).take 1) (by decide +kernel) aS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:((i5.drop 11).take 1).all (n4)=AB:=by decide +kernel
abbrev Y9:=((i5.drop 12).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:(Y9.take 19).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:(Y9.drop 19).all (k6)=AB:=by decide +kernel
lemma Zl:Y9.all (k6)=AB:=x7 Yv Yw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:((i5.drop 12).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 12).take 1) (by decide +kernel) Zl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:((i5.drop 13).take 3).all (n4)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:((i5.drop 16).take 1).all (n4)=AB:=by decide +kernel
abbrev Z0:=((i5.drop 17).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:(Z0.take 16).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:(Z0.drop 16).all (k6)=AB:=by decide +kernel
lemma Zm:Z0.all (k6)=AB:=x7 Yx Yy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:((i5.drop 17).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 17).take 1) (by decide +kernel) Zm
abbrev Z1:=((i5.drop 18).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:(Z1.take 9).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:(Z1.drop 9).all (k6)=AB:=by decide +kernel
lemma Zn:Z1.all (k6)=AB:=x7 Yz Za
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bS:((i5.drop 18).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 18).take 1) (by decide +kernel) Zn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:((i5.drop 19).take 2).all (n4)=AB:=by decide +kernel
abbrev Z2:=((i5.drop 21).take 1).flatMap (n3 b6 fg fo 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:(Z2.take 7).all (k6)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zc:(Z2.drop 7).all (k6)=AB:=by decide +kernel
lemma Zo:Z2.all (k6)=AB:=x7 Zb Zc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:((i5.drop 21).take 1).all (n4)=AB:=x8 b6 ie ik fg fo 10 ((i5.drop 21).take 1) (by decide +kernel) Zo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:((i5.drop 22).take 10).all (n4)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:((i5.drop 32).take 3).all (n4)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:(i5.drop 35).all (n4)=AB:=by decide +kernel
lemma dD:i5.all (n4)=AB:=x7 cC (l4 cD (l4 cE (l4 cF (l4 cG (l4 cH (l4 cI (l4 cJ (l4 cK (l4 cL (l4 bN (l4 bO (l4 bP (l4 bQ (l4 bS (l4 bT (l4 bU (l4 bV (l4 bW bX))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:An.all (dI 14)=AB:=Ei b6 ie ik fg fo 11 An (by decide +kernel) dD
lemma qy:a3 b6 dr 14 dr:=Dz cZ (c7 (N (I (E c6))) (G (E n0))) (H (a8 2047 Ua) (H (a8 2047 K9) (H Rd (H (a8 2047 U3) (H Ty (H qw (H (a8 2047 U0) (H (a8 2047 Ug) (H Te (H (a8 2047 qx) a4)))))))))) fB
lemma qz:a3 b6 ea 14 ea:=g9 g7 h7 (I (F (E e0))) (b8 (N (I (G (F b3)))) H0)
lemma q10:a3 b6 ev 14 ev:=g9 g7 h7 (G (F (E e0))) Qd
lemma q11:a3 b6 el 14 el:=g9 g7 h7 (E (F (E e0))) (b8 (O (E (G (I b3)))) K6)
lemma q12:a3 b6 ef 14 ef:=g9 g7 h7 (F (I (E e0))) Qk
lemma q13:a3 b6 eh 14 eh:=g9 g7 h7 (I (I (E e0))) (b8 (O (F (E (G b3)))) K8)
lemma q14:Y po em 10:=X (G (I (E e0))) Pu
lemma q15:a3 b6 em 14 em:=g9 g7 h7 (N (E (I (E e0)))) q14
lemma q16:a3 b6 dm 14 dm:=g9 g7 h7 (O (E (I (E e0)))) K6
lemma q17:a3 b6 dt 14 dt:=g9 g7 h7 (F (G (E e0))) H0
lemma q18:a3 b6 du 14 du:=g9 g7 h7 (I (G (E e0))) Bw
lemma q19:Y tg dw 8:=X (G (G (E e0))) F3
lemma q1a:Y 15036112910 dw 8:=X (N (E (G (E e0)))) F3
lemma q1b:a9 33294125023 10:=b9 (X (O (E (G (E e0)))) (a6 U3))
abbrev Gd:=m5 b6 ie Pa dw
abbrev dJ:=C4 b6 ie ik fg ig
abbrev fH:List i0:=[⟨0,Nat.sub 0x8e38e3924965 (f7 Gd),Gd⟩]
lemma fC:fH.all (dJ 14)=AB:=by decide +kernel
lemma q1c:a3 b6 dw 14 dw:=H3 (c7 (N (I (E c6))) (N (E (E n0)))) (H q19 (H q1a (H Rh (H (a8 4094 K9) (H (a8 4094 T2) (H (a8 4094 q1b) (H (a8 4094 U3) (H Sg a4)))))))) fC
lemma q1d:a3 b6 dq 14 dq:=g9 g7 h7 (F (E (E e0))) F7
lemma q1e:Y yc ds 12:=d9 (O (O (E z5))) (H K8 a4) (O (E J6))
lemma q1f:a3 b6 ds 14 ds:=g9 g7 h7 (I (E (E e0))) q1e
lemma q1g:a3 b6 dl 14 dl:=g9 g7 h7 (G (E (E e0))) Cb
lemma q1h:a9 50164064302 8:=b9 (X (N (E (E (E e0)))) (a6 U0))
lemma q1i:a9 426088000 6:=b9 (X (O (E (E (E e0)))) (a6 Cw))
def Am:List J:=[⟨63,wi,nx,wj,nv,ny,xx,0,xx,0x1040040040001041040040041001041⟩,⟨4032,tx,nr,ty,nq,nt,wu,0,wu,0x1000001041041040001041000041041⟩,⟨0x3f000,ti,mz,tj,my,nd,wl,0,wl,0x1041001040000040041041041001⟩,⟨0xfc0000,ru,mq,rv,mo,mr,wn,0,wn,0x41001001041041001000041041041⟩,⟨0x3f000000,ox,me,oy,md,mf,xw,0,xw,0x1040000040041041041001041041000⟩,⟨0xfc0000000,ma,pb,mb,lz,pc,ac9,0,ac9,0x1041041040000001041041000040041⟩,⟨0x41041041,ov,mw,ow,mv,mx,wk,0,wk,0x1041041040001000041041041⟩,⟨0x82082082,oq,ml,os,mj,mm,wm,0,wm,0x1041041001001040041041041001⟩,⟨0x104104104,nz,nn,oa,nm,np,xu,0,xu,0x1040000001001041040041040041041⟩,⟨0x208208208,oz,mt,pa,ms,mu,xv,0,xv,0x1040000040040041041001001041040⟩,⟨0x410410410,rx,mh,ry,mg,mi,ad0,0,ad0,0x1041041040041001001041041041041⟩,⟨gy,0x7ffe0000000000000000000000000000000000000000000000000003f8000000000000000000000,0x12224a429244891411121224512091214a288824442488a222488f8000410808404011040808,0x7ffe000000000000000000000000000000000000000000000000000300000000000000000000000,0x7fff2224a429244891411121224512091214a288824442488a22248b00000410808404011040808,0x12224a429244891411121224512091214a288824442488a22248800000410808404011040808,ab3,0,ab3,0x1041040000000040041040000000040⟩]
set_option maxHeartbeats 0 in
lemma dB:Am=m5 b6 ie Pc (B 4095):=by decide +kernel
abbrev dK:=C4 b6 ie ik fg ji
abbrev Ao:List i0:=[⟨0,Nat.sub wh (f7 Am),Am⟩]
abbrev x0:=Ao.flatMap (fun s=>n3 b6 fg ji 13 (AB,s))
abbrev w9:=Ae b6 ie ik fg ji 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:(x0.take 1).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:((x0.drop 1).take 1).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:((x0.drop 2).take 5).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:((x0.drop 7).take 2).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:((x0.drop 9).take 6).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:((x0.drop 15).take 4).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:((x0.drop 19).take 4).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:((x0.drop 23).take 6).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:((x0.drop 29).take 13).all (w9)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:(x0.drop 42).all (w9)=AB:=by decide +kernel
lemma dE:x0.all (w9)=AB:=x7 cM (l4 cN (l4 cO (l4 cP (l4 cQ (l4 cR (l4 cS (l4 cT (l4 cU cV))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:Ao.all (dK 14)=AB:=Ei b6 ie ik fg ji 11 Ao (by decide +kernel) dE
lemma q1j:a3 b6 (B 4095) 14 (B 4095):=Dz dB (c7 (N (I (E c6))) (O (E (E n0)))) (H (a8 4095 T2) (H (a8 4095 U3) (H (a8 4095 Sz) (H (a8 4095 Ti) (H (a8 4095 T4) (H (a8 4095 G0) (H (a8 4095 Db) (H (a8 4095 Uh) (H (a8 4095 Cz) (H (a8 4095 q1h) (H (a8 4095 S7) (H (a8 4095 Sp) (H (a8 4095 T9) (H (a8 4095 q1i) (H (a8 4095 r0) (H (a8 4095 S6) (H (a8 4095 z4) (H (a8 4095 Tp) (H (a8 4095 To) (H (a8 4095 K9) (H (a8 4095 Ua) a4))))))))))))))))))))) fD
abbrev aX:List ℕ:=[3067,3055,3070,3069,3039,3063,3071,3579,3567,3582,3581,3551,3575,3583,3835,3823,3838,3837,3807,3831,3839,3963,3951,3966,3965,3935,3959,3967,2043,2031,2046,2045,2015,2039,2047,4027,4015,4030,4029,3999,4023,4031,4091,4079,4094,4093,4063,4087,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:d6 b6 i1 ik fg 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:(w7 fg 0 0 14 [] b6 (m5 b6 i1 [] Z)).all (fun s=>aX.any (fun m=>s.ws.map J.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:a9 b6 14:=Yu bB g7 Ys (H q1K (H nJ (H nL (H nM (H nU (H nV (H tI (H tO (H tP (H tV (H tW (H tX (H tY (H wB (H wC (H wD (H wE (H wF (H wG (H wH (H wI (H wJ (H wK (H wS (H wT (H wY (H wZ (H xA (H yN (H yO (H yP (H yS (H yT (H yV (H qy (H qz (H q10 (H q11 (H q12 (H q13 (H q15 (H q16 (H q17 (H q18 (H q1c (H q1d (H q1f (H q1g (H q1j a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Q1:List (Nat×Nat):=[(16,4),(28,34),(10,22),(10,15),(28,27),(27,3),(22,9),(16,33),(4,21),(21,14),(22,26),(21,2),(3,8),(9,32),(3,20),(8,13),(16,25),(15,1),(14,7),(13,31),(9,19),(8,17),(10,29),(9,5),(8,11),(7,35),(2,23),(5,12),(4,24),(3,0),(2,6),(1,30),(0,18)]
abbrev A0:Nat:=14367465622
lemma Fb:A0≠0/\A0≠b6:=by decide +kernel
lemma Xy:x5 (Fv.map (fun p=>(A0:ℕ).testBit (6*p.1.val+p.2.val)))=A0:=by decide +kernel
lemma aC:m2 Q1 b6=b6:=by decide +kernel
lemma Yr:m2 Q1 A0=i1&&&b6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:(G2 b6).image (m2 Q1)=G2 b6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Af g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(14367465622:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j7 b6 (G2 b6) (g5 z3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp bC i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 z3 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 z3 i=b6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zi Fx (Nat.le_of_not_lt h))
 have hfin:g5 (J2 C.gates z3) C.output=A0:=by
  rw [← Xy,g5,aE,List.map_map]
  congr 1;unfold z3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O6 (nu2:=1) (aG A0 C.gates hF Fb.1 Fb.2 12 z3 (G2 b6) Fx cB hinv C.output hfin) hs (by rw [Wb];exact hN)
 have moved:=Ed Q1 b6 A0 14 1 (G2 b6) hb
 rw [aC,Yr,Yq] at moved
 exact Ze moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dC (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (14367465622:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125149__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ah:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,8]⟩,⟨.or,[6,12]⟩,⟨.or,[5,10]⟩,⟨.or,[12,14]⟩,⟨.or,[0,3]⟩,⟨.or,[9,16]⟩,⟨.not,[15]⟩,⟨.and,[15,17]⟩,⟨.or,[3,14]⟩,⟨.and,[7,18]⟩,⟨.and,[2,11]⟩,⟨.and,[13,20]⟩,⟨.or,[22,23]⟩,⟨.or,[19,21]⟩,⟨.or,[24,25]⟩],26⟩
theorem cY:PEqualNP.MetaComplexity.FanInTwo Ah:=by
 intro g hg
 simp only [Ah,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125149__k15_aux
open PEqualNP.Outside.V_meta_125149__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125149__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ah, cY, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dC C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
