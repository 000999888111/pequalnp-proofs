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
namespace PEqualNP.Outside.V_meta_124809__k15_aux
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
def l5:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l5 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l5 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l5 k (nu - 1) (insert z av))
def n4:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def Jp (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r7 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Jp bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j2:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r7 bop uop AC s z s'/\j2 nu zs s') \/
   (0 < nu/\r7 bop uop AB s z s'/\j2 (nu - 1) zs s')
variable {bop uop goal}
lemma C8 {k d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av) (f:d<=nu2) :
  l5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma J7 {k n d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l5 bop uop goal n nu2 av:=by
 have h1:l5 bop uop goal k nu2 av:=C8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma E8 {k nu:ℕ} {av1 av2:ad α} (h:l5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Bc {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Iq {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:l5 bop uop goal m mn av) :
  l5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C8 (E8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ic {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Ie {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n4 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma If {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n4 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ia {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:r7 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Bc (Ie hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Bc (If hr ha hz) (ce z e)
lemma Ib {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j2 bop uop goal d zs s) (g:d<=nu2) :
  j2 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Io {k nu:ℕ} {av:ad α} (h:l5 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j2 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BP e,t,sub,Ib i (by omega)⟩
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
lemma Hv {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  l5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,E8 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,E8 hb f⟩)
lemma p3 {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma dR (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma dS (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j2 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Bi (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J3 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Jp bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J3 bop uop AC ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\J3 bop uop AB ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  j2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma dZ {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma eZ {k j:ac} {s0 s1 h7:ad ℕ} {z1 z2:ℕ}
  (h1:r7 bop uop k s0 z1 s1) (h2:r7 bop uop j s1 z2 h7)
  (v:¬ J3 bop uop j z1 s1 z2 h7) :
  (∃ s' ⊆ s0,r7 bop uop k s' z1 h7) \/
  (z2 < z1/\∃ sm,r7 bop uop j s0 z2 sm/\r7 bop uop k sm z1 h7):=by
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
def F6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F6 xs ys)
 | _,_=>False
lemma dY (d:W ℕ) {xs ys:W ℕ} (h:F6 xs ys) :
  F6 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma fM:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F6 ys xs:=by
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
def t5 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r7 bop uop AC s0 z sm/\t5 bop uop un zs sm s) \/
   (0 < un/\r7 bop uop AB s0 z sm/\t5 bop uop (un - 1) zs sm s)
lemma eJ {u1 u2:ℕ} {p q:W ℕ} {s0 s1 h7:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:t5 bop uop u2 q s1 h7) :
  t5 bop uop (u1+u2) (p++q) s0 h7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma fB {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 h7:ad ℕ} {z:ℕ}
  (h1:t5 bop uop un p s0 s1) (h2:r7 bop uop isU s1 z h7) :
  t5 bop uop (un+isU.toNat) (p++[z]) s0 h7:=by
 apply eJ h1
 cases isU with
 | false=>exact ⟨h7,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h7,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma dI {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:j2 bop uop goal u2 q s1) :
  j2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma dV {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:t5 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 h7:ad ℕ),
   n4 bop uop u un0 e s1->t5 bop uop un1 p s1 h7 ->
   n4 bop uop (u+p.length) (un0+un1) e h7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 h7 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 h7 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ia hr i;have d:=ih (u+1) un0 un1 sm h7 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ia hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm h7 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma dL:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  t5 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\t5 bop uop d L f e/\r7 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma eH {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j2 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j2 bop uop goal m ys s')->¬ F6 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   t5 bop uop h l s0 s ->
   j2 bop uop goal f k s ->
   n9 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r7 bop uop n s z2 d ->
    j2 bop uop goal i k d ->
    J3 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J3 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      dL prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases eZ zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Bc (dV hs0 u) hs'sub
       have w:j2 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:l5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Hv w
       have zi:l5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C8 (Iq zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Io zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j2 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j2 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:j2 bop uop goal m ys s0 :=
        Ib (dI u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:F6 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact dY prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':t5 bop uop (h+n.toNat) (l++[z2]) s0 d:=fB x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma fE {k nu:ℕ} {g:ad ℕ} (h:l5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Io h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j2 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  fM t (fun xs=>∃ s ⊆ g,j2 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=eH hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma iB {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma iP {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma A5 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 iB L f c h1 h2
lemma p0 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 iP L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma iD {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Jk {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i6 (a b:ℕ):land a b=a&&&b:=rfl
lemma j0 (a b:ℕ):lor a b=a|||b:=rfl
lemma t6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g7 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def d7 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma S5 (x l:ℕ):d7 x l=(x/32^l) % 32:=by
 unfold d7;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p8 (x:ℕ):d7 x 0=x % 32:=by rw[S5];simp
lemma p7 (x l:ℕ):d7 x (l+1)=d7 (x/32) l:=by
 rw[S5,S5,Nat.div_div_eq_div_mul,cn,co]
lemma v7 (x y l:ℕ):d7 (x&&&y) l=d7 x l&&&d7 y l:=by
 unfold d7;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p9 (x y l:ℕ):d7 (x|||y) l=d7 x l|||d7 y l:=by
 unfold d7;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Bf:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,d7 x l+d7 y l < 32) ->
  x+y < 32^L/\∀ l < L,d7 (x+y) l=d7 x l+d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[p8] using d 0 (AF L)
  have e:∀ l < L,d7 (x/32) l+d7 (y/32) l < 32:=fun l hl=>by
   simpa[p7] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p8,p8,p8,g]
    | succ l=>rw[p7,p7,p7,h];exact f l (dc hl)
lemma m4:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,d7 y l<=d7 x l) ->
  x - y < 32^L/\∀ l < L,d7 (x - y) l=d7 x l - d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[p8] using g 0 (AF L)
  have d:∀ l < L,d7 (y/32) l<=d7 (x/32) l:=fun l hl=>by
   simpa[p7] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,d7 b l<=d7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[p8] using h 0 (AF k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[p7] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p8,p8,p8,f]
  | succ l=>rw[p7,p7,p7,i];exact e l (dc hl)
def g2:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*g2 L
def l9 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*l9 K rest
lemma v5:∀ (L x:ℕ),x < 32^L ->
  (x&&&g2 L=g2 L<->∀ l < L,16<=d7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[g2]
 | succ L ih =>
  intro x hx;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 32&&&b % 32=b % 32/\(a/32)&&&(b/32)=b/32):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,AM,AM]
       by_cases hr:r < 5
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,AN,AN,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 5
     . have d:(32:ℕ)=2^5:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,AM,AM] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(32:ℕ)=2^5:=by decide
       have hr':r=(r - 5)+5:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 5)) hhi;rw[ar,d,AN,AN] at h1;rw[hr',ar];exact h1
  rw[e];unfold g2;have hm:(16+32*g2 L) % 32=16:=by omega
  have hd:(16+32*g2 L)/32=g2 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p8];exact h0
    | succ l=>rw[p7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p8] using h 0 (AF L),
     fun l hl=>by simpa[p7] using h (l+1) (AU hl)⟩
lemma Q7 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  l9 K d < 32^d.length /\
  ∀ l < d.length,d7 (l9 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold l9;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p8];simp only[AV];omega
    | succ l =>
     rw[p7];have g:((16+K - p.2)+32*l9 K e)/32=l9 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma v4 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Cm {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma fT {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eQ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma fD {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma fU {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma fZ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t8 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o2:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*o2 n
lemma Bp (L:ℕ):o2 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o2;rw[cn,co];omega
lemma I6 (L l:ℕ) (hl:l < L):d7 (o2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o2
  cases l with
  | zero=>rw[p8];omega
  | succ l =>
   rw[p7];have d:(1+32*o2 L)/32=o2 L:=by omega
   rw[d];exact ih l (dc hl)
lemma dK (L:ℕ):g2 L=16*o2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g2 o2;rw[ih];omega
lemma eU (L:ℕ):shiftRight (g2 L) 4=o2 L:=by
 change (g2 L)>>>4=o2 L;rw[Nat.shiftRight_eq_div_pow,dK];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K0 (x y l:ℕ):d7 (x^^^y) l=d7 x l^^^d7 y l:=by
 unfold d7;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Ix {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ik:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,d7 x l=d7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[p8] using d 0 (AF L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[p7] using d (l+1) (AU hl))
  omega
lemma gA {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma gJ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Bs (a b:ℕ):a<=a|||b:=by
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
lemma Bo (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Bs (a&&&b) a
lemma Il (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Bo b a
end BitPacked
section MaskOps
def f2 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g6 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k5 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Jh (M a b:ℕ):f2 M a b=f2 M b a:=by
 simp[f2,bo,bl,Finset.pair_comm]
lemma t4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma u4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J4 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma A9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ig {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k5 M' av (a&&&M')) (hb:k5 M' av (b&&&M'))
  (hz:z ∈ f2 M a b) :
  k5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f2 M' a' b'):=by
 simp only[f2,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t4];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[u4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,A9 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,A9 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Ih {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k5 M' av (a&&&M')) (hz:z ∈ g6 M a) :
  k5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g6 M' a'):=by
 simp only[g6,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J4 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g5 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v6 (M' w:ℕ):g5 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g5;simp
lemma Ht {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j2 (f2 M) (g6 M) f nu zs s ->
   (∀ w ∈ s,k5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g5 M' w=AB)).card<=zs.length /\
    l5 (f2 M') (g6 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g5 M' f=AC:=by
   cases h:g5 M' f
   . rfl
   . rcases (v6 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g5 M' w=AB)=∅:=by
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g5 M' w=AB)).card <=
      (d.filter (fun w=>g5 M' w=AB)).card +
      (if g5 M' a=AB then 1 else 0)+(if g5 M' b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g5 M' w=AB))
      (d.filter (fun w=>g5 M' w=AB))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g5 M' w=AB)).card <=
       (if g5 M' a=AB then 1 else 0)+(if g5 M' b=AB then 1 else 0):=by
      rw[AR,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g5 M' w=AB)).card =
      (d.filter (fun w=>g5 M' w=AB)).card+(if g5 M' z=AB then 1 else 0):=by
     rw[AR];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g5 M' a=AB->g5 M' b=AB->g5 M' z=AB:=by
     intro j l;rw[v6] at j l ⊢;simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[u4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g5 M' a=AB\/g5 M' b=AB\/g5 M' z=AB
    . have i:k5 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v6 M' a).mp j with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u4,h0,BR];exact p
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bo,bn,cm];exact p
           . rw[u4,h1,bl,A9 (by rw[bn,cm])];right;left;rfl
       . rcases (v6 M' b).mp l with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u4,h0,cs];exact k
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bn,cm];exact k
           . rw[u4,h1,A9 (by rw[bn,cm])];right;left;rfl
       . rcases (v6 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g5 M' a<;>cases l:g5 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g5 M' a=AC:=df.mpr j;have hfb':g5 M' b=AC:=df.mpr l;have hfz':g5 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ig av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g5 M' z=g5 M' a:=by
     rw[zb,Bool.eq_iff_iff,v6,v6,J4 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BT] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BT] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g5 M' w=AB)).card <=
      (d.filter (fun w=>g5 M' w=AB)).card+(if g5 M' a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g5 M' a=AB then {a} else ∅)
      (d.filter (fun w=>g5 M' w=AB))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g5 M' w=AB)).card =
      (d.filter (fun w=>g5 M' w=AB)).card+(if g5 M' a=AB then 1 else 0):=by
     rw[AR,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g5 M' a=AB
    . have i:k5 M' av (z&&&M'):=by
       rcases (v6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C8 hb' (by omega)⟩
    . rcases Ih z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def x9:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x9 l
lemma Cc (l:W ac) (i:ℕ):(x9 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[x9]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x9,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[x9];cases b
   . simp
   . simp;omega
lemma U1 (w p:ℕ):beq (land w (BX 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def t1 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.1)) 0)) d
def t0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.2)) 0)) d
lemma rB (d:W (ℕ×ℕ)) (w:ℕ):t1 d w=x9 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (t1 tl w))) (BU 2 (t1 tl w)) (beq (land w (BX 2 pq.1)) 0)=_;rw[U1,ih,bL,x9];cases w.testBit pq.1<;>simp
lemma rA (d:W (ℕ×ℕ)) (w:ℕ):t0 d w=x9 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (t0 tl w))) (BU 2 (t0 tl w)) (beq (land w (BX 2 pq.2)) 0)=_;rw[U1,ih,bL,x9];cases w.testBit pq.2<;>simp
lemma Iv {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma u0 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t1 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[rB,Cc,Iv]
lemma t9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t0 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[rA,Cc,Iv]
lemma jE (d:W (ℕ×ℕ)) (a b:ℕ):t1 d (a&&&b)=t1 d a&&&t1 d b:=by
 apply aw;intro r;rw[ar,u0,u0,u0];split_ifs<;>simp
lemma jV (d:W (ℕ×ℕ)) (a b:ℕ):t1 d (a|||b)=t1 d a|||t1 d b:=by
 apply aw;intro r;rw[au,u0,u0,u0];split_ifs<;>simp
lemma iV (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a&&&b)=t0 d a&&&t0 d b:=by
 apply aw;intro r;rw[ar,t9,t9,t9];split_ifs<;>simp
lemma jK (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a|||b)=t0 d a|||t0 d b:=by
 apply aw;intro r;rw[au,t9,t9,t9];split_ifs<;>simp
lemma jF {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  t1 d (M^^^a)=(2^d.length - 1)^^^t1 d a:=by
 apply aw;intro r;rw[ay,ax,u0,u0]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma iW {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  t0 d (M^^^a)=(2^d.length - 1)^^^t0 d a:=by
 apply aw;intro r;rw[ay,ax,t9,t9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K2 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Cg (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Cg (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Cg (p,q)).map fun q=>(p,q))
lemma Bn (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u9 M d cells<->pq ∈ K2 M d cells:=by
 simp only[u9,K2,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Cg (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Bx (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u9 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[Bn] at e;simp only[K2,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i5 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive o5 where
 | nil:o5
 | cons:J->ℕ->o5->o5
inductive f0 where
 | nil:f0
 | cons:J->ℕ->ℕ->f0->f0
inductive e5 where
 | nil:e5
 | cons:J->ac->ℕ->e5->e5
section FastEval
def i2 (n:ℕ) (f:ℕ->ac):ac:=f n
def P5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f7 (n:ℕ) (f:ℕ->ac):i2 n f=f n:=rfl
lemma Cy {α:Type} (n:ℕ) (f:ℕ->α):P5 n f=f n:=rfl
lemma f3 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma B7 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma g3 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g4 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i7 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (ble s ls)) AB (beq b ls)) AB (beq a ls)) AB (beq ls 0)
def B9 (ls a s:ℕ):ac:=AA (AA (AA AB AC (ble s ls)) AB (beq a ls)) AB (beq ls 0)
lemma jG (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i7 ls a b s=AB:=by
 unfold i7;simp only[g7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma iJ (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B9 ls a s=AB:=by
 unfold B9;simp only[g7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma p4 (ls a b s:ℕ):i7 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i7;simp only[g7]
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
def f1 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def d8 (d:ac) (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (f1 d w) ih) ws
lemma B4 (d:ac):d8 d []=0:=rfl
lemma o7 (d:ac) (w:J) (ws:W J):d8 d (w::ws)=(f1 d w)|||d8 d ws:=rfl
lemma B0 (d:ac) (l1 l2:W J):d8 d (l1++l2)=d8 d l1|||d8 d l2:=by
 induction l1 with
 | nil=>simp[B4]
 | cons x xs ih=>simp[o7,ih,bk]
lemma Bu (d:ac) (l:W J):d8 d l.reverse=d8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,B0,ih,o7,o7,B4,cs,bl]
lemma m5 (d:ac) (ws:W J) (r:ℕ) :
  (d8 d ws).testBit r=ws.any (fun w=>(f1 d w).testBit r):=by
 induction ws with
 | nil=>simp[B4]
 | cons w ws ih=>simp[o7,ih]
def b3 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c4 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def F9 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=F9 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,h7::_=>lor (f1 d w2) h7::e
  | _,[]=>[0]
lemma gV (d:ac):∀ ws:W J,
  F9 d ws=match ws with | []=>[] | _::tl=>d8 d tl::F9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F9
   simp only[ih];rfl
lemma m8 (ws:W J):b3 ws=d8 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b3 ws)=lor w.s0 (d8 AC ws);rw[ih]
lemma k4 (ws:W J):c4 ws=d8 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c4 ws)=lor w.s1 (d8 AB ws);rw[ih]
def r9:W J->o5
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (r9 tl)
def f8:W J->f0
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (b3 tl) (f8 tl)
def F5 (l:o5):W J:=o5.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def m2 (l:f0):W J:=f0.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Bm (ws:W J):F5 (r9 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F5 (r9 tl)=w::tl;rw[ih]
lemma j6 (ws:W J):m2 (f8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m2 (f8 tl)=w::tl;rw[ih]
def Cx (ws:W J) (k:ℕ->f0->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->f0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma T2 (ws:W J) (k:ℕ->f0->ac) :
  Cx ws k=k (b3 ws) (f8 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->f0->ac),
   AE (motive:=fun _=>(ℕ->ℕ->f0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b3 l) (c4 l) (f8 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f9 (ck:J->ac):W J->e5
 | []=>.nil
 | w::tl=>.cons w (ck w) (c4 tl) (f9 ck tl)
def l6 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m9 (ck:J->ac) (ws:W J):l6 (f9 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l6 (f9 ck tl)=w::tl;rw[ih]
def Cu (pz h:ℕ) (ws:W J) (k:ℕ->e5->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S6 (pz d:ℕ) (ws:W J) (k:ℕ->e5->ac) :
  Cu pz d ws k=k (b3 ws) (f9 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       AA
        (k h g (.cons w AC e tl))
        (k h g (.cons w AB e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b3 l) (c4 l) (f9 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f9]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Cf (ws:W J) (k:ℕ->e5->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Iy (ws:W J) (k:ℕ->e5->ac) :
  Cf ws k=k (b3 ws) (f9 (fun _=>AC) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl))
    l k2=k2 (b3 l) (c4 l) (f9 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def T5 (ws:W J) (k:ℕ->o5->ac):ac :=
 AE (motive:=fun _=>(ℕ->o5->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma T1 (ws:W J):∀ k,T5 ws k=k (b3 ws) (r9 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change T5 tl _=_;rw[ih];rfl
def g0:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||g0 tl
def e8:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&g0 tl)|||e8 tl
lemma J9 (l1 l2:W J):g0 (l1++l2)=g0 l1|||g0 l2:=by
 induction l1 with
 | nil=>simp[g0]
 | cons w tl ih=>simp[g0,ih,bk]
lemma S2 (l1 l2:W J):e8 (l1++l2)=(g0 l1&&&g0 l2)|||e8 l1|||e8 l2:=by
 induction l1 with
 | nil=>simp[g0,e8]
 | cons w tl ih =>
  simp only[ci,e8,g0,J9,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (g0 tl).testBit r<;>cases (g0 l2).testBit r<;>cases (e8 tl).testBit r<;>cases (e8 l2).testBit r<;>rfl
lemma R8 (l:W J):g0 l.reverse=g0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,J9,ih];simp[g0,bl]
lemma Bz (l:W J):e8 l.reverse=e8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,S2,R8,ih];simp only[g0,e8,cs,Nat.and_zero];rw[bo,bl]
lemma Ca (ws:W J) (r:ℕ) :
  (g0 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[g0]
 | cons w tl ih=>simp[g0,ih]
lemma I7 (ws:W J) (r:ℕ) :
  (e8 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e8,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(g0 tl).testBit r=AB:=by
     rw[Ca,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(g0 tl).testBit r=AB:=by
     rw[Ca,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u5 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma v8 (ws:W J):∀ s d k,
  u5 ws s d k=k (s|||g0 ws) (d|||(s&&&g0 ws)|||e8 ws):=by
 induction ws with
 | nil=>intro s d k;simp[u5,g0,e8]
 | cons w tl ih =>
  intro s d k;change u5 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[g0,j0,bk]
  . simp only[g0,e8,j0,i6];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g0 tl).testBit r<;>cases (e8 tl).testBit r<;>rfl
def Ji (ws:f0) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=f0.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma gC (ws:f0):∀ s d k,Ji ws s d k=u5 (m2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def n0 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def y4 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o3 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>y4 d w|||o3 d tl
lemma R4 (d:ℕ) (l1 l2:W J) :
  o3 d (l1++l2)=o3 d l1|||o3 d l2:=by
 induction l1 with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih,bk]
lemma Bl (d:ℕ) (l:W J):o3 d l.reverse=o3 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,R4,ih];simp[o3,bl]
lemma fH (d:ℕ) (ws:W J) (r:ℕ) :
  (o3 d ws).testBit r=ws.any (fun w=>(y4 d w).testBit r):=by
 induction ws with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih]
def o8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma S1 (d:ℕ) (ws:W J):∀ e k,
  o8 d ws e k=(ws.all (n0 d)&&k (e|||o3 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,o3]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g7,ih,all_cons,n0,y4,o3,j0,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K5 (d:ℕ) (ws:f0) (e:ℕ) (k:ℕ->ac):ac:=f0.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma gB (d:ℕ) (ws:f0):∀ e k,K5 d ws e k=o8 d (m2 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (K5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (K5 d tl (lor e w.a0) k) (K5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def m0 (f:ℕ) (ws:W J):ac:=u5 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma J8 (d:ℕ) (ws:W J) :
  m0 d ws=(ws.all (n0 (d^^^e8 ws))&&beq (o3 (d^^^e8 ws) ws) d):=by
 unfold m0;rw[v8,S1];simp
def Bq (k h g f:ℕ) (i j:W J) (e:f0):ac :=
 u5 i g 0 fun s1 d1 =>
 u5 j s1 d1 fun h7 d2 =>
 Ji e h7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    K5 d e c2 fun c3=>beq c3 k
   AA
    (AA AC (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def C0 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AB (beq (lor o1 ks0) e)) AB (beq (lor o0 ka0) e)) AB (beq (lor o0 ks0) e)
def e9 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q6 (g:ℕ) (nw:J) (e f:W J) (d:f0) :
  Bq g nw.s0 nw.s1 nw.a0 e f d =
   m0 g (nw::e9 e f (m2 d)):=by
 unfold Bq;rw[v8,v8,gC,v8,J8]
 have i :
   ((((0|||(nw.s1&&&g0 e)|||e8 e) |||
    ((nw.s1|||g0 e)&&&g0 f)|||e8 f) |||
    (((nw.s1|||g0 e)|||g0 f)&&&g0 (m2 d))|||e8 (m2 d))) =
   e8 (nw::e9 e f (m2 d)):=by
  simp only[e9,e8,S2,J9,Bz,R8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (g0 e).testBit r<;>cases (e8 e).testBit r <;>
  cases (g0 f).testBit r<;>cases (e8 f).testBit r <;>
  cases (g0 (m2 d)).testBit r<;>cases (e8 (m2 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e8 (nw::e9 e f (m2 d)) from congrArg (g^^^·) i]
 set h:=g^^^e8 (nw::e9 e f (m2 d))
 simp only[g7,gB,S1,e9,all_cons,all_append,all_reverse,
  n0,y4,o3,R4,Bl,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Cd (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Iu (ws:e5):∀ s d k,Cd ws s d k=u5 (l6 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B3 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma It (d:ℕ) (ws:e5):∀ e k,B3 d ws e k=o8 d (l6 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (B3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (B3 d tl (lor e w.a0) k) (B3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def Q1 (j m k l:ℕ) (e:J) (h i:W J) (f:e5):ac :=
 u5 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 u5 i s1 d1 fun h7 d2 =>
 Cd f h7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      B3 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      B3 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      B3 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AC (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma A7 (i:ℕ) (nw d:J) (f g:W J) (e:e5) :
  Q1 i nw.s0 nw.s1 nw.a0 d f g e =
   m0 i (nw::d::e9 f g (l6 e)):=by
 unfold Q1;rw[v8,v8,Iu,v8,J8]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&g0 f)|||e8 f) |||
    ((lor nw.s1 d.s1|||g0 f)&&&g0 g)|||e8 g) |||
    (((lor nw.s1 d.s1|||g0 f)|||g0 g)&&&g0 (l6 e))|||e8 (l6 e))) =
   e8 (nw::d::e9 f g (l6 e)):=by
  simp only[e9,e8,g0,S2,J9,Bz,R8,i6,j0];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (g0 f).testBit r <;>
  cases (e8 f).testBit r<;>cases (g0 g).testBit r<;>cases (e8 g).testBit r <;>
  cases (g0 (l6 e)).testBit r<;>cases (e8 (l6 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e8 (nw::d::e9 f g (l6 e)) from congrArg (i^^^·) j]
 set h:=i^^^e8 (nw::d::e9 f g (l6 e))
 simp only[g7,It,S1,e9,all_cons,all_append,all_reverse,
  n0,y4,o3,R4,Bl,j0,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def Q0 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 u5 i g 0 fun s1 d1 =>
 u5 j s1 d1 fun h7 d2 =>
 Cd e h7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   B3 d e c2 fun c3=>beq c3 k
  AA
   (AA AC (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma P8 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  Q0 g nw.s0 nw.s1 nw.a0 e f d =
   m0 g (nw::e9 e f (l6 d)):=by
 unfold Q0;rw[v8,v8,Iu,v8,J8]
 have i :
   ((((0|||(nw.s1&&&g0 e)|||e8 e) |||
    ((nw.s1|||g0 e)&&&g0 f)|||e8 f) |||
    (((nw.s1|||g0 e)|||g0 f)&&&g0 (l6 d))|||e8 (l6 d))) =
   e8 (nw::e9 e f (l6 d)):=by
  simp only[e9,e8,S2,J9,Bz,R8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (g0 e).testBit r<;>cases (e8 e).testBit r <;>
  cases (g0 f).testBit r<;>cases (e8 f).testBit r <;>
  cases (g0 (l6 d)).testBit r<;>cases (e8 (l6 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e8 (nw::e9 e f (l6 d)) from congrArg (g^^^·) i]
 set h:=g^^^e8 (nw::e9 e f (l6 d))
 simp only[g7,It,S1,e9,all_cons,all_append,all_reverse,
  n0,y4,o3,R4,Bl,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Co (d:ℕ) (ws:W J)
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
lemma Iz (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Co d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!n0 d w) with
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
   match f++l.filter (fun w=>!n0 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BG];have g:(!n0 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g7,↓reduceIte] using this
       . simp only[ci,Nat.beq,g7];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Co;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def D2 (z:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (beq z x.tt)) ws
lemma jW (z:ℕ) (ws:W J):D2 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (D2 z xs) AB (beq z x.tt)=_;rw[g7,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def u8 (d z:ℕ) (ws:W J):ac:=AA (AA (AA AB AC (D2 z ws)) AC (beq z d)) AC (beq z 0)
def n7 (z:ℕ) (ws:W J):ac:=AA (AA AB AC (D2 z ws)) AC (beq z 0)
def n8 (d z:ℕ) (ws:W J):ac:=AA (AA AB AC (D2 z ws)) AC (beq z d)
lemma Iw {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  u8 d z ws=AB:=by
 unfold u8;simp only[g7,jW]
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
lemma dW {d z:ℕ} {ws:W J} (h:u8 d z ws=AB) :
  n7 z ws=AB:=by
 unfold u8 at h;unfold n7;simp only[g7] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:D2 z ws<;>simp_all
lemma eD {d z:ℕ} {ws:W J} (h:u8 d z ws=AB) :
  n8 d z ws=AB:=by
 unfold u8 at h;unfold n8;simp only[g7] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:D2 z ws<;>simp_all
def i9 (xs d:W J) (k:W J->ac):ac:=AE (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma l4 (xs:W J):∀ d k,i9 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i9 xs (x::d) k=_;rw[ih];simp
def w3 (d:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AC) t) ws
lemma Jf (d:ℕ) (ws:W J):w3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w3];rfl
  | cons _ _=>simp[w3]
def w4 (nb:ac) (d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AB (beq (land a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def z3 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AB (beq (land a.tt nbw) d)) AB (beq (lor na b.tt) d)) AB (beq (land na b.tt) d)) AB (beq aob e)) AB (beq ab e)) nb) AB (beq aob d)) AB (beq ab d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AB (beq (lor (land b.tt c.tt) a.tt) d)) AB (beq (land (lor a.tt c.tt) b.tt) d)) AB (beq (lor (land a.tt c.tt) b.tt) d)) AB (beq (land aob c.tt) d)) AB (beq (lor ab c.tt) d)) AB (beq (lor aob c.tt) d)) AB (beq (land ab c.tt) d)) AB (beq c.tt d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def h9 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma x8 (ws:W J):h9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change h9 _+1=_+1;rw[ih]
def j3 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j4 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Cp (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=lor (lor (b3 l) (b3 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       i9 l j fun r =>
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
     (u8 k tt ws))
    (beq (land f d) d))
  (B9 ls a.tt tt)
def D1 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AE (motive:=fun _=>W J->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (Cp k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J2 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o5) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (AA AC (let o:=xor g h;j3 d tt i j h g o a b fun nw=>i9 s (F5 l) fun m=>i9 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J5 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o5) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (AA AC (let p:=xor g h;j4 d tt i j h g p a b fun nw=>i9 t (F5 l) fun m=>i9 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n8 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def J6 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o5) (f:W J) (e:ℕ):ac :=
 o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) AB (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (J5 o n g d pz j ws a b k h f l i tt) (i7 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (J2 n g d pz j ws a b k h f l i tt) (i7 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F3 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o5) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j3 e tt o v n l x a b fun nw =>
       i9 z0 (F5 t) fun m=>i9 z m fun r=>k nw r)
      (j4 e tt o v n l x a b fun nw =>
       i9 z0 (F5 t) fun m=>i9 z m fun r=>k nw r)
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
def S3 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o5) (i:W J) (g:ℕ):ac:=o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) AB (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F3 m s d e f sz pz l ws AB a b p j i q k tt h n o) (beq (land h d) d)) (i7 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F3 m s d e f sz pz l ws AC a b p j i q k tt h n o) (beq (land h d) d)) (i7 ls a.tt b.tt tt))) r [] g)) t i g
def B5 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac)
  (l2:f0):ac :=
 let q (a:J) (f:W J) (p:f0) (d e:ℕ):ac :=
  f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:f0) (d e:ℕ):ac :=
  f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) AB (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:f0) (d e:ℕ):ac :=
  f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:f0) (d e:ℕ):ac :=
  f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:f0) (d e:ℕ):ac :=
  f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   p [] d e
 AA
  (f0.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def x6 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (l1:e5):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) AB (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (k a ka b kb h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   m [] d
 AA
  (e5.rec (motive:=fun _=>ac) AC
   (fun a ka _ j _ =>
    AA
     (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K1 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:e5) (tt g:ℕ):ac:=AA AC (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j3 d tt f i h e l a b fun nw=>i9 o (l6 j) fun m=>i9 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def K4 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:e5) (tt g:ℕ):ac:=AA AC (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j4 d tt f i h e n a b fun nw=>i9 p (l6 j) fun m=>i9 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def C9 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:e5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j3 e tt n t h g l a b fun nw=>i9 q (l6 k) fun m=>i9 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (Q1 s h g l d o q k)) (C0 s j h l d.s0 d.a0)) (beq (land i f) f)
def D0 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:e5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j4 e tt n u h g l a b fun nw=>i9 q (l6 k) fun m=>i9 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n8 t tt ws)) (Q1 s h g l d o q k)) (C0 s j h l d.s0 d.a0)) (beq (land i f) f)
def By (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:e5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let o:=xor g h;j3 e tt i n h g o a b fun nw=>i9 s (l6 j) fun m=>i9 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Cb (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:e5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let p:=xor g h;j4 e tt i o h g p a b fun nw=>i9 t (l6 j) fun m=>i9 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n8 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E4 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e5) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (K1 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def E7 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e5) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (K4 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def R1 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AC (C9 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AB (AA AC (K1 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def R2 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AC (D0 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AB (AA AC (K4 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:e5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AC (By j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (C9 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AB (AA AC (AA AC (C9 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AB (AA AC (K1 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:e5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AC (Cb j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (D0 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AB (AA AC (AA AC (D0 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AB (AA AC (K4 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Cr (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:e5) (tt:ℕ):ac :=
 AA
  (AA (E4 l e d pz h ws a b j f i k g tt)
       (R1 l e d pz h ws a b b j f i k g tt) kb)
  (AA (R1 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Cw (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:e5) (tt:ℕ):ac :=
 AA
  (AA (E7 i m e d pz h ws a b k f j l g tt)
       (R2 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (R2 i m e d pz h ws a b a k f j l g tt)
       (p6 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def Bt (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:e5):ac :=
 let dA:=E4 s o k pz r ws
 let dO:=E7 v s o k pz r ws
 let m (a:J) (e:W J) (l:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) AC (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) AB (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) AC (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:e5) (d:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (dA a b h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   l [] d
 AA
  (e5.rec (motive:=fun _=>ac) AC
   (fun a _ _ j _ =>
    AA
     (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (beq a.tt ls))
   l1)
  (e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G0 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:e5):ac :=
 AA
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E4 m h e pz l ws
   let drO:=E7 n m h e pz l ws
   let doA:=Cr m h e pz l ws
   let doO:=Cw n m h e pz l ws
   u5 ws 0 0 fun _ d =>
   Co (xor m d) ws
    (Cu pz h ws fun _ p=>x6 ls doA doO p)
    (fun v1 =>
     x6 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     x6 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Bt n m h e ls pz l ws l1d))
  (Cu pz h ws fun _ p =>
   x6 ls (p5 m h e pz AB l ws) (p6 n m h e pz AB l ws) p)
  (beq o m)
def I9 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:e5) (tt:ℕ):ac :=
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
       (j3 e tt l o h f n a b fun nw =>
        i9 t (l6 k) fun m=>i9 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (Q0 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J1 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:e5) (tt:ℕ):ac :=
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
       (j4 e tt l o h f n a b fun nw =>
        i9 t (l6 k) fun m=>i9 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n8 u tt ws))
      (Q0 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Cl (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:f0):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:f0) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA AC
    (AA
     (j3 g tt x z1 j i q a b fun nw=>i9 p (m2 f) fun m=>i9 o m fun r=>k nw r)
     (j4 g tt x z1 j i q a b fun nw=>i9 p (m2 f) fun m=>i9 o m fun r=>k nw r)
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
       (Bq s j i q o p f))
      (AA (beq (lor h q) s) AB (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:f0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:f0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 B5 ls za zb l2
def K9 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:e5):ac :=
 AA
  (x6 ls (fun a _ b _=>I9 h e d pz f ws a b)
          (fun a _ b _=>J1 i h e d pz f ws a b) j)
  (Cx ws fun _ l2=>Cl i h e d ls pz f ws l2)
  (beq g h)
def L1 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:f0):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:f0) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    AA AC
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j3 g tt h l x q z0 a b fun nw =>
         i9 p (m2 f) fun m=>i9 o m fun r=>k nw r)
        (j4 g tt h l x q z0 a b fun nw =>
         i9 p (m2 f) fun m=>i9 o m fun r=>k nw r)
        w)
     (AA (n7 tt ws) (n8 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (m0 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:f0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA AC
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:f0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA AC
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (beq (land e d) d)
 B5 ls y za l2
def S7 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h9 ws;let d:=succ nk;AA (AA AC (T5 ws fun h l0=>AA AC (AA (S3 j k g e d sz ls pz f ws l0 [] 0) (J6 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AB (w3 i ws)
def T3 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h9 ws;let e:=succ nk;AA (AA AC (AA (AA (AA (Cx ws fun d l2=>AA (D1 h j g d ls pz AB i ws ws []) AB (L1 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Cf ws fun d l1d=>AA (D1 h j g d ls pz AB i ws ws []) AB (G0 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Cf ws fun d m=>AA (D1 h j g d ls pz AC i ws ws []) AB (K9 h j g f d ls pz k ws m)) (beq sz e)) (T5 ws fun d l0=>AA AC (J6 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) AB (w3 l ws)
def x5 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 4;AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>w3 d ws,fun _ _ ws=>w3 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>w4 AC d f ws,fun _ _ ws=>w4 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>z3 AC h d f ws,fun _ _ ws=>z3 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S7 h d i g e (succ (succ k2)) ih0,T3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k7 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (x5 g d e h f k).2 ls pz ws else (x5 g d e h f k).1 ls pz ws
lemma Q9 (f e g h d k:ℕ) :
  x5 f e g h d (k+3) =
   (S7 f e h d (shiftRight d 4) (k+2)
    (x5 f e g h d (k+2)).1,
    T3 f e h d (shiftRight d 4) (k+2)
    (x5 f e g h d (k+2)).1
    (x5 f e g h d (k+2)).2):=by
 rfl
def B8 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i5:=if chkT then (if beq (d8 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if m0 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k6 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i5 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i7 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n8 v tt ws else n7 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 4
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then B8 g AC (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||C0 g other j n a.s0 a.a0)
  then B8 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||C0 g other j n b.s0 b.a0)
  then B8 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B8 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i5
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f1 d b
  let r:=e9 j k g
  k6 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  k6 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i8 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i5
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f1 d a
  k9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i8 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F2 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i5 :=
 let tt:=xor h a.tt
 if !B9 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !u8 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d8 AC k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i5
 | [],_,_=>[]
 | a::post,h,d =>
  F2 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def o4 (f g e nk:ℕ) (p:ac×i5):W (ac×i5) :=
 let sz:=h9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d8 AC p.2.ws) g then
   (i8 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (i8 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (w5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m6 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i5->ac) :
  (B8 d chkT chkS ls pz c).any f =
   if chkT then (beq (d8 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (m0 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold B8;cases chkT<;>cases chkS<;>cases beq (d8 AC c) d<;>cases m0 d c<;>simp
lemma Q2 (nw a b:J) (e f d:W J) :
  d8 AC (nw::a::b::e9 e f d) =
   lor (b3 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e9,m8,o7,B0,Bu,f1,j0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d8 AC e).testBit r<;>cases (d8 AC f).testBit r<;>cases (d8 AC d).testBit r<;>rfl
lemma A8 (nw a:J) (e f d:W J) :
  d8 AC (nw::a::e9 e f d) =
   lor (lor (lor (lor (b3 e) (b3 f)) (b3 d)) nw.s0) a.s0:=by
 simp only[e9,m8,o7,B0,Bu,f1,j0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d8 AC e).testBit r<;>cases (d8 AC f).testBit r<;>cases (d8 AC d).testBit r<;>rfl
lemma fC (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA AC
   (J2 l e (shiftRight e 4) pz j ws a b k (b3 f) m n (r9 f) (land a.tt b.tt))
   (i7 ls a.tt b.tt (land a.tt b.tt))) =
  (k6 o l e AC d (succ d) ls pz ws a b a.s0 b.s0 k (e9 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J2 j3 k6 e9;simp only[g7,l4,Bm,m8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d8 AC f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n7 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 (land a.tt b.tt) ws<;>simp[i,g,m7]
lemma fJ (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA AC
   (J5 g m e (shiftRight e 4) pz k ws a b l (b3 f) n o (r9 f) (lor a.tt b.tt))
   (i7 ls a.tt b.tt (lor a.tt b.tt))) =
  (k6 g m e AC d (succ d) ls pz ws a b a.s0 b.s0 l (e9 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J5 j4 k6 e9;simp only[g7,l4,Bm,m8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d8 AC f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n8 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n8 g (lor a.tt b.tt) ws<;>simp[j,i,m7]
lemma R3 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   J6 i l d (shiftRight d 4) ls pz f ws (r9 m) g n =
    (i8 i l d AC e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) AB (i2 (lor a.tt b.tt) fun tt=>AA AC (J5 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i7 ls a.tt b.tt tt))) AB (i2 (land a.tt b.tt) fun tt=>AA AC (J2 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i7 ls a.tt b.tt tt)))
    (r9 m) k j =
   (k9 i l d AC e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i2 (lor a.tt b.tt) fun tt=>AA AC (J5 i l d (shiftRight d 4) pz f ws a b j (b3 h) g k (r9 h) tt) (i7 ls a.tt b.tt tt))) AB (i2 (land a.tt b.tt) fun tt=>AA AC (J2 l d (shiftRight d 4) pz f ws a b j (b3 h) g k (r9 h) tt) (i7 ls a.tt b.tt tt))=_;rw[f3,f3,ih];simp only[k9,f1,aq];rw[Bool.or_assoc];congr 1
   . rw[f7];simpa only[e9,bd] using fC i l d e ls pz f ws a b j g k h
   . congr 1;rw[f7];simpa only[e9,bd] using fJ i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold J6
  change AA (motive:=fun _=>ac) (J6 i l d (shiftRight d 4) ls pz f ws (r9 q) (a::g) (lor n a.s0)) AB _=_;rw[f3,ih];simp only[i8,f1,aq];congr 1;exact o a g q [] n
lemma Is (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   S3 h o d (shiftRight d 4) e sz ls pz l ws (r9 r) i n =
    (i8 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA AC
    (i2 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA AC
      (i2 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       i2 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F3 h o d (shiftRight d 4) e sz pz l ws g a b j (b3 f) i k (r9 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i7 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k6 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e9 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F3 j3 j4 k6 e9
  simp only[f7,g7,B7,l4,Bm,m8,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n7 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m6,m7,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
  . cases i7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n8 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m6,m7,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold S3
  change AA (motive:=fun _=>ac) (S3 h o d (shiftRight d 4) e sz ls pz l ws (r9 u) (a::i) (lor n a.s0)) AB _=_;rw[f3,ih];simp only[i8,f1,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) AB (i2 (lor a.tt b.tt) fun tt =>
        AA AC
         (i2 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA AC
           (i2 (lor a.lo b.lo) fun p=>i2 (lor a.hi b.hi) fun q =>
            F3 h o d (shiftRight d 4) e sz pz l ws AB a b j t i k f tt m p q)
           (beq (land m d) d))
         (i7 ls a.tt b.tt tt))) AB (i2 (land a.tt b.tt) fun tt =>
        AA AC
         (i2 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA AC
           (i2 (land a.lo b.lo) fun p=>i2 (land a.hi b.hi) fun q =>
            F3 h o d (shiftRight d 4) e sz pz l ws AC a b j t i k f tt m p q)
           (beq (land m d) d))
         (i7 ls a.tt b.tt tt)))
     (r9 rem2) k j =
    (k9 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i2 (lor a.tt b.tt) _)) AB (i2 (land a.tt b.tt) _)=_;rw[f3,f3,ih2];simp only[k9,f1,aq,bd];congr 1
    . rw[f7];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e9] at hF;exact hF
    . congr 1;rw[f7];have hT:=v AB a b j i k f;simp only[↓reduceIte,e9] at hT;exact hT
  exact z u [] n
lemma Bw (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   D1 i l e j ls pz d k ws o g=AB ->
    (w5 i l e f sz ls pz ws o g (b3 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:ble sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (D1 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[f3,af] at h;simp only[w5,aq,af];rcases h with h1 | h2
  . left;unfold F2;simp only[Cp,g7,l4,m8] at h1
    by_cases hw:beq (lor j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B9 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:u8 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,B7,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m6,List.any_cons,bc,bq,p,ak,
             <- u,m8,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d8 AC g) (d8 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d8 AC g) (d8 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b3 (a::g)=lor (b3 g) a.s0:=by
     change a.s0|||b3 g=b3 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev H8 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (a:J) (pre:W J) (l:f0) (mid:W J) (pm1 pm0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O5 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (a:J) (pre:W J) (l:f0) (mid:W J) (pm1 pm0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (AA
    (i2 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))
    (AA (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AB (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev O4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (a:J) (pre:W J) (l:f0) (mid:W J) (pm1 pm0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA
    (AA (i2 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))
    (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev L4 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (a:J) (pre:W J) (l:f0) (mid:W J) (pm1 pm0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i2 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))) l mid pm1 pm0
abbrev L3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (a:J) (pre:W J) (l:f0) (mid:W J) (pm1 pm0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA (i2 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))) l mid pm1 pm0
abbrev U2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (l:f0) (pre:W J) (pre1 pre0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (H8 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev U3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (l:f0) (pre:W J) (pre1 pre0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (AA
    (AA (O4 ls doAnd doOr a pre rest [] pre1 pre0) (O5 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (H8 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev U4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac) (l:f0) (pre:W J) (pre1 pre0:ℕ):ac :=
 f0.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) AB (AA (L3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (L4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R7 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i7 ls a.tt b.tt (land a.tt b.tt)=AB ->
   p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) (land a.tt b.tt)=AB ->
   (k6 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e9 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i7 ls a.tt b.tt (lor a.tt b.tt)=AB ->
   u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) (lor a.tt b.tt)=AB ->
   (k6 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e9 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  B5 ls p u (f8 ws)=AB ->
   (i8 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have i:∀ x y:ℕ,ble x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold B5;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   H8 p u a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i2 (lor a.tt b.tt) fun tt=>u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) tt)) AB (i2 (land a.tt b.tt) fun tt=>p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) tt)=AB at h;rw[f3,f3,f7,f7,af,af] at h;simp only[k9,f1,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O5 ls p u a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f3,af] at h;simp only[k9,f1,aq,af];rcases h with h1 | h2
   . simp only[f7,g7,B7] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   O4 ls p u a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f3,f3,af,af] at h;simp only[k9,f1,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f7,g7] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f7] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Bs a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L4 ls u a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f3,af] at h;simp only[k9,f1,aq,af];rcases h with h1 | h2
   . simp only[f7,g7] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L3 ls p u a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f3,f3,af,af] at h;simp only[k9,f1,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f7,g7] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f7] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Bs a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   U2 p u (f8 g) d (c4 d) (b3 d)=AB ->
   (i8 v z o AB k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f3,af] at h;simp only[i8,f1,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   U3 ls p u (f8 g) d (c4 d) (b3 d)=AB ->
   (i8 v z o AB k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f3,af] at h;simp only[i8,f1,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g7] at h1
     by_cases zc:beq a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g7] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   U4 ls p u (f8 g) d (c4 d) (b3 d)=AB ->
   (i8 v z o AB k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f3,af] at h;simp only[i8,f1,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g7] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g7] at h
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB at h;rw[g7] at h
    by_cases zc:beq a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[f3,af] at h;simp only[i8,f1,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q8 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k6 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e9 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i7 ls a.tt b.tt (land a.tt b.tt)=AB /\
   q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) (land a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k6 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e9 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i7 ls a.tt b.tt (lor a.tt b.tt)=AB /\
   w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) (lor a.tt b.tt)=AB) :
  (i8 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   B5 ls q w (f8 ws)=AB:=by
 have n:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=AC:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold B5;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   H8 q w a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k9,f1,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i2 (lor a.tt b.tt) fun tt=>w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) tt)) AB (i2 (land a.tt b.tt) fun tt=>q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b3 d) (b3 e)) (b3 f) d e (f8 f) tt)=AB;rw[f3,f3,f7,f7,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f7] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O5 ls q w a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k9,f1,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f3,af];rcases h with (h1 | h2) | h3
   . left;simp only[f7,g7,B7];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Bo a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f7,g7,B7];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O4 ls q w a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k9,f1,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f7,g7];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Il a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f7] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L4 ls w a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,f1,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f3,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(p4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Bo a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f7,g7];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L3 ls q w a d (f8 g) e (lor (c4 d) (c4 e)) (lor (b3 d) (b3 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,f1,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f7,g7];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Il a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f7] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i8 z z2 p AB l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   U2 q w (f8 g) d (c4 d) (b3 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i8,f1,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f3,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i8 z z2 p AB l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   U3 ls q w (f8 g) d (c4 d) (b3 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i8,f1,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f3,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g7]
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
   (i8 z z2 p AB l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   U4 ls q w (f8 g) d (c4 d) (b3 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i8,f1,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f3,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g7]
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB;rw[g7]
    by_cases zj:beq a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[f3,af];simp only[i8,f1,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have x3:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xa:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- x3,<- xa];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma R0 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f0->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c4 h) d e (f9 ck h) tt =
   fAnd a b f (c4 h) (lor (b3 d) (b3 e)) (b3 h) d e (f8 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c4 h) d e (f9 ck h) tt =
   fOr a b f (c4 h) (lor (b3 d) (b3 e)) (b3 h) d e (f8 h) tt)
  (ws:W J) :
  x6 ls n o (f9 ck ws)=B5 ls fAnd fOr (f8 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have w:∀ d:W J,b3 d=lor (b3 d) (b3 []):=fun d=>by change b3 d=b3 d|||0;simp
 have z0:∀ a:J,a.s0=b3 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:e5):=e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:e5):=e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) AB (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:e5):=e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:e5):=e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:e5):=e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f9 ck g) e f=H8 fAnd fOr a d (f8 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f9,f8,H8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f9 ck g) e f=O5 ls fAnd fOr a d (f8 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f9,f8,O5] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f9 ck g) e f=O4 ls fAnd fOr a d (f8 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f9,f8,O4] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f9 ck g) e f=L4 ls fOr a d (f8 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f9,f8,L4] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f9 ck g) e f=L3 ls fAnd fOr a d (f8 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f9,f8,L3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (iF a ka d l [] i)) (f9 ck g) d i=U2 fAnd fOr (f8 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f9,f8,U2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f9 ck g) d i=U3 ls fAnd fOr (f8 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f9,f8,U3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f9 ck g) d i=U4 ls fAnd fOr (f8 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f9,f8,U4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold x6 B5;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma C5 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:e5) (tt:ℕ) :
  E4 j e d pz h ws a b i f k l g tt =
  p5 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold E4 p5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g7]
lemma C6 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:e5) (tt:ℕ) :
  E7 i k e d pz h ws a b j f l m g tt =
  p6 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold E7 p6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g7]
lemma E9 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:e5) (tt:ℕ) :
  Cr l e d pz h ws a ka b kb j f i k g tt =
  p5 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Cr
 cases ka<;>cases kb
 . exact C5 ..
 . simp[R1,p5,g7]
 . simp[R1,p5,g7]
 . rfl
lemma F1 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:e5) (tt:ℕ) :
  Cw i m e d pz h ws a ka b kb k f j l g tt =
  p6 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Cw
 cases ka<;>cases kb
 . exact C6 ..
 . simp[R2,p6,g7]
 . simp[R2,p6,g7]
 . rfl
lemma Ii (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:e5) :
  Bt g h e d ls pz f ws l1 =
  x6 ls (fun a _ b _=>E4 h e d pz f ws a b)
         (fun a _ b _=>E7 g h e d pz f ws a b) l1:=by
 unfold Bt x6;rfl
lemma Bd {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:e5} {tt:ℕ} :
  p5 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  p5 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold p5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g7]<;>tauto
lemma Be {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:e5} {tt:ℕ} :
  p6 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  p6 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold p6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g7]<;>tauto
abbrev e7 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 4) zc⟩
abbrev B2 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 i2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AC
   (i2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    i2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    i2 (xor zlo zhi) fun zs1 =>
    i2 (lor (lor (lor (c4 pre) (c4 mid)) (c4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA AC (i2 (land zlo zs1) fun zs0=>i2 (xor zs1 zs0) fun za0=>AA (j3 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i9 mid (m2 (f8 post)) fun m=>i9 pre m fun r=>k nw r) (j4 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i9 mid (m2 (f8 post)) fun m=>i9 pre m fun r=>k nw r) isOr) (AA (n7 tt ws) (n8 cell tt ws) isOr)
     AA (AA (AA (i2 (sub (sub pz0 a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (m0 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AB (AA AC (i2 (sub pz0 b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AB (AA AC (i2 (sub pz0 a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AB (AA AC (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma iM (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G0 m j d (shiftRight d 4) (b3 ws) ls pz l ws (f9 (fun _=>AC) ws)=AB ->
   (i8 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=AB:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=AB:=ble_eq.mpr (by omega);have ze:beq sz e=AC:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=AB:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=AC:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i7 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AB ->
   (if q then p6 m j d (shiftRight d 4) pz (beq (b3 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f9 ck' f) (lor a.tt b.tt)
    else p5 j d (shiftRight d 4) pz (beq (b3 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f9 ck' f) (land a.tt b.tt))=AB ->
   (k6 m j d AB e sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e9 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p5,p6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g3 h;rw[f3,f3,f3,af,af,af] at h;unfold k6
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    k4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g3 h1
     first | unfold K1 at h1 | unfold K4 at h1
     obtain ⟨hf,h1⟩:=g3 h1;simp only[k4] at hb
     (first | unfold j3 at h1 | unfold j4 at h1)
     simp only[l4,m9] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g3 h2;obtain ⟨hb,h2⟩:=g3 h2;simp only[k4] at hb
     first | unfold C9 at h2 | unfold D0 at h2
     obtain ⟨zh,h2⟩:=g3 h2;obtain ⟨u,h2⟩:=g3 h2;simp only[k4] at u;obtain ⟨r,h2⟩:=g3 h2;obtain ⟨hf,h2⟩:=g3 h2
     (first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,m9] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=A7 j (e7 d AC a b) a g i (f9 ck' f);simp only[e7,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=A7 j (e7 d AB a b) a g i (f9 ck' f);simp only[e7,↓reduceIte,m9] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g3 h3;obtain ⟨hb,h3⟩:=g3 h3;simp only[k4] at hb
     first | unfold C9 at h3 | unfold D0 at h3
     obtain ⟨zg,h3⟩:=g3 h3;obtain ⟨u,h3⟩:=g3 h3;simp only[k4] at u;obtain ⟨r,h3⟩:=g3 h3;obtain ⟨hf,h3⟩:=g3 h3
     (first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,m9] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=A7 j (e7 d AC a b) b g i (f9 ck' f);simp only[e7,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=A7 j (e7 d AB a b) b g i (f9 ck' f);simp only[e7,↓reduceIte,m9] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g3 h4;have z1:b3 ws=j:=beq_eq.mp zf
     first | unfold By at h4 | unfold Cb at h4
     obtain ⟨z0,h4⟩:=g3 h4;obtain ⟨y,h4⟩:=g3 h4;obtain ⟨hf,h4⟩:=g3 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j3 at h4 | unfold j4 at h4);simp only[l4,m9] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hc:=(Q2 (e7 d AC a b) a b g i f).symm;simp only[e7,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(Q2 (e7 d AB a b) a b g i f).symm;simp only[e7,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->p5 j d (shiftRight d 4) pz (beq (b3 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->p6 m j d (shiftRight d 4) pz (beq (b3 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   x6 ls fA fO (f9 ck' ws)=AB ->
    (i8 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[R0 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f9 ck' (m2 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f9 ck' (m2 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at z
  exact R7 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j6,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j6,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G0
 cases n:beq (b3 ws) j
 . rw[v8];dsimp only;rw[Iz]
   cases ws.filter (fun w=>!n0 (xor j (0|||(0&&&g0 ws)|||e8 ws)) w) with
   | nil =>
    rw[S6];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,E9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F1];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E9] at h;exact h) | (rw[C5] at h;exact Bd h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F1] at h;exact h) | (rw[C6] at h;exact Be h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E9] at h;exact h) | (rw[C5] at h;exact Bd h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F1] at h;exact h) | (rw[C6] at h;exact Be h))
     | cons u3 tl3 =>
      rw[Ii];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C5] at h;exact Bd h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C6] at h;exact Be h)
 . rw[S6];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma iK (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  K9 l j e (shiftRight e 4) (b3 ws) ls pz k ws (f9 (fun _=>AC) ws)=AB ->
   (i8 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AB:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AB:=beq_eq.mpr rfl;have v:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold K9
 cases beq (b3 ws) j
 . intro x
   rw[R0 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>I9 j e (shiftRight e 4) pz k ws a b y p g i (f9 (fun _=>AC) (m2 f)) tt)
    (fun a b y p _ _ g i f tt=>J1 l j e (shiftRight e 4) pz k ws a b y p g i (f9 (fun _=>AC) (m2 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at x
   refine R7 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[I9,J1] at h;simp only[j6] at h;obtain ⟨hb,h⟩:=g3 h;obtain ⟨z,h⟩:=g3 h;obtain ⟨m,h⟩:=g3 h;obtain ⟨n,h⟩:=g3 h;obtain ⟨hf,h⟩:=g3 h;simp only[k4] at hb m;rw[f3] at m
    (first | unfold j3 at h | unfold j4 at h);simp only[l4,m9] at h
    unfold k6
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k4,aq,bc,m6,m7,af,bq]
    first
    | (have hd:=P8 j (e7 e AC a b) g i (f9 (fun _=>AC) f);simp only[e7,ae,↓reduceIte,m9] at hd;rw[hd] at n)
    | (have hd:=P8 j (e7 e AB a b) g i (f9 (fun _=>AC) f);simp only[e7,↓reduceIte,m9] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[T2];unfold Cl;refine R7 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g3 h;rw[f3,af] at h;unfold k6
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k4]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g3 h1;simp only[k4] at hb;obtain ⟨m,h1⟩:=g3 h1;simp only[k4] at m;obtain ⟨n,h1⟩:=g3 h1;obtain ⟨hf,h1⟩:=g3 h1
      (first | unfold j3 at h1 | unfold j4 at h1);simp only[l4,j6] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
      first
      | (have hd:=Q6 j (e7 e AC a b) g i (f8 f);simp only[e7,ae,↓reduceIte,j6] at hd;rw[hd] at n)
      | (have hd:=Q6 j (e7 e AB a b) g i (f8 f);simp only[e7,↓reduceIte,j6] at hd;rw[hd] at n)
      rw[f3] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f3,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g3 h2;obtain ⟨z1,h2⟩:=g3 h2;obtain ⟨hf,h2⟩:=g3 h2
        (first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,j6] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(A8 (e7 e AC a b) a g i f).symm;simp only[e7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(A8 (e7 e AB a b) a g i f).symm;simp only[e7,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g3 h3;obtain ⟨z0,h3⟩:=g3 h3;obtain ⟨hf,h3⟩:=g3 h3
        (first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,j6] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(A8 (e7 e AC a b) b g i f).symm;simp only[e7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(A8 (e7 e AB a b) b g i f).symm;simp only[e7,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma iN (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L1 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f8 ws)=AB ->
   (i8 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AB:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have w:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i7 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AB ->
   B2 m n f d sz pz k ws l a b i j e=AB ->
   (k6 m n f AB d sz ls pz ws a b a.s1 b.s1 (lor (c4 i) (c4 j)) (e9 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[B2,ae,↓reduceIte] at g h;rw[f7] at h;obtain ⟨z,h⟩:=g3 h;rw[f7,f7,f7,f7,f3,f3,f3,af,af,af] at h;unfold k6
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    k4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g3 h1;obtain ⟨hf,h1⟩:=g3 h1;simp only[k4] at hb;rw[f7,f7] at h1;(first | unfold j3 at h1 | unfold j4 at h1);simp only[l4,j6] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g3 h2;simp only[k4] at hb;rw[f7] at h2;obtain ⟨y,h2⟩:=g3 h2;obtain ⟨hf,h2⟩:=g3 h2;rw[f7,f7] at h2;(first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,j6] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g3 h3;simp only[k4] at hb;rw[f7] at h3;obtain ⟨x,h3⟩:=g3 h3;obtain ⟨hf,h3⟩:=g3 h3;rw[f7,f7] at h3;(first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,j6] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f7] at h4;obtain ⟨q,h4⟩:=g3 h4;obtain ⟨hf,h4⟩:=g3 h4;rw[f7,f7] at h4;(first | unfold j3 at h4 | unfold j4 at h4);simp only[l4,j6] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g3 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L1
 exact R7 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[B2,f7,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[B2,f7,↓reduceIte] using h))
lemma hX (f i m g e k2:ℕ) (p:ac×i5) :
  k7 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (w3 i p.2.ws||(o4 f g e (succ (succ k2)) p).any
    (fun q=>k7 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold k7 o4;simp only[s,ae,↓reduceIte,aj,an,Q9];unfold S7;simp only[f3,T1,m8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g3 d;obtain ⟨o,d⟩:=g3 d;simp only[o,↓reduceIte,AP,bs]
     cases n:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:h9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:h9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Is f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[R3 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k7 o4;simp only[s,↓reduceIte,ai,ao,Q9];unfold T3;simp only[f3,T1,T2,Iy,m8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g3 d;have hle_all:h9 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AP,bs,af]
       have hneT:h9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (h9 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:h9 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (h9 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (h9 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (h9 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact iN f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Bw f g e (d8 AC p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (h9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact iM f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m8] using hb)
           . right;exact Bw f g e (d8 AC p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:h9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact iK f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m8] using hb)
         . right
           have y:AC=ble (succ (h9 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (h9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Bw f g e (d8 AC p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g3 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[R3 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma E2 (f d g i e k2:ℕ) (ps:W (ac×i5))
  (k:ps.all (fun p=>!w3 d p.2.ws)=AB)
  (j:(ps.flatMap (o4 f i e (succ (succ k2)))).all
   (fun q=>!k7 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!k7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w3 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:k7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=hX f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (o4 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Q4 (g d f h e k2:ℕ) (rs:W i5)
  (j:rs.all (fun s=>!w3 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>o4 g h e (succ (succ k2)) (AB,s))).all
   (fun q=>!k7 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!k7 g d f h e (succ (succ (succ k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=E2 g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g1 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def w6 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g1 l)) d) d&&beq (d8 (!beq l.length (k+1)) l) f&&(if beq l.length k then m0 f l else AB)
end FastEval
section Soundness
def K6 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,d7 x l<=1/\(d7 x l=1->P l)
structure e6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t1 pairs w.tt
 hhi:w.hi=t0 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:K6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:K6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o2 lanes.length^^^w.c
lemma n6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:e6 M e d w) :
  K6 w.c d.length (fun l=>g5 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ t8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Cm i g;refine ⟨h1,fun he=>(v6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,u0,t9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n1 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u0,t9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma x0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,u0,t9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma fY {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma jI {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e6 M e d a) (hb:e6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,jE]
 . rw[ha.hhi,hb.hhi,iV]
 . refine ⟨t8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Cm u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v4 ha.hb.1,fun l hl=>?_⟩;rw[v7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4,uP (h2 he).1,vP (h2 he).2,cm]
lemma jX {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e6 M e d a) (hb:e6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,jV]
 . rw[ha.hhi,hb.hhi,jK]
 . refine ⟨v4 ha.ha.1,fun l hl=>?_⟩;rw[v7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Cm u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u4];rcases h2 he with h | h
   . rw[uP h,bl,A9 (by rw[bn,cm])]
   . rw[vP h,A9 (by rw[bn,cm])]
lemma jJ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,jF (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,iW (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,u0,t9]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J4 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J4 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma gT {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e6 M o e a) (hb:e6 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=d7 pz l)
  (v:∀ l < e.length,d7 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),e6 M o e w->∀ l < e.length,¬(d7 w.a l=1/\d7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Ix (Bp _) (n6 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Ix (Bp _) (n6 hb).1;have x:a.c < 32^e.length:=(n6 ha).1;have hbc_lt:b.c < 32^e.length:=(n6 hb).1
 have j:=Bf e.length pz (a.c&&&b.c) m (v4 x) (fun l hl=>by
  rw[v7];have:=v l hl;have:=((n6 ha).2 l hl).1;have:=((n6 hb).2 l hl).1;have:=(S9 (by omega:d7 a.c l<=1) (by omega:d7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i6,j0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=t8 (v4 ha.ha.1) (v4 hb.ha.1);have k:zc < 32^e.length:=t8 (t8 ha.ha.1 hb.ha.1) (v4 ha.hb.1)
   have f:∀ l < e.length,d7 d l<=1/\d7 d l+d7 (a.c&&&b.c) l=d7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=gA h1 h2 h3 h4 h5 h6
    have t:d7 a.nc l=1^^^(d7 a.a l|||d7 a.b l):=by
     rw[ha.hnc,ha.hc,K0,I6 _ _ hl,p9]
    have s:d7 b.nc l=1^^^(d7 b.a l|||d7 b.b l):=by
     rw[hb.hnc,hb.hc,K0,I6 _ _ hl,p9]
    have z:d7 a.c l=d7 a.a l|||d7 a.b l:=by rw[ha.hc,p9]
    have y:d7 b.c l=d7 b.a l|||d7 b.b l:=by rw[hb.hc,p9]
    simpa[d,zc,p9,v7,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ik e.length _ _ i.1 h.1 (fun l hl=>by
    change d7 (pz - d) l=d7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=t8 (v4 ha.hb.1) (v4 hb.hb.1);have k:zc < 32^e.length:=t8 (v4 ha.ha.1) (t8 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,d7 d l<=1/\d7 d l+d7 (a.c&&&b.c) l=d7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=gJ h1 h2 h3 h4 h5 h6
    have t:d7 a.nc l=1^^^(d7 a.a l|||d7 a.b l):=by
     rw[ha.hnc,ha.hc,K0,I6 _ _ hl,p9]
    have s:d7 b.nc l=1^^^(d7 b.a l|||d7 b.b l):=by
     rw[hb.hnc,hb.hc,K0,I6 _ _ hl,p9]
    have z:d7 a.c l=d7 a.a l|||d7 a.b l:=by rw[ha.hc,p9]
    have y:d7 b.c l=d7 b.a l|||d7 b.b l:=by rw[hb.hc,p9]
    simpa[d,zc,p9,v7,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ik e.length _ _ i.1 h.1 (fun l hl=>by
    change d7 (pz - d) l=d7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma eB {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e6 M e d a) (hb:e6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   d7 (a.c&&&b.c) l<=d7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v7,p9]
 . exact eQ h1 h2 h3 h4
 . exact fD h1 h2 h3 h4
lemma iR (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma jH (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g6 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g6,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F4 (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma iE (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E3 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,e6 M e i w)
  (h:j2 (f2 M) (g6 M) f nu zs (ws.map J.tt).toFinset) :
  d8 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=dR (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (iR M e[r].1 e[r].2) (jH M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[n1 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f1 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[n1 (k w hw)] at j;simp[hr] at j
lemma Bj {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,e6 M d f w)
  (h:j2 (f2 M) (g6 M) e 0 zs (ws.map J.tt).toFinset) :
  d8 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=dS (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (F4 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n5 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f1 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[n5 (i w hw)] at g;simp[hr] at g
lemma C7 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,e6 M d g w)
  (h:j2 (f2 M) (g6 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d8 AC ws=2^d.length - 1:=by
 have f:=p3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Bi (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (F4 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f1 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[n5 (l w hw)] at i;simp[hr] at i
lemma Ba {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j2 (f2 M) (g6 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Bi (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (F4 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F4 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F4 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases iE M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Bi (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (F4 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Id {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,e6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  m0 (2^e.length - 1) ws=AB:=by
 rw[J8,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e8 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i6,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,l.1,l.2]
  have k:(e8 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I7 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i6,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[x0 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,m.1,m.2]
  have k:(e8 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I7 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold n0;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[fH,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold y4;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold y4;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[x0 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(y4 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold y4 at n;split_ifs at n
       . rw[n1 (h w hw)] at n;simp[hr] at n
       . rw[x0 (h w hw)] at n;simp[hr] at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
lemma Bg {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,e6 M f l w)
  (h:j2 (f2 M) (g6 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  m0 (2^f.length - 1) ws=AB:=by
 have g:=p3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C7 hp m j h (Nat.le_refl _) (by omega);refine Id ws j (ws.map J.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m5,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[n5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Ba hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Id ws j R S hR hS n q
lemma fI {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,e6 M d p w)
  (h:j2 (f2 M) (g6 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d8 AB r) nw.s0) (2^d.length - 1) ||
   beq (lor (d8 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=p3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=C7 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m5,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[n5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Ba hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d8 AB r).testBit i=AC:=fun i hi=>by
  rw[m5];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[j0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n5 e];simp[hi,m,l]
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n5 e];simp[hi]
 . right;apply aw;intro i;rw[j0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[x0 e];simp[hi,m,l]
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[x0 e];simp[hi]
lemma Ir {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e6 M d s w)
  (h:j2 (f2 M) (g6 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  C0 (2^d.length - 1) (d8 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=p3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=C7 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m5,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[n5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Ba hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d8 AB r).testBit i=AC:=fun i hi=>by
  rw[m5];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   lor (lor (d8 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[j0,j0,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n5 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n5 f];simp[hi,p,o]
        . left;left;rw[m5,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[x0 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[x0 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m5,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[x0 e,x0 f];simp[hi]
    . rw[x0 e,n5 f];simp[hi]
    . rw[n5 e,x0 f];simp[hi]
    . rw[n5 e,n5 f];simp[hi]
 unfold C0;simp only[f3,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Bk {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j2 (f2 M) (g6 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  w4 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q5 j h;simp[w4,ha]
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
     simp only[f2,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w4,f3,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w4,f3,af,beq_eq,i6];left;rw[h1,h2,bo,<- he]
       . simp only[w4,f3,af,beq_eq,j0];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q5 j hs';simp only[g6,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BT] using this.symm
     simp[w4,f3,hx,t]
lemma Im {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xc:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xa:e≠0) (x3:e≠M)
  (h:j2 (f2 M) (g6 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  z3 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Bk xc h h1
   cases ws with
   | nil=>simp[w4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[z3,w4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w4,f3,af,beq_eq] at zw;simp only[z3,f3,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p3 h;rw[bR xc,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xu:∃ za o s1 h7,
      za.toNat+o.toNat<=nb.toNat /\
      r7 (f2 M) (g6 M) za (ws.map J.tt).toFinset z1 s1 /\
      r7 (f2 M) (g6 M) o s1 z2 h7/\h7={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨h7,⟨zj,zd⟩ | ⟨xt,zj,zd⟩⟩⟩ | ⟨xv,hs1,⟨h7,⟨zj,zd⟩ | ⟨xt,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,h7,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,h7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,h7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,h7,by cases nb<;>simp at xv xt,hs1,zj,zd⟩
    obtain ⟨za,o,s1,h7,zh,⟨A1,d,z,xj,hs0,rfl⟩,⟨A2,zr,s,xi,hs1,rfl⟩,zd⟩:=xu;have xq:z2 ∉ zr:=fun hm=>xi (hs1 ▸ bw _ hm)
    have xs:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xq,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xs;have hz2g:z2=e:=AS (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xj (hs0 ▸ bw _ hm)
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
      rcases z with ⟨a,rfl,zc⟩;have xr:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xr] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xr ▸ zu x (by simp));simp only[f2,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xa (h.trans (f ▸ zb.1))
         . exact x3 (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xa (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact x3 (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xc).1
     have xg:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xg] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xe:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[f2,bi,bh,bj] at zc;rcases xe with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[f2,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[z3,f3,af,beq_eq,i6,j0];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        rcases s with ⟨u,rfl,l⟩;have xh:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xh] at h1;have:=congrArg (M^^^·) h1;simpa[<- BT] using this.symm
        simp only[z3,f3,af,beq_eq,i6,j0,t6];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xo:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[f2,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[z3,f3,af,beq_eq,i6,j0,t6];rcases xo with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xa (h.trans (f ▸ zb.1))
          . exact x3 (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xa (h.trans (f ▸ zb.1))
          . exact x3 (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xc;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xf:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xf,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xl:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xl;omega
       . rcases s with ⟨u,rfl,_⟩;have xm:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xm;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xm:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xm;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xl:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xl;omega
       obtain ⟨c,xk⟩:=Finset.card_eq_one.mp zp;subst xk
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xf];ext q;simp only[AT,bh,bj];tauto
       have xp:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xn:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xb:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xp
         | exact absurd rfl xn
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[f2,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[z3,f3,af,beq_eq,i6,j0]
       have xd:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xb with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xd x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xd x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xd x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xd x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def i1 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d7 w.c l).sum
lemma eI {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,e6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i1 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g5 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[i1]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n6 g).2 l hl;simp only[i1,bL,da,AG,AR]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g5 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g5 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold i1 at iht;omega
  . have n:d7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def r8 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d7 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (f2 e) (g6 e) u un (f e) av /\
   (∀ w ∈ ws,k5 e av (w.tt&&&e)) /\
   d7 pz l+lb_l+i1 ws l=16+u+k
lemma eT {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:r8 d e k nu2 pz ws) (hle:f<=nu2) :
  r8 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E5 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,e6 M n d w)
  (j:r8 avM_fn d k nu pz ws)
  (z0:j2 (f2 M) (g6 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g2 d.length=g2 d.length:=by
 rw[v5 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,k5 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ht f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Iq r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (J7 g (by omega) z)
 have hfc:=eI z2 y hl;omega
lemma eE {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i5),
   (c ∈ k6 k m i d g sz ls pz ws a b (f1 d a) (f1 d b)
      (lor e (d8 d l1)) (e9 l (l1.reverse++j) f) f AC \/
    c ∈ k6 k m i d g sz ls pz ws a b (f1 d a) (f1 d b)
      (lor e (d8 d l1)) (e9 l (l1.reverse++j) f) f AB) ->
   c ∈ k9 k m i d g sz ls pz ws a (f1 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k9,bp,List.reverse_nil,B4,j0,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k9,bp];right;apply ih (y::j) (lor e (f1 d y)) f c;simpa[be,bd,o7,j0,bk] using hc
lemma eF {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i5),
   (c ∈ k6 j k h d g sz ls pz ws a b (f1 d a) (f1 d b)
      (lor (lor e (d8 d l0)) (d8 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ k6 j k h d g sz ls pz ws a b (f1 d a) (f1 d b)
      (lor (lor e (d8 d l0)) (d8 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ i8 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i8,bp,List.reverse_nil,B4,j0,cs] at hc ⊢;left;exact eE l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i8,bp];right;apply ih (y::i) (lor e (f1 d y)) l1 f c;simpa[be,bd,o7,j0,bk] using hc
lemma fN {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i5),
   c ∈ F2 i j g f sz ls pz ws a (lor d (d8 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w5,bp,List.reverse_nil,B4,j0,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o7,f1,j0,bk] using hc
lemma Ja {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):i1 l1 l=i1 l2 l :=
 (hp.map _).sum_eq
lemma dQ {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:e6 M zh e a) (n:e6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:r8 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=d7 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,AC=>z0
   | true,AC=>z0 - a.c
   | false,AB=>z0 - b.c
   | true,AB=>(z0 - a.c) - b.c
  let xa:=match z2,z1 with
   | false,AC=>nw::r
   | true,AC=>nw::a::r
   | false,AB=>nw::b::r
   | true,AB=>nw::a::b::r
  r8 y e k nu pz' xa /\
  (z0 < 32^e.length/\∀ l < e.length,d7 z0 l<=30 /\
   d7 z0 l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l):=by
 have g:=n6 j;have h:=n6 n;have zn:a.c&&&b.c < 32^e.length:=v4 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t8 (t8 j.ha.1 n.ha.1) (v4 j.hb.1)
  . exact t8 (v4 j.ha.1) (t8 j.hb.1 n.hb.1)
 have z:∀ l < e.length,d7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v7,p9]
  . exact fU h1 h2 h3 h4
  . exact fZ h1 h2 h3 h4
 have zg:∀ l < e.length,d7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S9 h1 h2).1
 have zm:=Bf e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m4 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x3:=eB j n m
 have d:∀ l < e.length,d7 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=d7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d7 ((pz+(a.c&&&b.c)) - nw.c) l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:d7 (a.c&&&b.c) l<=d7 nw.c l:=by rw[zd];exact x3 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (f2 zo) (g6 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k5 zo av' (w.tt&&&zo)) /\
    d7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i1 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=d7 a.c l+d7 b.c l+i1 r l:=by
   rw[Ja v l];simp only[i1,bL,da];omega
  have hsum_nwr:i1 (nw::r) l=d7 nw.c l+i1 r l:=by
   simp only[i1,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:d7 a.c l=0/\d7 b.c l=0
  . rcases Ig av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ic zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:d7 (a.c&&&b.c) l=0:=by rw[v7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ie zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:d7 (a.c&&&b.c) l=0:=by rw[v7,t.1,t.2];rfl
        omega
  . have zs:d7 a.c l=1\/d7 b.c l=1:=by omega
    have za:k5 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v6 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u4,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bo,bn,cm];exact f b p
         . rw[u4,h1,bl,A9 (by rw[bn,cm])];right;left;rfl
     . rcases (v6 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u4,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bn,cm];exact f a q
         . rw[u4,h1,A9 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(fT zz zy).2 zs;rw[v7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::b::r) l=d7 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::a::r) l=d7 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m4 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i1 (nw::a::b::r) l=d7 a.c l+d7 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma dX {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:e6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g6 M a.tt)
  (v:ws.Perm (a::r))
  (n:r8 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=d7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  r8 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,d7 z l<=30/\d7 z l=d7 pz l - d7 a.c l):=by
 have g:=n6 zd
 have e:=m4 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (f2 z1) (g6 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k5 z1 av' (w.tt&&&z1)) /\
    d7 (pz - a.c) l+lb_l+i1 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=d7 a.c l+i1 r l:=by
   rw[Ja v l];simp only[i1,bL,da]
  have hsum_nwr:i1 (nw::r) l=d7 a.c l+i1 r l:=by
   simp only[i1,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:d7 a.c l=0
  . rcases Ih (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ic t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,If t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':d7 a.c l=1:=by omega
    have q:k5 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J4 (y _ zb)];rcases (v6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m4 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i1 (nw::a::r) l=d7 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Bh {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,e6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w5 M (2^d.length - 1) i g sz ls pz ws n f (b3 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    D1 M (2^d.length - 1) i (b3 ws) ls pz e l ws n f=AB:=by
 have z:ble sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w5,aq,af] at h;change AA (motive:=fun _=>ac) (D1 M (2^d.length - 1) i (b3 ws) ls pz e l ws m (a::f)) AB _=AB;rw[f3,af];rcases h with h1 | h2
  . left;unfold F2 at h1
    cases hp':B9 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':u8 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m6,List.any_cons,bc,bq,z,ak,<- ze,m8,af] at h1;simp only[Cp,g7,B7,l4,m8]
    have p:beq (lor (d8 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d8 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m5,n1 o]
      have h1:ws.any (fun w=>(f1 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n5 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d8 AC f) (d8 AC m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d8 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[j0,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- j0,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d8 AC ws|||a.s1=((d8 AC f|||d8 AC m)|||a.a0)|||a.s0:=by
         rw[y,B0,Bu,o7,<- fY o];apply aw;intro j;simp only[au,f1]
         cases (d8 AC f).testBit j<;>cases (d8 AC m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b3 (a::f)=lor (b3 f) a.s0:=by
     change a.s0|||b3 f=b3 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma P9 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=d7 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,d7 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,d7 c l<=1)
  (h1:beq (land (sub pz δ) (g2 L)) (g2 L)=AB)
  (h2:beq (land (sub (sub pz δ) c) (g2 L)) (g2 L)=AB) :
  beq (land (sub pz c) (g2 L)) (g2 L)=AB:=by
 have d:=m4 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=d7 (pz - δ) l :=
  (v5 L (pz - δ) d.1).mp (by simpa[i6,beq_eq] using h1)
 have f:=m4 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=d7 (pz - δ - c) l :=
  (v5 L (pz - δ - c) f.1).mp (by simpa[i6,beq_eq] using h2)
 have e:=m4 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v5 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Ij {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,d7 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,d7 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,d7 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,d7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,d7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[j0,i6,p9,v7];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S8 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:e6 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,d7 w.nc l<=1:=by
 have hc:=n6 hw;have h1:o2 d.length < 32^d.length:=Bp d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K0,I6 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases d7 w.c l<;>decide
lemma Hz {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,e6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b3 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b3 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[j0,i6,t6,au,ar,ay] at g;rw[<- g]
 cases d:(b3 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b3 ws).testBit r=AB:=by
     rw[m8,m5,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b3 ws).testBit r=AB:=by
     rw[m8,m5,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i6,j0,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma fR {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e6 M d e a) (hb:e6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i6,j0,t6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma fS {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e6 M d e a) (hb:e6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i6,j0,t6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R5 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e9 e f d):w ∈ ws:=by
 rw[g];unfold e9 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Q3 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,e6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d8 AC (e7 guard isOr a b::k::e9 i j h)=2^d.length - 1) :
  b3 ws=2^d.length - 1:=by
 rw[m8];have ha:e6 M d f a:=l a (g ▸ by simp)
 have hb:e6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m5]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d8 AC (e7 guard isOr a b::k::e9 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m5,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases fR ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R5 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n5 (l w hw)];simp[hr]
lemma dJ (ws:W J) (r:ℕ) :
  (e8 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e8,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e8,au,ar,af,ah,Ca,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E0 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,e6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e9 k l d)
  (v:n0 ((2^e.length - 1)^^^e8 ws) w=AC) :
  m0 (2^e.length - 1) (e7 n p a b::i::e9 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:e6 M e q a:=zh a (z ▸ by simp)
 have hb:e6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R5 z t;have s:e6 M e q w:=zh w zc
 have j:(a::b::e9 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e9 k l d) ws:=by
   rw[z];unfold e9;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e9 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e7 n p a b::i::e9 k l d
 have za:∀ r,w.s1.testBit r=AB->(e8 ws).testBit r=AC->(e8 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e8 g).testBit r=AB:=by cases h:(e8 g).testBit r<;>simp_all
  rw[dJ] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>I7 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e7 n p a b).s1.testBit r=AC:=by
   cases h:(e7 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases fS ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e7 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e9 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R5 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R5 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:n0 (o^^^e8 g) w=AC:=by
  unfold n0 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    beq (land (o^^^e8 ws) f) 0=AC->beq (land (o^^^e8 g) f) 0=AC:=by
   intro f zu zm;have zs:land (o^^^e8 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e8 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e8 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i6,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n1 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e8 g)&&&f).testBit r=AC:=by rw[<- i6,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e8 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[J8]
 have zf:g.all (n0 (o^^^e8 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma E6 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e9 e f d:=by
 rw[g] at hw;unfold e9;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Hu {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma eS {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e9 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E6 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E6 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Hu g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Hu g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma eR {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e9 k l i,P w=AB:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E6 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E6 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,E6 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma fW {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,e6 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=d7 pz l)
  (xj:succ sz=j) :
  (i8 M (2^zd.length - 1) (g2 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   G0 M (2^zd.length - 1) (g2 n.length) (shiftRight (g2 n.length) 4) (b3 ws) ls pz t ws (f9 (fun _=>AC) ws)=AB:=by
 let e:=g2 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=AB:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=AB:=ble_eq.mpr (by omega);have xb:beq sz j=AC:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xa:beq (succ sz) j=AB:=beq_eq.mpr xj;have x3:beq (succ (succ sz)) j=AC:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((m0 k (e7 e m a b::a::e9 g i d)=AB \/
    m0 k (e7 e m a b::b::e9 g i d)=AB)->f a b=AB) ->
   (k6 M k e AB j sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e9 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i7 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   (if m then p6 M k e (shiftRight e 4) pz (beq (b3 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f9 ck' d) (lor a.tt b.tt)
    else p5 k e (shiftRight e 4) pz (beq (b3 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f9 ck' d) (land a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,d7 a.c l<=1:=⟨(n6 q).1,fun l hl=>((n6 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,d7 b.c l<=1:=⟨(n6 p).1,fun l hl=>((n6 p).2 l hl).1⟩;have hδ_and:=Ij ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S8 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S8 q);have hδ_or:=Ij ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S8 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S8 q)
  cases m<;>(
   unfold k6 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xb,xa,x3,
    aj,ak,an,ao,ap,k4] at h
   first
   | (
    cases u:i7 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (
    cases u:i7 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n8 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨u,?_⟩;simp only[p5,p6,ae,↓reduceIte];apply g4 z;rw[f3,f3,f3,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k4] at hb;apply g4 hb
     first | unfold K1 | unfold K4
     apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,m9];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xf:f a b=AB:=zk (inl (by simpa[e7] using zg))
     have xl:ck a=AB:=by
      first
      | exact P9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g4 (by simp[xf,xl]);simp only[<- k4] at hb;apply g4 hb
     first | unfold C9 | unfold D0
     apply g4 zx;simp only[<- k4] at zq;apply g4 zq
     first
     | (have hd:=A7 k (e7 e AC a b) a g i (f9 ck' d);simp only[e7,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=A7 k (e7 e AB a b) a g i (f9 ck' d);simp only[e7,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g4 zg;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,m9];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xf:f a b=AB:=zk (inr (by simpa[e7] using zg))
     have xk:ck b=AB:=by
      first
      | exact P9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g4 (by simp[xf,xk]);simp only[<- k4] at hb;apply g4 hb
     first | unfold C9 | unfold D0
     apply g4 zv;simp only[<- k4] at zq;apply g4 zq
     first
     | (have hd:=A7 k (e7 e AC a b) b g i (f9 ck' d);simp only[e7,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=A7 k (e7 e AB a b) b g i (f9 ck' d);simp only[e7,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g4 zg;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,m9];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(Q2 (e7 e AC a b) a b g i d).symm;simp only[e7,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Hz AC za zn zm (beq_eq.mp zl);have zo:beq (b3 ws) k=AB:=beq_eq.mpr y;apply g4 zo;unfold By;apply g4 zw;rw[y] at zl;apply g4 zl)
     | (have hc:=(Q2 (e7 e AB a b) a b g i d).symm;simp only[e7,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Hz AB za zn zm (beq_eq.mp zl);have zo:beq (b3 ws) k=AB:=beq_eq.mpr y;apply g4 zo;unfold Cb;apply g4 zw;rw[y] at zl;apply g4 zl)
     apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,m9];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (m0 k (e7 e m a b::a::e9 g i d)=AB \/
     m0 k (e7 e m a b::b::e9 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,p5 k e (shiftRight e 4) pz (beq (b3 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,p6 M k e (shiftRight e 4) pz (beq (b3 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (i8 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   x6 ls fA fO (f9 ck' ws)=AB:=by
  intro ck' f fA fO zk xn xm v
  rw[R0 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f9 ck' (m2 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f9 ck' (m2 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
  exact Q8 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j6,ae,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j6,↓reduceIte] using xm a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G0 M k e (shiftRight e 4) (b3 ws) ls pz t ws (f9 (fun _=>AC) ws)=AB;unfold G0
 cases zb:beq (b3 ws) k
 . rw[v8];simp only[BR,Nat.zero_and,t6];rw[Iz]
   cases hf:ws.filter (fun w=>!n0 (k^^^e8 ws) w) with
   | nil =>
    rw[S6];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F1];exact id) v
   | cons u1 xi =>
    cases xi with
    | nil =>
     have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (m0 k (e7 e m a b::a::e9 g i d)=AB \/
        m0 k (e7 e m a b::b::e9 g i d)=AB)->(beq a.tt u1.tt||beq b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!n0 (k^^^e8 ws) w):=by rw[hf];simp
      have zs:=E6 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:n0 (k^^^e8 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E0 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E0 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xe
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E9,C5];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F1,C6];all_goals exact id) v
    | cons u2 xh =>
     cases xh with
     | nil =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m0 k (e7 e m a b::a::e9 g i d)=AB \/
         m0 k (e7 e m a b::b::e9 g i d)=AB)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xg;obtain ⟨w,zi,zp⟩:=eS ze o (fun w=>!n0 (k^^^e8 ws) w) hf xg;have zh:n0 (k^^^e8 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[E0 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E0 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xd
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E9,C5];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F1,C6];all_goals exact id) v
     | cons u3 tl3 =>
      have xc:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m0 k (e7 e m a b::a::e9 g i d)=AB \/
         m0 k (e7 e m a b::b::e9 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=eR ze o (fun w=>!n0 (k^^^e8 ws) w) hf;have zh:n0 (k^^^e8 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[E0 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E0 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Ii];exact r (fun _=>AC) (fun _ _=>AC) _ _ xc (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C5];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C6];exact id) v
 . rw[S6];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma fV {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,e6 M n za w) :
  (i8 M (2^n.length - 1) guard AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   K9 M (2^n.length - 1) guard (shiftRight guard 4) (b3 ws) ls pz m ws (f9 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=AB:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=AB:=beq_eq.mpr rfl;have x:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold K9
 cases z1:beq (b3 ws) l
 . rw[R0 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>I9 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f9 (fun _=>AC) (m2 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J1 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f9 (fun _=>AC) (m2 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
   refine Q8 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k4] at h
    first
    | (
     cases e:i7 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (
     cases e:i7 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold I9 | unfold J1
    simp only[j6];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k4] at hb;apply g4 hb;apply g4 g;simp only[<- k4] at o;rw[<- f3] at o;apply g4 o
      first
      | (have hd:=P8 l (e7 guard AC a b) i j (f9 (fun _=>AC) f);simp only[e7,ae,↓reduceIte,m9] at hd;rw[<- hd] at p)
      | (have hd:=P8 l (e7 guard AB a b) i j (f9 (fun _=>AC) f);simp only[e7,↓reduceIte,m9] at hd;rw[<- hd] at p)
      apply g4 p;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,m9];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b3 ws=l:=by
       first
       | exact Q3 z0 z (inl rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e7] using k))
       | exact Q3 z0 z (inl rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b3 ws=l:=by
       first
       | exact Q3 z0 z (inr rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e7] using k))
       | exact Q3 z0 z (inr rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[T2];unfold Cl;refine Q8 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k4] at h
    first
    | (
     cases e:i7 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (
     cases e:i7 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g4 g;rw[f3,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k4] at hb;apply g4 hb;simp only[<- k4] at o;rw[<- f3] at o;apply g4 o
      first
      | (have hd:=Q6 l (e7 guard AC a b) i j (f8 f);simp only[e7,ae,↓reduceIte,j6] at hd;rw[<- hd] at p)
      | (have hd:=Q6 l (e7 guard AB a b) i j (f8 f);simp only[e7,↓reduceIte,j6] at hd;rw[<- hd] at p)
      apply g4 p;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,j6];exact hn
    . right;rw[f3,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(A8 (e7 guard AC a b) a i j f).symm;simp only[e7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(A8 (e7 guard AB a b) a i j f).symm;simp only[e7,↓reduceIte] at hc;rw[<- hc] at k)
      apply g4 k;apply g4 zd;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,j6];exact hn
    . right;rw[f3,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(A8 (e7 guard AC a b) b i j f).symm;simp only[e7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(A8 (e7 guard AB a b) b i j f).symm;simp only[e7,↓reduceIte] at hc;rw[<- hc] at k)
      apply g4 k;apply g4 zc;apply g4 hf;(first | unfold j3 | unfold j4);simp only[l4,j6];exact hn)
lemma fX (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i8 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   L1 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f8 ws)=AB:=by
 have v:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AB:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have x:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k6 i o e AB d sz ls pz ws a b a.s1 b.s1 (lor (c4 j) (c4 k)) (e9 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i7 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   B2 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k6 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,k4] at h
   first
   | (
    cases f:i7 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (
    cases f:i7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n8 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨f,?_⟩;simp only[B2,ae,↓reduceIte];rw[f7];apply g4 n;rw[f7,f7,f7,f7,f3,f3,f3,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k4] at hb;apply g4 hb;apply g4 hf;rw[f7,f7]
     (first | unfold j3 | unfold j4);simp only[l4,j6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- k4] at hb;apply g4 hb;rw[f7];apply g4 z;apply g4 hf;rw[f7,f7]
     (first | unfold j3 | unfold j4);simp only[l4,j6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- k4] at hb;apply g4 hb;rw[f7];apply g4 y;apply g4 hf;rw[f7,f7]
     (first | unfold j3 | unfold j4);simp only[l4,j6];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f7];apply g4 r;apply g4 hf;rw[f7,f7]
     (first | unfold j3 | unfold j4);simp only[l4,j6]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g4 z1 hn)
 unfold L1
 exact Q8 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[B2,f7,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[B2,f7,↓reduceIte] using hd⟩)
lemma fQ {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i5)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,e6 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=d7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w3 target st0.ws||(o4 M (2^pairs.length - 1) (g2 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k7 M target f (2^pairs.length - 1) (g2 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   k7 M target f (2^pairs.length - 1) (g2 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:ble (h9 st0.ws) (succ (succ (k+2)))=AB:=by
  rw[x8];exact ble_eq.mpr t
 cases nb
 . unfold k7 o4;simp only[ae,↓reduceIte,aj,an,Q9];unfold S7;simp only[g7,B7,T1,m8,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d8 AC st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:beq (h9 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:h9 st0.ws<=succ (k+2):=by
          rw[x8] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Is M (2^pairs.length - 1) (g2 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[R3 M (2^pairs.length - 1) (g2 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k7 o4;simp only[↓reduceIte,ai,ao,Q9];unfold T3;simp only[g7,B7,T1,T2,Iy,m8,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (h9 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:h9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[x8] at s
       cases j:beq (h9 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[x8,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (h9 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[x8,beq_eq.mpr he] at i;cases i
           have x:succ (h9 st0.ws) < succ (k+2):=by rw[x8];omega
           rcases d with hb | hu
           . left;exact fX M (2^pairs.length - 1) (g2 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m8];exact Bh (g2 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[x8];omega) (ble_eq.mpr (by rw[x8];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (h9 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m8];exact fW (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m8];exact Bh (g2 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[x8];omega) (ble_eq.mpr (by rw[x8];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:h9 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m8];exact fV (g2 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=ble (succ (h9 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (h9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m8];exact Bh (g2 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d8 AC st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[R3 M (2^pairs.length - 1) (g2 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma gW {M y:ℕ} {xg:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xm:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (y&&&p.1) (p.2 - 1) 1 (xg p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (ye:(ws.map J.tt).Nodup) (ya:∀ w ∈ ws,e6 M n f w)
  (xw:r8 xg f (k+3) nb.toNat pz ws)
  (ud:n9 (f2 M) (g6 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (v2:zs.length<=k+3) (vk:ws.map J.tt≠[y]) :
  ∃ (c:i5) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d8 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ i8 M (2^n.length - 1) (g2 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ i8 M (2^n.length - 1) (g2 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ w5 M (2^n.length - 1) (g2 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e6 M n f w) /\
    r8 xg f (k+2) nb'.toNat c.pz c.ws /\
    n9 (f2 M) (g6 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uy:=o6 ud
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q5 ye ud;exact absurd (by simp[hx]) vk
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=g2 f.length
  have xu:∀ l < f.length,16<=d7 pz l :=
   (v5 f.length pz xw.1).mp (E5 xm ye ya xw uy v2)
  have hle':zs'.length<=k+2:=by simp only[bg] at v2;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j2 (f2 M) (g6 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,e6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ B8 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold B8;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Bg hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C7 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ud with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,us,rfl,hz⟩,xz,xn,hs,rfl⟩,zl⟩ |
            ⟨vh,⟨A,g,⟨a_tt,rfl,hz⟩,xz,xn,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xq:z ∉ g:=fun hm=>xn (hs ▸ bw _ hm);have xi:=p3 zx;rw[bv xq] at xi;have y2:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have ur:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yn,rfl⟩:=az.mp y2;obtain ⟨wb,ym,rfl⟩:=az.mp ur;have uu:wa≠wb:=fun he=>us (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (f2 M) (g6 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,e6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d8 d m=z0) ->
      ∃ c ∈ i8 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e6 M n f w) /\
        r8 xg f (k+2) nu_out c.pz c.ws /\
        n9 (f2 M) (g6 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t un xh u3 hz' uc xe uq;have q:=o6 xe;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xh];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xf:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp ye;have xl:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xf).1 (ch _ hm);have yk:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xf).2).1;have xc:(r.map J.tt).Nodup:=(bf.mp (bf.mp xf).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xf).1 (by simp[he]);have uk:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e6 M n f a:=ya a (ze.mem_iff.mpr (by simp));have xb:e6 M n f b:=ya b (ze.mem_iff.mpr (by simp));have xa:∀ w ∈ r,e6 M n f w:=fun w hw=>ya w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have up:u8 M z ws=AB :=
      Iw z2.2.1 z2.2.2 (fun hm=>xn (aF.mpr hm))
     have um:i7 ls a.tt b.tt z=AB:=jG ls a.tt b.tt z uc
     have uw:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=uw;let yr:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yw:=if e then a.hi|||b.hi else a.hi&&&b.hi;let yd:=yr^^^yw;let yq:=yr&&&yd;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vc:=yd^^^yq;let znc:=o2 f.length^^^zc;let nw:J:=⟨z,yr,yw,yq,yd,vc,za,zb,zc,znc⟩
     have zr:e6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw yr yw yd yq za zb zc nw ⊢
      . subst zw;exact jI zg xb
      . subst zw;exact jX zg xb
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yj:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yj,<- u3]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xl (h ▸ hv);have h2:v≠b.tt:=fun h=>yk (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yf:=dQ (nw:=nw) e zg xb zw rfl hz' ze (eT xw un) xu o zu;have zm:=yf.1;have zn:=yf.2.1
     have yl:∃ m zi,
       m=(match o,zu with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zi=(match o,zu with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,e6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have x3:z ∉ r.map J.tt:=fun hm=>xq (zy z |>.mp hm).1;have xx:z≠a.tt:=fun he=>xn (u3 ▸ by simp[he])
      have yz:z≠b.tt:=fun he=>xn (u3 ▸ by simp[he])
      cases x1:o<;>cases yt:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yt
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨x3,xc⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xq];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xa w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yt
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yz,x3],bf.mpr ⟨yk,xc⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xq];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xb;exact xa w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yt
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xx,x3],bf.mpr ⟨xl,xc⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xq];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xa w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yt
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xx,yz,x3],bf.mpr ⟨by simp[hab',xl],bf.mpr ⟨yk,xc⟩⟩⟩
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
         rw[<- cb J.tt,<- bR z1,zp,bv xq];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xb;exact xa w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=yl;have hstep_inv':r8 xg f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E5 xm hnc u hstep_inv' (zh ▸ q) hle'
     have xs:zd&&&gd=gd:=by
      rw[v5 f.length zd zn];intro l hl;have yp:=(v5 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:d7 zi l<=d7 zd l:=by
       rw[zq];have zt:=n6 zg;have xp:=n6 xb
       have ut:∀ j < f.length,15<=d7 zd j:=by
        intro j hj;have hq:d7 zd j+d7 nw.c j=d7 pz j+d7 (a.c&&&b.c) j:=(yf.2.2 j hj).2;have:=xu j hj;have:=(n6 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m4 f.length zd b.c zn xp.1 (fun j hj=>by
          have:=ut j hj;have:=(xp.2 j hj).1;omega)).2 l hl];omega
       . rw[(m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=ut j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ua:=m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=ut j hj;have:=(zt.2 j hj).1;omega)
         have vf:=m4 f.length (zd - a.c) b.c ua.1 xp.1 (fun j hj=>by
          rw[ua.2 j hj];have:=ut j hj;have:=(zt.2 j hj).1;have:=(xp.2 j hj).1;omega)
         rw[vf.2 l hl,ua.2 l hl];omega
      omega
     have ug:d8 d m=z0:=uq m hnc u zh
     have zz:lor (lor (lor 0 (d8 d l0)) (d8 d l1)) (d8 d t)=d8 d r:=by
      simp[r,B0,bk]
     have uv:⟨z,zi,m⟩ ∈ k6 M z0 gd d (k+3) ws.length ls pz ws a b (f1 d a) (f1 d b)
       (lor (lor 0 (d8 d l0)) (d8 d l1)) r t e:=by
      unfold k6
      have hpor':i7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i6,j0,<- zw] using um
      have hfr':(if e then n8 M z ws else n7 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact dW up
       . exact eD up
      have vb:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xm p hp).2.1 (by rw[h0,Nat.and_zero])
      have ub:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=gT vb zg xb xw.1 xu (fun l hl=>(xw.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yi:beq (land zd gd) gd=AB:=beq_eq.mpr xs;simp only[hpor',ub,yi,ai,ae,↓reduceIte]
      have xk:lor (lor (lor (lor 0 (d8 d l0)) (d8 d l1)) (d8 d t)) (if d then yd else yq) =
        f1 d nw|||d8 d r:=by
       rw[zz,j0,bl];cases d<;>rfl
      have y1:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have ve:gd>>>4=o2 f.length:=eU f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,yr,yw,yd,yq,vc,za,zb,zc,znc,ve]
      have ux:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yx:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yy:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yv:lor (lor (lor (lor 0 (d8 d l0)) (d8 d l1)) (d8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        f1 d nw|||d8 d r:=by
       cases e<;>simpa[yr,yw,yd,yq,i6,j0,t6] using xk
      rw[y1,ux,yv,zz,yy,yx];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yt:zu<;>simp only[x1,yt] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (f1 d nw|||d8 d r) z0=AB:=by simpa[beq_eq,o7] using ug
        have vd:(!(d&&beq ws.length (k+3))||(beq (lor (d8 d r) nw.s0) z0||beq (lor (d8 d r) nw.a0) z0))=AB:=by
         cases uh:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v1⟩:=ag.mp uh;have hlen0':=beq_eq.mp v1;exact fI hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,vd,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xd:beq (land (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f1 d nw|||d8 d r) (f1 d b)) z0=AB:=by
         rw[beq_eq,j0,<- ug,o7,o7];apply aw;intro i;simp only[au]
         cases (f1 d nw).testBit i<;>cases (d8 d r).testBit i<;>cases (f1 d b).testBit i<;>rfl
        have u1:(!(d&&beq (succ ws.length) (k+3))||C0 z0 (d8 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases uh:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yg⟩:=ag.mp uh;have hlen1':=beq_eq.mp yg;exact Ir hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xd,zj,u1,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xd:beq (land (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f1 d nw|||d8 d r) (f1 d a)) z0=AB:=by
         rw[beq_eq,j0,<- ug,o7,o7];apply aw;intro i;simp only[au]
         cases (f1 d nw).testBit i<;>cases (d8 d r).testBit i<;>cases (f1 d a).testBit i<;>rfl
        have u1:(!(d&&beq (succ ws.length) (k+3))||C0 z0 (d8 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases uh:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yg⟩:=ag.mp uh;have hlen1':=beq_eq.mp yg;exact Ir hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xd,zj,u1,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xd:beq (land (sub (sub zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zo,xd,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yu:=beq_eq.mp (ag.mp h).2;simp;omega)
     have ys:⟨z,zi,m⟩ ∈ i8 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u2:⟨z,zi,m⟩ ∈ i8 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply eF l0 [] 0 l1 t ⟨z,zi,m⟩;have vg:e9 (l0.reverse++[]) l1.reverse t=r:=by simp[e9,r]
       rw[vg]
       cases e
       . exact inl uv
       . exact inr uv
      rwa [<- xh] at u2
     exact ⟨⟨z,zi,m⟩,ys,zs',hle',hnc,u,hstep_inv',zh ▸ xe⟩
    have xt:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xz with h0 | hm | uz
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr uz))
    by_cases xj:(!nb||beq ws.length (k+4))=AB
    . have yc:d8 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xj with hnb0 | xy
       . cases nb with
         | false=>exact Bj hp ya uy
         | true=>simp at hnb0
       . exact C7 hp ye ya uy v2 (beq_eq.mp xy)
      have zk:n9 (f2 M) (g6 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xj with hnb0 | xy
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xy
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR ye,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have va:(insert z g).card=zs'.length+1:=by
          rw[bv xq];omega
         exact dZ zl va
      have xo:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,e6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d8 AC m=z0:=fun m _ u zh =>
       Bj hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xh | xh⟩:=Jk yn ym uu
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xh hs hz xt zk xo;exact ⟨c,AC,by simp[xj,yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xh (by rw[hs,Finset.pair_comm]) (Jh M wa.tt wb.tt ▸ hz) (by tauto) zk xo;exact ⟨c,AC,by simp[xj,yc,hc,z0,gd],rest_ex⟩
    . have vi:nb=AB:=by
       cases nb with
       | false=>simp at xj
       | true=>rfl
      subst vi
      have yb:beq ws.length (k+4)=AC:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xj (by simp[hb])
      obtain ⟨l0,l1,t,xh | xh⟩:=Jk yn ym uu
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xh hs hz xt zl (fun _ _ u zh=>E3 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yb,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xh (by rw[hs,Finset.pair_comm]) (Jh M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E3 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yb,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vh
    | true =>
     have zk:n9 (f2 M) (g6 M) y 0 z zs' (insert z g):=by simpa using zl
     have xr:=o6 zk;have xq:z ∉ g:=fun hm=>xn (hs ▸ bw _ hm);have xi:=p3 xr;rw[bv xq] at xi;have y2:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ui,rfl⟩:=az.mp y2;have z2:=bi.mp hz;have xv:z=M^^^a.tt:=bj.mp z2.1
     have uj:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR ye,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have up:u8 M z ws=AB :=
      Iw z2.2.1 z2.2.2 (fun hm=>xn (aF.mpr hm))
     have ul:B9 ls a.tt z=AB:=iJ ls a.tt z (by
      rcases xz with h0 | hm | uz
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr uz))
     obtain ⟨l0,t,xh⟩:=AZ ui;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xh];exact BH
     have yo:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp ye;have xl:a.tt ∉ r.map J.tt:=(bf.mp yo).1;have xc:(r.map J.tt).Nodup:=(bf.mp yo).2;have uk:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e6 M n f a:=ya a ui;have xa:∀ w ∈ r,e6 M n f w:=fun w hw=>ya w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e6 M n f nw:=by
      subst xv;exact jJ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xm p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yj:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yj,<- hs]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have uo:v≠a.tt:=fun h=>xl (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 uo
        . exact ⟨hr,uo⟩
      . rintro ⟨hv,uo⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 uo
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yf:=dX (nw:=nw) (fun p h=>(xm p h).1) zg xv rfl hz ze xw xu o;have zm:=yf.1;have zn:=yf.2.1;have x3:z ∉ r.map J.tt:=fun hm=>xq (zy z |>.mp hm).1;have xx:z≠a.tt:=fun he=>xn (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨x3,xc⟩
      . exact bf.mpr ⟨by simp[nw,xx,x3],bf.mpr ⟨xl,xc⟩⟩
     have u:∀ w ∈ m,e6 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xa w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xa w hw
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
      rw[<- cb J.tt,<- bR z1,zh,bv xq];omega
     have zf:zi&&&gd=gd:=E5 xm z1 u zm (zh ▸ xr) hle'
     have xs:(pz - a.c)&&&gd=gd:=by
      rw[v5 f.length (pz - a.c) zn];intro l hl;have yp:=(v5 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yp
      . exact yp
      . have zt:=n6 zg
        have ua:=m4 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yf.2.2 j hj).2];have:=xu j hj;have:=(zt.2 j hj).1;omega)
        rw[ua.2 l hl] at yp;omega
     have yh:d8 AC m=z0:=Bj hp u (zh ▸ xr)
     have zz:lor (lor 0 (d8 AC l0)) (d8 AC t)=d8 AC r:=by
      simp[r,B0]
     have vj:⟨z,zi,m⟩ ∈ F2 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d8 AC l0)) r t:=by
      unfold F2;have hpor':B9 ls a.tt (xor M a.tt)=AB:=by simpa[t6,<- xv] using ul
      have hpz0':beq (land (sub pz a.c) gd) gd=AB:=beq_eq.mpr xs;have hfr':u8 M (xor M a.tt) ws=AB:=by simpa[t6,<- xv] using up
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y1:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xv]
      have xk:lor (lor (lor 0 (d8 AC l0)) (d8 AC t)) a.a0 =
        f1 AC nw|||d8 AC r:=by
       rw[zz,j0,bl];rfl
      rw[y1,xk,show xor M a.tt=z from xv.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yh ⊢
      . left;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr uj;have zj:beq (f1 AC nw|||d8 AC r) z0=AB:=by simpa[beq_eq,o7] using yh
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xd:beq (land (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f1 AC nw|||d8 AC r) a.s0) z0=AB:=by
         rw[beq_eq,j0,<- yh,o7,o7];apply aw;intro i;simp only[au]
         change ((f1 AC nw).testBit i||(d8 AC r).testBit i||(f1 AC a).testBit i) =
             ((f1 AC nw).testBit i||((f1 AC a).testBit i||(d8 AC r).testBit i))
         cases (f1 AC nw).testBit i<;>cases (d8 AC r).testBit i<;>cases (f1 AC a).testBit i<;>rfl
        simp only[zo,xd,zj,BJ,↓reduceIte,BO];rfl
     have uf:⟨z,zi,m⟩ ∈ w5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u2:⟨z,zi,m⟩ ∈ w5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply fN l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vj
      rwa [<- xh] at u2
     have ue:beq ws.length (k+4)=AC:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[ue,uf,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ip {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AB/\target.testBit pq.1=AB /\
            M.testBit pq.2=AB/\target.testBit pq.2=AC)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,e6 M pairs lanes w) ->
   r8 avM_fn lanes k nb.toNat pz ws ->
   n9 (f2 M) (g6 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k7 M target (M^^^target) (2^pairs.length - 1) (g2 lanes.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q5 e d
  cases nb<;>simp[k7,x5,Jf,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k7 x5;simp only[ae,↓reduceIte];exact Bk e (o6 d) f
   . unfold k7 x5;simp only[↓reduceIte];exact Bk e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k7 x5;simp only[ae,↓reduceIte];exact Im e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold k7 x5;simp only[↓reduceIte];exact Im e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p3 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=d7 pz l :=
     (v5 lanes.length pz j.1).mp (E5 t e m j (o6 d) f)
    apply fQ (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Jf,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=gW hp t e m j d f hg;unfold o4;simp only[x8]
      by_cases r:(!nb||beq ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d8 AC ws) (2^pairs.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*y7 tt rest
def y8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*y8 tt rest
lemma eL (tt:ℕ) (d:W (ℕ×ℕ)) :
  K6 (y7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y7;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[AV]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*y7 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i6] using he
    | succ l =>
     rw[p7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*y7 tt e)/32 =
       y7 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma eM (tt:ℕ) (d:W (ℕ×ℕ)) :
  K6 (y8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y8;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[AV]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*y8 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i6] using he
    | succ l =>
     rw[p7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*y8 tt e)/32 =
       y8 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma K3 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,e6 M h d w) (i:ws.length<=31) :
  g1 ws < 32^d.length /\
  ∀ l < d.length,d7 (g1 ws) l=i1 ws l/\i1 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g1,i1,S5],by simp[i1]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n6 k
  have j:=Bf d.length w.c (g1 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change d7 (w.c+g1 e) l=d7 w.c l+i1 e l /\
   d7 w.c l+i1 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j1:ℕ:=36
def d5:ℕ:=68719476735
def g8:ℕ:=6629817655
lemma iH:d5=2^j1 - 1:=by decide +kernel
lemma B1 (r:ℕ):d5.testBit r=decide (r < j1):=by
 rw[iH,ax]
def Jl:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def kK (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def z4:W (W ac):=Jl.map kK
def Z:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Go (M:ℕ):ad ℕ:=(Z.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b8 (M k:ℕ):Prop:=¬ l5 (f2 M) (g6 M) (g8&&&M) k 1 (Go M)
def F8 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t1 e w.tt)&&beq w.hi (t0 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y7 w.tt d)&&beq w.b (y8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o2 d.length) w.c)
def H7 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t1 e w
 let hi:=t0 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y7 w d
 let b:=y8 w d
 let c:=lor a b
 let nc:=xor (o2 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v9 xs d else v9 xs (x::d)
lemma S4 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:F8 M e d w=AB):e6 M e d w:=by
 unfold F8 at h;simp only[ah,cj,beq_eq,i6,j0,t6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact eL w.tt d
 . rw[hb];exact eM w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def g9 (J:W (W ac)) (i:ℕ):ℕ:=x9 (J.map fun w=>w.getD i AC)
lemma gD (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i AC).getD r AC=(J.getD r []).getD i AC:=by
 simp only[cw,BS];cases J[r]?<;>simp
lemma x4 (J:W (W ac)) (i r:ℕ) :
  (g9 J i).testBit r=(J.getD r []).getD i AC:=by
 rw[g9,Cc,gD]
lemma Ck {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Cj {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[BD h]
lemma gF {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma gE {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma Jd (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Cq {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g9 (J.map (fun w=>step w g)) i=g9 J i:=by
 apply aw;intro r;rw[x4,x4,Jd]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[gF (by rw[hl _ (Ck h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Cj (cy h)]
lemma gY {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g9 J i=0:=by
 apply aw;intro r;rw[x4,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Ck h)];exact hi)
 . rw[Cj (cy h)];rfl
lemma iQ {J:W (W ac)} (hN:J.length=j1) (i r:ℕ) (hr:j1<=r) :
  (g9 J i).testBit r=AC:=by
 rw[x4,Cj (by omega)];rfl
lemma Jj {x:ℕ} (hx:∀ r,j1<=r->x.testBit r=AC):x&&&d5=x:=by
 apply aw;intro r;rw[ar,B1]
 by_cases h:r < j1<;>simp[h];exact hx r (cy h)
lemma Jm {x:ℕ} (hx:∀ r,j1<=r->x.testBit r=AC):x|||d5=d5:=by
 apply aw;intro r;rw[au,B1]
 by_cases h:r < j1<;>simp[h];exact hx r (cy h)
def Ct (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y9 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AC)) /\
   (j1<=r->z.testBit r=AC)) :
  g9 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[x4,Jd]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=gE (w:=J.getD r []) (g:=g);rw[hl _ (Ck h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Jo:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def x7 (gs:W Gate):ℕ:=(gs.filter fun g=>Jo g.op).length
lemma dM (C:Circuit):x7 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold x7 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma hE {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j1) (av:ad ℕ) (d:∀ i,k5 d5 av (g9 J i))
  (g:Gate) (hg:Ct g) :
  ∃ z,(k5 d5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f2 d5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g6 d5 a)) /\
   g9 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=iQ hN;have m:∀ r,j1<=r->d5.testBit r=AC:=fun r hr=>by rw[B1];simp;omega
 have hmk':∀ r,r < j1->d5.testBit r=AB:=fun r hr=>by rw[B1];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨d5,inl (inr (inl rfl)),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨d5,inl (inr (inl rfl)),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 J i,inl (d i),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x4,GateOp.eval],hi i r⟩
  . refine ⟨g9 J i,inl (d i),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x4,GateOp.eval],hi i r⟩
  . refine ⟨d5^^^g9 J i,?_,y9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d5^^^g9 J i=0
        . exact inl (inl f)
        . by_cases e:d5^^^g9 J i=d5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x4,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 J i&&&g9 J j,?_,y9 hl hN _ _ ?_⟩
    . by_cases f:g9 J i&&&g9 J j=0
      . exact inl (inl f)
      . by_cases e:g9 J i&&&g9 J j=d5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Jj (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Jj (hi i)];exact d i
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x4,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g9 J i|||g9 J j,?_,y9 hl hN _ _ ?_⟩
    . by_cases f:g9 J i|||g9 J j=0
      . exact inl (inl f)
      . by_cases e:g9 J i|||g9 J j=d5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,Jm (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Jm (hi i)] at e;exact absurd rfl e
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x4,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨d5^^^g9 J i,?_,y9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d5^^^g9 J i=0
        . exact inl (inl f)
        . by_cases e:d5^^^g9 J i=d5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x4,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K7 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma hY (gs:W Gate) :
  ∀ J,K7 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[K7]
 | cons g gs ih=>intro J;show K7 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma hZ (gs:W Gate) (hg:∀ g ∈ gs,Ct g)
  (m:g8≠0) (l:g8≠d5) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=j1 ->
   (∀ i,k5 d5 av (g9 J i))->∀ o,g9 (K7 gs J) o=g8 ->
   l5 (f2 d5) (g6 d5) g8 gs.length (x7 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=hE hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j1:=by simp[hN]
  have e:x7 gs<=x7 (g::gs):=by
   unfold x7;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k5 d5 av (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Cq hl g hi];exact d i
    exact inl (C8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k5 d5 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k5 d5 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:x7 (g::gs)=x7 gs+1:=by
     unfold x7;rw[BG,ite_eq_left (by simp[Jo,j])];simp
    have h:x7 (g::gs) - 1=x7 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma jZ:z4.length=j1:=by decide +kernel
lemma Jn:∀ w ∈ z4,w.length=12:=by decide +kernel
lemma J0:g8≠0/\g8≠d5/\g8&&&d5=g8:=by decide +kernel
lemma iU:(AH 12).all (fun i =>
 let x:=g9 z4 i
 beq x 0||beq x d5||(Z.map (fun u=>land u d5)).contains x)=AB:=by decide +kernel
lemma iT:x9 (Jl.map (fun p=>(6629817655:ℕ).testBit (6*p.1.val+p.2.val)))=g8:=by decide +kernel
def S0 (i j w:Nat):Nat:=P5 (BX 2 i) fun pi=>P5 (BX 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q6e (i j w:Nat):S0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold S0;rw[Cy,Cy,U1,U1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma eY (i j w k:Nat) :
  (S0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q6e]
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
def n3:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S0 i j (n3 xs w)
def Bv:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bv xs)
lemma I8 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (Bv xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (eY i j _ k).trans (ih _)
lemma eW (xs:W (Nat×Nat)):Function.Injective (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Bv xs).surjective k;simpa only[I8] using congrArg (fun z:Nat=>z.testBit j) eq
lemma eV (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[I8,ar]
lemma fF (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[I8,au]
lemma eX (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[I8,ay]
lemma eN (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[I8]
lemma eA (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l5 (f2 m) (g6 m) g k nu s ->
  l5 (f2 (n3 xs m)) (g6 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:Function.Injective f:=eW xs;have z0:f 0=0:=eN xs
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
      . exact bh.mpr (inl (eV xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (fF xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (eX xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def m1 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l5 (f2 M) (g6 M) (g8&&&M) k 1 (m1 M A)
def B6:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::B6 xs (am/2) else B6 xs (am/2)
def B (am:ℕ):W ℕ:=B6 Z am
lemma eP {M k:ℕ} (h:b8 M k):U M Z k:=h
lemma In {M k:ℕ} (h:U M Z k):b8 M k:=h
lemma iC {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):m1 M A ⊆ m1 M A':=by
 intro x hx;simp only[m1,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Hy {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (E8 hb (iC h))
lemma eG {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':U M A' k):U M A k :=
 Hy (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R9 (L:W ℕ):∀ (am a:ℕ),a ∈ B6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[B6] at ha
 | cons x xs ih =>
  intro am a ha;simp only[B6] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma dP (am:ℕ) {M k:ℕ} (h:b8 M k):U M (B am) k :=
 Hy (fun a ha=>R9 Z am a ha) h
def a3 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ m1 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (f2 M) (g6 M) (g8&&&M) 1 0 zs S
lemma Az {M K:ℕ} {A:W ℕ} (h:a3 M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=fE hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma fP (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:a3 M A' K f) (h2:a3 M A K (w::f)):a3 M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[m1,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K8 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l7 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=u9 M d (AH j1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v9 raw []).map (H7 e f)
def y6 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=u9 M d (AH j1)
 beq (land M d5) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g2 e.length) &&
 beq j (l9 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (F8 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d9 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u9 M d (AH j1)
 beq (land M d5) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g2 e.length) &&
 beq i (l9 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def l8 (M d f g:ℕ):ac :=
 let e:=u9 M d (AH j1)
 beq (land M d5) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b4 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (g2 d.length) &&
 beq f (l9 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:l8 M d e i=AB)
  (hl:b4 M g h K f=AB) :
  d9 M d e i g h K f=AB:=by
 unfold d9;unfold l8 at hb;unfold b4 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma fK (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  y6 M d g j h i K f e A =
   (d9 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (F8 M (u9 M d (AH j1)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Jc:∀ (xs d:W ℕ) (y:ℕ),y ∈ v9 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v9]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AB
  . have hx:x ∈ d:=bu.mp hc;rw[v9,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v9,ite_eq_right hc,ih,aN,aN];tauto
lemma fL:∀ (xs d:W ℕ),d.Nodup->(v9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[v9,ite_eq_left hc];exact ih d h
  . rw[v9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma kI (d e:W (ℕ×ℕ)) (w:ℕ):(H7 d e w).tt=w:=rfl
lemma hW (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (H7 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,kI]
lemma Jg (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l7 M d e A).map J.tt =
   v9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 hW _ _ _
lemma gZ {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AC) (h1:beq y M=AC) :
  F8 M d e (H7 d e y)=AB:=by
 unfold F8 H7;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Je {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ l7 M d e A) :
  ∃ x ∈ A,w=H7 (u9 M d (AH j1)) e (land x M) /\
   beq (land x M) 0=AC/\beq (land x M) M=AC:=by
 simp only[l7,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Jc _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R6 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d9 M d f j g i K e=AB) :
  y6 M d f j g i K e (l7 M d e A) A=AB:=by
 rw[fK,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Jg];exact fL _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Je hw;exact gZ (by rw[i6,i6,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l7 M d e A).map J.tt).contains (land x M))=AB
   rw[Jg]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Jc _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Je hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma G {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=iD ha hl
lemma dU {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:U M A k2):U M A k1 :=
 fun hb=>h (J7 hb d (le_refl 1))
lemma eO {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:a3 M A K req'):a3 M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma dH {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  a3 M A K e:=by
 intro zs S f hS _ d;exact h (E8 (J7 (Hv (o6 d)) f (le_refl 1)) hS)
lemma Jb {M d xd zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:y6 M d xd zv m o K e z A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (xa:∀ l ∈ z.sublists.filter (fun l=>K8 M zu l&&w6 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (f2 M) (g6 M) d 1 0 zs (l.map J.tt).toFinset) :
  a3 M A K zu:=by
 unfold y6 at zr
 simp only[ah,cj,beq_eq,ble_eq,i6,t6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xh⟩,xg⟩,hngoal⟩,xc⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have y2:d≠0:=fun he=>by simp[he] at xh
 have y1:d≠M:=fun he=>by simp[he] at xg
 let i:=u9 M d (AH j1)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Bx M d (AH j1)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xp⟩,xo⟩,xj⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g8&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xj,?_⟩
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x3 xq xb;rw[<- k] at xb;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xi:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xi
 have j:∀ w ∈ l,e6 M i e w:=fun w hw =>
  S4 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xy⟩,rfl⟩;exact xy
  . intro xn;have zl:=x3 xn;simp only[m1,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xw,xv⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xw
    . exact absurd h1 xv
    . obtain ⟨w,xe,zm⟩:=az.mp s;exact ⟨w,⟨xe,zm.symm ▸ xn⟩,zm⟩
 have hpor':n9 (f2 M) (g6 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xb;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p3 htr';rw[bR za,cb] at this;omega
 have xm:=Q7 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K3 j (by omega)
 have zb:=m4 e.length (l9 K e) (g1 l) xm.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xm.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:r8 (fun M'=>m1 M' A) e K 1 (o - g1 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yh:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xm.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,m1 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xf⟩:=az.mp (ze w zn)
  have xx:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xf,bn,bo M _,yh.1]
  rw[xx]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xl:(o - g1 l)&&&m=m:=by
  rw[x1];exact E5 (avM_fn:=fun M'=>m1 M' A) z1 za j zz htr' t
 have yg:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=E3 v j htr';rw[hl,B4] at h1
    have zx:0 < i.length:=by
     have xs:∃ b < j1,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b;rw[cp]
      by_cases hb':b < j1
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xk:M.testBit b=AC:=df.mpr z0;rw[k,ar,xk,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,B1] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xt:∃ b < j1,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y1;apply aw;intro b
      by_cases hb':b < j1
      . by_cases z0:M.testBit b=AB
        . have xz:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xz,z0]
        . have xk:M.testBit b=AC:=df.mpr z0;rw[k,ar,xk,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,B1] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xj,ye,yd⟩:=xs;obtain ⟨q,yc,yb,ya⟩:=xt
     have s:(p,q) ∈ i:=by
      simp only[i,Bn,K2,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xj,ye,yd⟩,q,⟨yc,yb,ya⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yf:w6 zv m o K l=AB:=by
  unfold w6;simp only[yg,aj,ak,ah,ble_eq,beq_eq,i6];refine ⟨⟨⟨zt,xl⟩,?_⟩,?_⟩
  . rw[xc]
    cases xu:beq l.length (K+1)
    . simp only[aj];exact E3 v j htr'
    . simp only[ai];exact C7 v za j htr' t (beq_eq.mp xu)
  . split_ifs with h
    . rw[xc];exact Bg v za j htr' t h
    . rfl
 have zw:K8 M zu l=AB:=by
  simp only[K8,bt,i6,bu];intro r hr;have xr:=xq r hr;rw[<- zq] at xr;exact aF.mp xr
 have zp:l ∈ z.sublists.filter (fun l=>K8 M zu l&&w6 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yf]⟩
 exact xa l zp zs t hpor'
lemma Hx {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:y6 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:w6 zn o j K f=AB ->
   !k7 M d ze zn o K AB 0 (sub j (g1 f)) f=AB) :
  a3 M A K A:=by
 unfold y6 at zt
 simp only[ah,cj,beq_eq,ble_eq,i6,t6,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xa⟩,x3⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xl:d≠0:=fun he=>by simp[he] at xa
 have xk:d≠M:=fun he=>by simp[he] at x3
 let s:=u9 M d (AH j1)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Bx M d (AH j1)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xj⟩,xi⟩,xb⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g8&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xb,?_⟩
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];intro he;simp[he] at xi
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xn x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xe:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xm:=xn u z1;rw[zf] at xm;exact decide_eq_true xm
 have m:∀ w ∈ f,e6 M s e w:=fun w hw=>S4 (zm w hw)
 have xd:(f.map J.tt).toFinset=S:=by
  rw[<- xe];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xu⟩,rfl⟩;exact xu
  . intro xh;have zo:=zz xh;simp only[m1,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xs,xr⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xs
    . exact absurd h1 xr
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xh⟩,zp⟩
 have hpor':n9 (f2 M) (g6 M) d 1 0 zs (f.map J.tt).toFinset:=xd ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p3 htr';rw[bR g,cb] at this;omega
 have xg:=Q7 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=K3 m (by omega)
 have zc:=m4 e.length (l9 K e) (g1 f) xg.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xg.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:r8 (fun M'=>m1 M' A) e K 1 (j - g1 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yb:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xg.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,m1 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xt:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yb.1]
  rw[xt]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xf:(j - g1 f)&&&o=o:=by
  rw[zj];exact E5 (avM_fn:=fun M'=>m1 M' A) v g m zi htr' z
 have ya:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=E3 r m htr';rw[hl,B4] at h1
    have zw:0 < s.length:=by
     have xo:∃ b < j1,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b;rw[cp]
      by_cases hb':b < j1
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xc:M.testBit b=AC:=df.mpr za;rw[t,ar,xc,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,B1] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xp:∃ b < j1,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xk;apply aw;intro b
      by_cases hb':b < j1
      . by_cases za:M.testBit b=AB
        . have xv:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xv,za]
        . have xc:M.testBit b=AC:=df.mpr za;rw[t,ar,xc,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,B1] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xb,y1,xz⟩:=xo;obtain ⟨q,xy,xx,xw⟩:=xp
     have y:(p,q) ∈ s:=by
      simp only[s,Bn,K2,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xb,y1,xz⟩,q,⟨xy,xx,xw⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have y2:w6 zn o j K f=AB:=by
  unfold w6;simp only[ya,aj,ak,ah,ble_eq,beq_eq,i6];refine ⟨⟨⟨zu,xf⟩,?_⟩,?_⟩
  . rw[zr]
    cases xq:beq f.length (K+1)
    . simp only[aj];exact E3 r m htr'
    . simp only[ai];exact C7 r g m htr' z (beq_eq.mp xq)
  . split_ifs with h
    . rw[zr];exact Bg r g m htr' z h
    . rfl
 have h1:=Ip (avM_fn:=fun M'=>m1 M' A) xl xk r v K AB 0
  (j - g1 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv y2;change !k7 M d ze zn o K AB 0 (j - g1 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma dT {M e j k g i K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ}
  (l:d9 M e j k g i K d=AB)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (f:!w6 k g i K (l7 M e d A)=AB) :
  a3 M A K A :=
 Hx (R6 l) hL (fun h=>by rw[h] at f;exact Bool.noConfusion f)
lemma E1 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d9 M d f j g h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g1 (l7 M d e A)),l7 M d e A⟩]:W i5).all
   (fun s=>!k7 M d f j g K AB s.ls s.pz s.ws)=AB) :
  a3 M A K A :=
 Hx (R6 k) hL (fun _=>by simpa using i)
lemma eC {K m:ℕ}
  (d:Z.all (fun x=>(land x d5==x)&&(x != 0)&&(x != d5))=AB)
  (h:a3 d5 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (f2 d5) (g6 d5) g8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d5=x/\x≠0/\x≠d5:=by
  have hp:=bt.mp d x (R9 Z m x hx);simpa[ah,i6,and_assoc] using hp
 have ht:g8&&&d5=g8:=J0.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a7 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':U M A' k):U M A k:=eG h h'
lemma a4 (am:ℕ) {M k:ℕ} (h:b8 M k):U M (B am) k:=dP am h
lemma q6s {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:U M A k2):U M A k1:=dU d h
lemma a8 {M k:ℕ} (h:b8 M k):U M Z k:=h
lemma c9 {M k:ℕ} (h:U M Z k):b8 M k:=h
lemma c8 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:a3 M A' K d) (h2:a3 M A K (w::d)):a3 M A K d:=fP w hA h1 h2
lemma c7 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:a3 M A K req'):a3 M A K d:=eO e h
lemma k8 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a3 M A K d:=dH d h
lemma j5 {M K:ℕ} {A:W ℕ} (h:a3 M A K []):U M A K:=Az h
lemma O {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=O (O (O h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=N h
def T4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Hs {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ T4 M A<->x ∈ m1 M A:=by
 simp only[T4,m1,ca,az,bi,aF,
  ah,cj,i6]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def q6i (a b:ℕ):W (ℕ×ℕ) :=
 if a==b then [] else [(6*a,6*b),(6*a+1,6*b+1),(6*a+2,6*b+2),(6*a+3,6*b+3),(6*a+4,6*b+4),(6*a+5,6*b+5)]
def q6g (a b:ℕ):W (ℕ×ℕ) :=
 if a==b then [] else [(a,b),(6+a,6+b),(12+a,12+b),(18+a,18+b),(24+a,24+b),(30+a,30+b)]
def Jq (f:ℕ->ℕ->W (ℕ×ℕ)) (x:ℕ):W (ℕ×ℕ) :=
 let d0:=x % 6;let x1:=x/6;let d1:=x1 % 5;let x2:=x1/5
 let d2:=x2 % 4;let x3:=x2/4;let d3:=x3 % 3;let d4:=x3/3
 f 0 d0++f 1 (1+d1)++f 2 (2+d2)++f 3 (3+d3)++f 4 (4+d4)
def q6f:W (ℕ×ℕ) :=
 [(1,6),(2,12),(3,18),(4,24),(5,30),(8,13),(9,19),(10,25),(11,31),(15,20),(16,26),(17,32),(22,27),(23,33),(29,34)]
def X (code:ℕ):W (ℕ×ℕ) :=
 let tr:=code % 2;let x:=code/2
 (if tr==1 then q6f else [])++Jq q6g (x/720)++Jq q6i (x % 720)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land g8 M)) (land g8 M')&&(T4 M A).all (fun x=>(T4 M' A').contains (n3 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=AB)
  (h:U M' A' k):U M A k:=by
 unfold V at d;simp only[ah,beq_eq,i6,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=eA xs M (g8&&&M) k 1 (m1 M A) hb;rw[hM,hT] at hb';apply h;apply E8 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Hs.mp (e x (Hs.mpr hx))
lemma Br:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(B6 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold B6
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (R9 xs (m/2) x e),Br xs (m/2) d.2⟩
  . exact Br xs (m/2) d.2
def h8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub d5) M_sub&&!beq (land g8 M_sub) 0&&!beq (land g8 M_sub) M_sub&&ble K ((A.filter (fun u=>g5 M_sub u)).length+K_sub)
lemma i3 {M_sub K_sub K m:ℕ}
  (p:Z.all (fun x=>(land x d5==x)&&(x != 0)&&(x != d5))=AB)
  (z1:Z.Nodup)
  (d:h8 M_sub K_sub K (B m)=AB)
  (hL:U M_sub (B m) K_sub) :
  a3 d5 (B m) K (B m):=by
 unfold h8 at d;simp only[ah,cj,beq_eq,ble_eq,i6] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g8&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g8&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g8&&&d5=g8:=J0.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d5=x/\x≠0/\x≠d5:=by
  have hp:=bt.mp p x (R9 Z m x hx);simpa[ah,i6,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[m1,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k5 M_sub (m1 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ht j z0 z zs 1 (B m).toFinset (m1 M_sub (B m)) y g;have q:(B m).Nodup:=Br Z m z1
 have f:((B m).toFinset.filter (fun w=>g5 M_sub w=AB)) =
   ((B m).filter (fun w=>g5 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g5 M_sub w=AB)).card =
   ((B m).filter (fun w=>g5 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (J7 z2 e (le_refl 1))
def F0 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i5
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i5) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i5) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (m0 e l) (beq len K))
       (beq (d8 AC l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W i5) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i5)
       (AA (motive:=fun _=>W i5) []
        (F0 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i5) []
       (P5 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i5) []
         (P5 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i5) []
           (F0 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i5:=F0 h e K g M d (F9 AB d) 0 f 0 []
lemma gX (l1 l2:W J):g1 (l1++l2)=g1 l1+g1 l2:=by
 induction l1 with
 | nil=>simp[g1]
 | cons w ws ih=>change w.c+g1 (ws++l2)=(w.c+g1 ws)+g1 l2;omega
lemma iA {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u0,t9];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Bb {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,e6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d8 d ws).testBit r=AC:=by
 rw[m5];simp only[AQ];intro w hw;have h1:=iA (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Hw {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,e6 M d f w) (h:d8 AC ws=2^d.length - 1) :
  d8 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m5,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m5,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Bb g r i,ax];simp[hr]
lemma Hq {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e6 M d e w) (g:∀ w ∈ ws,e6 M d e w)
  (f:d8 AB (l1++l2)=2^d.length - 1) :
  lor (d8 AB l1) (d8 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d8 AB l1)|||(d8 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,B0,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m5,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d8 AB ws).testBit r=AB:=by
      rw[m5,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BV]
 . have j:d.length<=r:=by omega
   rw[Bb h r j,Bb g r j,ax];simp[hr]
lemma eK {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W J} (m:∀ w ∈ p,e6 M l d w) (o:∀ w ∈ q,e6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l9 K d - g1 (p++q))&&&g2 d.length=g2 d.length) :
  (l9 K d - g1 p)&&&g2 d.length=g2 d.length:=by
 have u:=Q7 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K3 n (by omega);have j:=K3 m (by simp at t;omega)
 have i:=m4 d.length (l9 K d) (g1 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m4 d.length (l9 K d) (g1 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v5 d.length _ i.1] at hg;rw[v5 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i1 p f<=i1 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i1]
  | cons w ws ih=>simp only[ci,i1];exact Nat.add_le_add_left ih _
 omega
lemma Hr {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e6 M e lanes w) ->
   K8 M zb (d.reverse++l2)=AB ->
   w6 (2^e.length - 1) (g2 lanes.length) (l9 K lanes) K (d.reverse++l2)=AB ->
   (⟨0,l9 K lanes - g1 (d.reverse++l2),d.reverse++l2⟩:i5) ∈
    F0 (2^e.length - 1) (g2 lanes.length) K zb M ws (F9 AB ws)
     d.length (l9 K lanes - g1 d.reverse) (d8 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold w6 at q;simp only[ah,cj,ble_eq,beq_eq,i6] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d8 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hw o hnc
  unfold F0
  have zi:(!d.isEmpty&&beq (d8 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (m0 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d8 AC d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[g7]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l9 K lanes - g1 d.reverse,d.reverse⟩:i5) ∈
   AA (motive:=fun _=>W i5) [] [⟨0,l9 K lanes - g1 d.reverse,d.reverse⟩]
    (AA
     (AA AB (m0 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d8 AC d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e6 M e lanes w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,e6 M e lanes x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold w6 at i;simp only[ah,cj,ble_eq,beq_eq,i6] at i
  have l:d8 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hw zm hnc
  rw[gV AB (w::ws)];unfold F0;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d8 AB d.reverse) (d8 AB ws)=2^e.length - 1 :=
    Hq hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,e6 M e lanes x:=fun x hx=>by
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
   have zd:g1 (w::d).reverse=g1 d.reverse+w.c:=by
    rw[be,gX];change g1 d.reverse+(w.c+0)=_;omega
   have zf:sub (l9 K lanes - g1 d.reverse) w.c =
     l9 K lanes - g1 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e6 M e lanes x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l9 K lanes - g1 (w::d).reverse)&&&g2 lanes.length =
     g2 lanes.length:=by
    apply eK zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d8 AB d.reverse) w.s1=d8 AB (w::d).reverse:=by
    rw[be,B0];change (d8 AB d.reverse)|||w.s1=(d8 AB d.reverse)|||(w.s1|||0);simp
   have k:lor (d8 AB (w::d).reverse) (d8 AB ws)=2^e.length - 1:=by
    apply Hq hsub' m j;rw[n];exact l
   simp only[s,g7,↓reduceIte,Cy,zf,i6,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma fG {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:y6 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(u7 zf k g K zr M m).all
   (fun s=>!k7 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  a3 M A K zr:=by
 have zz:=zc;unfold y6 at zc
 simp only[ah,cj,beq_eq,ble_eq,i6,t6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xa⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xd:e≠0:=fun he=>by simp[he] at zx
 have xc:e≠M:=fun he=>by simp[he] at zw
 let z0:=u9 M e (AH j1)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=Bx M e (AH j1)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f2 p.1) (g6 p.1) (e&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,x3⟩,x2⟩,xe⟩,_⟩:=v p hp
  have q:e&&&p.1=g8&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xe,?_⟩
  . rw[q];intro he;simp[he] at x3
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e6 M z0 d w:=fun w hw=>S4 (zd w hw);apply Jb zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g1 l,l⟩:i5) ∈ u7 zf k g K zr M m:=by
  unfold u7;rw[zi,r,t]
  have h1:=Hr xa i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g1,d8] using h1
 have zg:∀ w ∈ l,e6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p3 htr';rw[bR zj,cb] at this;omega
 have x1:=Q7 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K3 zg (by omega)
 have y:=m4 d.length (l9 K d) (g1 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:r8 (fun M'=>m1 M' A) d K 1 (g - g1 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xf:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,m1 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xb:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xf.1]
  rw[xb]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Ip (avM_fn:=fun M'=>m1 M' A) xd xc zn o K AB 0
  (g - g1 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g1 l,l⟩ ze;change !k7 M e z1 zf k K AB 0 (g - g1 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d9 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u7 j f h K k M (l7 M d e A)).all
   (fun s=>!k7 M d g j f K AB s.ls s.pz s.ws)=AB) :
  a3 M A K k :=
 fG (R6 l) hL i
lemma e0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d9 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u7 j f h K [] M (l7 M d e A)).all
   (fun s=>!k7 M d g j f K AB s.ls s.pz s.ws)=AB) :
  U M A K :=
 Az (c5 k hL i)
lemma n2 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d9 M d g j f h K e=AB)
  (hL:∀ p ∈ e,b8 p.1 (p.2 - 1))
  (i:(u7 j f h K [] M (l7 M d e Z)).all
   (fun s=>!k7 M d g j f K AB s.ls s.pz s.ws)=AB) :
  b8 M K :=
 In (e0 k (fun p hp=>eP (hL p hp)) i)
lemma dN {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=l7 M d e A)
  (l:d9 M d f k h i K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (j:([⟨0,sub i (g1 g),g⟩]:W i5).all
   (fun s=>!k7 M d f k h K AB s.ls s.pz s.ws)=AB) :
  a3 M A K A:=by
 subst hI;exact E1 l hL j
abbrev z5 (cell target ngoal m60 guard k:ℕ) (s:i5):ac :=
 !k7 cell target ngoal m60 guard k AB s.ls s.pz s.ws
abbrev F7 (cell target ngoal m60 guard k:ℕ) (q:ac×i5):ac :=
 !k7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u7 M60 GD BI K req M (l7 M T L A)).all (z5 M T NG M60 GD K)
lemma gK {K u t:ℕ} {masks:W ℕ}
  (z1:d9 d5 g8 t u 0 0 K []=AB)
  (v:Z.all (fun x=>(land x d5==x)&&(x != 0)&&(x != d5))=AB)
  (z0:(u7 u 0 0 K [] d5 (l7 d5 g8 [] Z)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=AB)
  (every:∀ m ∈ masks,a3 d5 (B m) K (B m)) :
  b8 d5 K:=by
 have d:=R6 (A:=Z) z1;have z:=d;unfold y6 at d
 simp only[ah,cj,beq_eq,ble_eq,i6,t6,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u9 d5 g8 (AH j1)
 have k:∀ w ∈ l7 d5 g8 [] Z,e6 d5 r [] w :=
  fun w hw=>S4 (g w hw)
 apply In;apply Az;apply Jb z a5;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l7 d5 g8 [] Z):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g1 l,l⟩:i5) ∈
   u7 u 0 0 K [] d5 (l7 d5 g8 [] Z):=by
  unfold u7
  have h1:=Hr (lanes:=[]) z2 (fun _ h=>by cases h)
   (l7 d5 g8 [] Z) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,g2,l9] using y)
  rw[q];simpa[g1,d8,g2,l9] using h1
 have h:=bt.mp z0 ⟨0,0 - g1 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact eC v (every m hm) zs hz hp
abbrev dg:=[(25082033600,10)]
abbrev dh:=[(31146116957,10)]
abbrev di:=[(7722845,10)]
abbrev dj:=[(46892321515,11)]
abbrev dk:=[(32220120960,9)]
abbrev dl:=[(25081939392,9)]
abbrev dm:=[(14180155392,8)]
abbrev dn:=[(503441310,10),(486659933,10)]
abbrev dp:=[(486659933,10)]
abbrev dq:=[(460064475,10)]
abbrev dr:=[(8255455,11)]
abbrev ds:=B 3839
abbrev dt:=B 3583
abbrev du:=B 4091
abbrev dv:=B 4094
abbrev dw:=B 4079
abbrev dx:=B 4063
abbrev dy:=B 3967
abbrev dz:=B 2047
abbrev ea:=B 4031
abbrev eb:=B 3071
abbrev ec:=B 4093
abbrev ed:=B 4087
abbrev ee:=B 3807
abbrev ef:=B 2043
abbrev eg:=B 3835
abbrev eh:=X 518400
abbrev ei:=B 3935
abbrev ej:=B 3963
abbrev ek:=B 2045
abbrev el:=B 3999
abbrev em:=B 3951
abbrev en:=B 3551
abbrev eo:=X 240
abbrev ep:=B 3823
abbrev er:=B 2015
abbrev es:=B 3582
abbrev et:=B 3039
abbrev eu:=B 3581
abbrev ev:=B 3063
abbrev ew:=B 4030
abbrev ex:=B 4015
abbrev ey:=B 3966
abbrev ez:=B 3959
abbrev fa:=B 3838
abbrev fb:=B 3567
abbrev fc:=B 2039
abbrev fd:=B 3579
abbrev fe:=B 4027
abbrev ff:=B 3831
abbrev fg:=B 3070
abbrev fh:=B 3965
abbrev fj:=B 3067
abbrev fk:=X 1440
abbrev fl:=B 3575
abbrev fm:=B 3055
abbrev fo:=X 129600
abbrev fp:=X 86400
abbrev fq:=B 3837
abbrev fr:=X 648000
abbrev fs:=B 4023
abbrev ft:=X 906747
abbrev fu:=X 181468
abbrev fv:=B 4029
abbrev fw:=X 17280
abbrev fx:=B 2046
abbrev fy:=B 2031
abbrev fz:=X 120
abbrev ga:=X 4320
abbrev gb:=X 10080
abbrev gc:=X 664721
abbrev gf:=B 3069
abbrev gg:=X 18720
abbrev gh:=X 906027
abbrev gi:=X 475200
abbrev gj:=X 4560
abbrev gk:=X 1680
abbrev gl:=X 60480
abbrev gm:=17452565520
abbrev gn:=67645734912
abbrev gp:=1090785345
abbrev gq:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gr:=16515072
abbrev gu:=1056964608
abbrev gv:=4363141380
abbrev gw:=2181570690
abbrev gx:=0x7ffffffffffffffffffffffff
abbrev gy:=8726282760
abbrev gz:=0xfffffffffffffffffffffffff
abbrev ia:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ib:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ic:=25088062912
abbrev ie:=258048
abbrev ig:=0x842108421084210842108421084210842108421084210842108421084210
abbrev ii:=0x7fffffffffffffff
abbrev ij:=0xffffffffffffffff
abbrev ik:=31625054045
abbrev il:=528349151
abbrev im:=32220243840
abbrev io:=31632656221
abbrev ip:=33294251999
abbrev iq:=33806219231
abbrev ir:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev it:=34905131040
abbrev iu:=31632775005
abbrev iv:=0xffffffffffffffffffffffffffffffffffff
abbrev iw:=33814218719
abbrev ix:=7989150
abbrev iy:=59978776000
abbrev iz:=51254397935
abbrev ja:=31146235741
abbrev jb:=0x1084210
abbrev jc:=31632654365
abbrev jd:=16361718735
abbrev je:=64356335296
abbrev jf:=22900901184
abbrev jg:=0x7ffffffff
abbrev jh:=30534533148
abbrev ji:=0xfffffffffffffff
abbrev jj:=0x842108421084210842108421084210
abbrev jk:=0x8421084210
abbrev jl:=33294125023
abbrev jm:=14176747533
abbrev jn:=0x21084210
abbrev jo:=16110060495
abbrev jp:=0xffffffffffffffffffffffff
abbrev jq:=57996438912
abbrev jr:=30534534912
abbrev js:=0x421084210
abbrev jt:=0x108421084210
abbrev ju:=63366479552
abbrev jv:=49085337645
abbrev jw:=33814216735
abbrev jx:=31632773149
abbrev jy:=29451093723
abbrev jz:=13962051597
abbrev kc:=0x1084210842108421084210
abbrev kd:=0x2108421084210
abbrev ke:=6629817655
abbrev kf:=18594726080
abbrev kg:=0xfffffffff
abbrev kh:=0x84210
abbrev kk:=32220120960
abbrev kl:=6493336832
abbrev km:=62089659080
abbrev kn:=486659933
abbrev ko:=392000960
abbrev kp:=30072111132
abbrev kq:=16361718720
abbrev kr:=218104653
abbrev ks:=14180155392
abbrev kt:=7190235
abbrev ku:=503441310
abbrev kv:=0x2108421084210842108421084210
abbrev kx:=25081939392
abbrev ky:=13086277632
abbrev kz:=425985625
abbrev la:=67612438400
abbrev lc:=47982840576
abbrev ld:=47256354860
abbrev lf:=46892321515
abbrev lg:=45097159296
abbrev lh:=32212379520
abbrev li:=31146233885
abbrev lj:=30072112896
abbrev lk:=16361717760
abbrev ll:=14180155405
abbrev lm:=0x210842108421084210
abbrev ln:=0xffffffff
abbrev lp:=419432025
abbrev lq:=341115592
abbrev lr:=221512525
abbrev lu:=187233559
abbrev lv:=25082033600
abbrev lw:=16357786575
abbrev lx:=15267267456
abbrev ly:=0xfffff
abbrev lz:=494260253
abbrev ma:=234881934
abbrev mb:=221565760
abbrev md:=30072111104
abbrev me:=28991141595
abbrev mf:=27184594952
abbrev mg:=24702186944
abbrev mh:=22554170688
abbrev mi:=16110060480
abbrev mj:=11814044363
abbrev ml:=5858688
abbrev mm:=3670926
abbrev mo:=255591375
abbrev mq:=119275968
abbrev mr:=6656025
abbrev ms:=62292471424
abbrev mt:=53687299200
abbrev mu:=45108169344
abbrev mv:=42530245056
abbrev mw:=27917395584
abbrev mx:=27184661064
abbrev my:=26849116872
abbrev mz:=25087968704
abbrev nd:=23628088704
abbrev nf:=0x3fffffffffffff
abbrev ng:=7635468736
abbrev nh:=7633633728
abbrev ni:=5452595205
abbrev nj:=7456512
abbrev nl:=7454748
abbrev nm:=0x4210842108421084210
abbrev nn:=352322880
abbrev np:=62277267072
abbrev nq:=52613553216
abbrev nr:=47982837804
abbrev nt:=3728270
abbrev nv:=27269529625
abbrev nx:=27184595656
abbrev ny:=27184595528
abbrev nz:=27179156168
abbrev oa:=27179090504
abbrev ob:=26850201625
abbrev oc:=20401173696
abbrev od:=14180208640
abbrev oe:=12888096768
abbrev og:=11012778
abbrev oh:=7633633280
abbrev oi:=6445135127
abbrev oj:=4448113941
abbrev ol:=3195648
abbrev oo:=0x10842108421084210
abbrev oq:=83886405
abbrev os:=40812308864
abbrev ot:=31146116957
abbrev ou:=30534533120
abbrev ov:=25775112832
abbrev ow:=15036056448
abbrev ox:=13962104845
abbrev oy:=6629623063
abbrev oz:=6627063063
abbrev pa:=4448060693
abbrev pb:=4445963541
abbrev pc:=2396169
abbrev pd:=460064475
abbrev pe:=436209306
abbrev pf:=419432000
abbrev pg:=119275975
abbrev ph:=6445131008
abbrev pk:=62021501632
abbrev pl:=55616683200
abbrev pm:=53435636800
abbrev pn:=47256357632
abbrev po:=36507363456
abbrev pp:=32220120990
abbrev pt:=27262977625
abbrev pu:=26843649625
abbrev pv:=24696157632
abbrev pw:=23622321536
abbrev px:=2334833664
abbrev py:=22906490880
abbrev ra:=20719862976
abbrev rb:=15036055552
abbrev rc:=7722845
abbrev rd:=698784320
abbrev re:=698781737
abbrev rf:=553650273
abbrev rg:=402654744
abbrev rh:=221511693
abbrev ri:=218103821
abbrev rj:=0x7ffffffffffffffffffffff
abbrev rk:=10652160
abbrev rl:=6627002663
abbrev rm:=108186
abbrev rn:=61069295616
abbrev ro:=58888252800
abbrev rp:=494262109
abbrev rq:=46170901227
abbrev rr:=44627395272
abbrev rt:=38664290304
abbrev ru:=38168168640
abbrev rv:=37580966080
abbrev rx:=32715696000
abbrev ry:=32220243870
abbrev rz:=31625172829
abbrev sc:=31138631709
abbrev sd:=27917289114
abbrev se:=22906406208
abbrev sf:=221512512
abbrev sg:=15036113792
abbrev sh:=6817434
abbrev si:=1597824
abbrev sj:=1573254
abbrev sk:=0xbdf18adeb7bdab5bdab5bdeb7bd659c62f2956b5ad6b6b5ad6b4a5294a53
abbrev sl:=0x8c6338c65294a52a5294
abbrev sn:=0x84210842108421084210
abbrev so:=0x84210040000020000000040100000080000000008020080210800008000
abbrev sp:=0x84200042008400080000800008000084010000108001000000000000400
abbrev sq:=0x84010042100400080010802108020084200000108000000000800000400
abbrev sr:=0x84010000000000080000040008001000200000000020000200000000000
abbrev ss:=0x80010000000000080200040000401000200002000021084200000000020
abbrev su:=0x4210000000421004000000000400080000800008000084210800008000
abbrev sv:=16912
abbrev sw:=0x4255ace739ca74aceb5
abbrev sx:=0x210000100000004010802100421004200000000400000010800100000
abbrev sy:=0x200800108001080010000108000084200002100401004000002000000
abbrev s2:=6444024192
abbrev s3:=494262080
abbrev s4:=460062747
abbrev s5:=425985600
abbrev s6:=352408896
abbrev s7:=221565773
abbrev s8:=218157901
abbrev s9:=67612438462
abbrev ta:=61069295672
abbrev tb:=57982283136
abbrev tc:=53485830336
abbrev td:=51266718703
abbrev te:=47983018028
abbrev tf:=46903769792
abbrev tg:=45801802368
abbrev th:=40812153216
abbrev ti:=38168312000
abbrev tj:=33806092255
abbrev tk:=31138514781
abbrev tm:=30064887552
abbrev tn:=29444015835
abbrev tp:=27924104832
abbrev tq:=26849116744
abbrev ts:=22900985856
abbrev tu:=16110059535
abbrev tv:=14180208653
abbrev tw:=11998593024
abbrev tx:=11811160779
abbrev ty:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev tz:=0x840108000004000800000001000000040000400000010000000001
abbrev ua:=0x840000420004210800000001080000042000400000010800000001
abbrev ub:=0x802108001000200042108000004000042100001084000042000000
abbrev uc:=104025
abbrev ud:=0x2008421004200042000401004010840000021084200040100021
abbrev ue:=6657625
abbrev uf:=6657600
abbrev ug:=5309064
abbrev uh:=3670030
abbrev ui:=2680086
abbrev uj:=939757056
abbrev uk:=869219520
abbrev ul:=528347167
abbrev um:=469878528
abbrev uo:=357913920
abbrev uq:=323749056
abbrev ur:=221564941
abbrev ut:=201376512
abbrev uu:=7518056896
abbrev uv:=7518028224
abbrev uw:=6492945664
abbrev ux:=5452615680
abbrev uy:=4448059413
abbrev uz:=4297118997
abbrev va:=13315200
abbrev vb:=102425
abbrev vc:=6815770
abbrev vd:=61216195264
abbrev ve:=60144455168
abbrev vf:=60144451640
abbrev vg:=49404182574
abbrev vh:=48330181485
abbrev vi:=47256177408
abbrev vj:=44722028544
abbrev vk:=44637093896
abbrev vl:=44568936448
abbrev vm:=43620764160
abbrev vn:=32715573120
abbrev vo:=32715571230
abbrev vp:=3194892
abbrev vq:=31625054016
abbrev vr:=29451093696
abbrev vs:=28998108891
abbrev vt:=28991031003
abbrev vu:=27184660488
abbrev vv:=26849051336
abbrev vw:=26843547225
abbrev vx:=26172458496
abbrev vy:=25769869952
abbrev vz:=24702092736
abbrev wc:=23628178816
abbrev wd:=22900901205
abbrev we:=22900899840
abbrev wf:=15267324800
abbrev wg:=13962104832
abbrev wh:=13086229248
abbrev wi:=939753528
abbrev wj:=419430425
abbrev wk:=119304640
abbrev wl:=9732096712
abbrev wm:=9730785992
abbrev wn:=7635468288
abbrev wo:=7633662400
abbrev wp:=6629622023
abbrev wq:=6629621783
abbrev wr:=6555225
abbrev wt:=6445073687
abbrev wu:=6445073664
abbrev wv:=4448243749
abbrev ww:=4448112661
abbrev wx:=2150284288
abbrev wy:=63250345600
abbrev wz:=53435633664
abbrev xd:=49404185518
abbrev xe:=49404185472
abbrev xf:=48330365760
abbrev xg:=47256354816
abbrev xh:=45108341376
abbrev xi:=44711283305
abbrev xj:=36507224226
abbrev xk:=32715573150
abbrev xl:=31146235712
abbrev xm:=30534649600
abbrev xn:=30064885788
abbrev xo:=30064771100
abbrev xp:=29444014107
abbrev xq:=28998219456
abbrev xr:=27116438216
abbrev xt:=23991420288
abbrev xu:=16110121920
abbrev xv:=14176800781
abbrev xw:=13962051584
abbrev xx:=11811160075
abbrev xy:=10918505
abbrev xz:=822287424
abbrev ya:=469876764
abbrev yc:=469763840
abbrev yd:=425984025
abbrev ye:=391906752
abbrev yf:=357912576
abbrev yg:=352408917
abbrev yh:=3408717
abbrev yi:=234881920
abbrev yj:=218104640
abbrev yk:=9664987848
abbrev yl:=7633633735
abbrev ym:=6445072647
abbrev yn:=5453905920
abbrev yo:=2334655507
abbrev yp:=124830
abbrev yq:=1005567739
abbrev yr:=8255455
abbrev yu:=7188507
abbrev yv:=6555200
abbrev yw:=5059776
abbrev yx:=3461965
abbrev yy:=15445690
abbrev yz:=0xce318c5ef7adef5a4a749ce739de53
abbrev zd:=0xc62f5b5ab6c5ef7b5ad69ce739ce94
abbrev ze:=0x52b5adeb7bdef7bd2b7a4a5294a97
abbrev zf:=0x42108421084210842108421084210
abbrev zg:=971480640
abbrev zh:=835132480
abbrev zi:=704817834
abbrev zj:=704645802
abbrev zk:=687868521
abbrev zl:=687868480
abbrev zm:=687865897
abbrev zn:=369190272
abbrev zo:=204472332
abbrev zp:=203840
abbrev zq:=114716
abbrev zr:=0x2d6b5a35ad6d6b5ad6a52949ce35
abbrev zt:=66588503998
abbrev zu:=65431392000
abbrev zv:=63250108032
abbrev zw:=62292471482
abbrev zx:=62174760960
abbrev zy:=61069299200
abbrev zz:=60129771576
abbrev L0:=59993193920
abbrev St:=52613414976
abbrev aa0:=51553304704
abbrev aa1:=51266911215
abbrev aa2:=51266715695
abbrev aa3:=50163878830
abbrev aa4:=50163878784
abbrev aa5:=50163875886
abbrev aa6:=49085340480
abbrev aa7:=49085337600
abbrev aa8:=49073544045
abbrev aa9:=49073541165
abbrev ab0:=48330365805
abbrev ab1:=47983020800
abbrev ab2:=47983017984
abbrev ab3:=46903767040
abbrev ab4:=46903593707
abbrev ab5:=46903593664
abbrev ab6:=46170901184
abbrev ab7:=44722196480
abbrev ab8:=44722028585
abbrev ab9:=44637094600
abbrev ac0:=44034330624
abbrev ac1:=42958062208
abbrev ac2:=40802191744
abbrev ac3:=40349358400
abbrev ac4:=40349356032
abbrev ac5:=40349206848
abbrev ac6:=38168168675
abbrev ac7:=33294251968
abbrev ac8:=33294124992
abbrev ac9:=32715696030
abbrev ad0:=31632773120
abbrev ad1:=31632656192
abbrev ad2:=30534647836
abbrev ad3:=30534647808
abbrev ad4:=28353496704
abbrev ad5:=26849116168
abbrev ad6:=26843611848
abbrev ad7:=25776095256
abbrev ad8:=25775112840
abbrev ad9:=25775047296
abbrev ae0:=25769902104
abbrev ae1:=25081937920
abbrev ae2:=23622411648
abbrev ae3:=22900985877
abbrev ae4:=22548665664
abbrev ae5:=18594660416
abbrev ae6:=18538824785
abbrev ae7:=16361780160
abbrev ae8:=16357848015
abbrev ae9:=14176747520
abbrev af0:=11814044352
abbrev af1:=11814043659
abbrev af2:=9054336
abbrev af3:=6389784
abbrev af4:=6124992
abbrev af5:=4522696
abbrev af6:=2884299
abbrev af7:=2883595
abbrev af8:=2667539
abbrev af9:=1049224
abbrev ag0:=0x3ffff
abbrev ag1:=9732096704
abbrev ag2:=9663939272
abbrev ag3:=7635496960
abbrev ag4:=70737
abbrev ag5:=6627000583
abbrev ag6:=6543114624
abbrev ag7:=6493307136
abbrev ag8:=6445131030
abbrev ag9:=6443134208
abbrev ah0:=6442509568
abbrev ah1:=5452595520
abbrev ah2:=4311745792
abbrev ah3:=4297117717
abbrev ah4:=2150105091
abbrev ah5:=2147529747
abbrev ah6:=14913024
abbrev ah7:=1142161600
abbrev ah8:=0x273956b2
abbrev ah9:=0x17a52f7bde9294a94b56b5
abbrev ai0:=0x13ad6b5ad6b5ace739ceb5
abbrev ai1:=0x139c6338c65294a52a5294
abbrev ai2:=939757112
abbrev ai3:=704645760
abbrev ai4:=704643114
abbrev ai5:=698784361
abbrev ai6:=698616384
abbrev ai7:=671255040
abbrev ai8:=596379875
abbrev ai9:=587204800
abbrev aj0:=570427554
abbrev aj1:=369100160
abbrev aj2:=341115464
abbrev aj3:=341114888
abbrev aj4:=323749075
abbrev aj5:=301991058
abbrev aj6:=251658255
abbrev aj7:=153354249
abbrev aj8:=153260032
abbrev aj9:=153146645
abbrev ak0:=153145605
abbrev ak1:=0x138ce73
abbrev ak2:=0x1194e53
abbrev ak3:=0x118c673
abbrev ak4:=6923930
abbrev ak5:=6391296
abbrev ak6:=4793472
abbrev ak7:=3146508
abbrev ak8:=1835463
abbrev ak9:=0x5ed4ace5594a949d6b5
lemma i0:Z.all (fun x=>(Nat.land x d5==x)&&(x != 0)&&(x != d5))=AB:=by decide +kernel
lemma i4:Z.Nodup:=by decide +kernel
abbrev dG:List (ℕ×ℕ):=[]
abbrev bX:List (ℕ×ℕ):=[]
abbrev bY:List (ℕ×ℕ):=[]
abbrev bZ:=[(wh,5),(vm,5)]
abbrev cA:List (ℕ×ℕ):=[]
abbrev cB:=[(tp,6),(lj,7),(rb,5),(md,5)]
abbrev cC:=[(42960161280,5),(lg,5)]
abbrev cD:=[(lj,8)]
abbrev cE:=dk
abbrev cF:List (ℕ×ℕ):=[]
abbrev cG:=[(ow,6),(th,6),(vi,6),(mu,6)]
abbrev cH:List (ℕ×ℕ):=[]
abbrev cI:List (ℕ×ℕ):=[]
abbrev cJ:=[(ak7,4)]
abbrev cK:=[(ol,5),(83906880,5),(sf,7)]
abbrev cL:=[(lr,8),(uh,5),(ri,5),(yi,5),(ma,7),(sf,7),(mm,7),(pg,8)]
abbrev Mm:=[(po,5),(lg,5),(232960,5),(mt,7),(208000,5)]
abbrev Mn:=[(30072227584,9)]
abbrev Mo:=[(nj,7),(tp,6),(lj,7),(ol,5),(oe,5),(116480,5)]
abbrev Mp:=[(xz,7)]
abbrev Mq:=[(ve,8),(tp,6),(mw,6),(mu,6)]
abbrev Mr:=[(lg,5)]
abbrev Ms:=[(ai9,5),(lg,5),(ai4,5),(xj,5),(aj0,5),(zl,5),(xi,8),(ac6,8),(tg,7),(zj,7)]
abbrev Mt:=[(lc,6),(ac5,6),(nr,6),(mv,9),(ac2,5),(tg,7),(aa3,10),(49073359725,10),(ab6,6),(lf,10)]
abbrev Mu:=[(ak5,5),(rk,5)]
abbrev Mv:=[(zq,5),(vp,5),(6553625,5),(kp,7),(jz,7),(mr,8),(nl,8),(9666035721,5),(ad7,5)]
abbrev Mw:=[(wr,7),(yh,7),(kp,7),(lj,7),(jz,7),(7341824,5)]
abbrev Mx:=[(8915106,5),(10750528,5),(11010090,5),(ai6,7),(ab5,10),(596379840,7),(vh,10),(og,8),(vg,8),(vi,7)]
abbrev My:=[(td,13)]
abbrev Mz:List (ℕ×ℕ):=[]
abbrev Na:=[(po,5),(42960322560,4),(rk,5),(af2,5)]
abbrev Nb:=[(ti,9),(rd,9),(xh,9)]
abbrev Nc:=[(lg,5),(rv,5),(2665,4)]
abbrev Nd:=[(ou,5),(jr,8),(lc,8),(65431388160,8),(ai7,5),(ut,5),(vx,5),(738200320,5),(uj,7),(um,7)]
abbrev Nf:=[(zp,5)]
abbrev Ng:=[(27917395610,9),(20401173715,9),(sd,6),(ae0,5),(74898,5),(ag4,5),(rm,7),(uc,7),(vb,5)]
abbrev Nh:=dj
abbrev Ni:=dj
abbrev Nj:=dj
abbrev Nk:=[(41439725952,6),(lf,10),(ac6,8),(xi,8),(tg,7),(zj,7),(ru,7),(zk,7),(zl,5),(ai9,5),(lg,5),(ai4,5),(xj,5),(aj0,5),(ac5,6),(lc,6),(nr,6),(aa3,10),(rf,5),(ai3,5),(rv,5),(zm,5)]
abbrev Nl:=[(we,5)]
abbrev Nm:=[(vx,5),(lp,8),(wj,5),(pf,5),(jh,7),(jf,7),(jr,7),(ae6,6)]
abbrev Nn:=[(jr,8),(vx,5),(469762076,5),(jh,8),(lp,7),(kr,7)]
abbrev No:=[(kr,8),(oq,5),(ae9,5),(jm,8),(jr,7),(jf,7)]
abbrev Np:=[(ag6,5),(yn,5),(s2,5),(nh,7),(oh,5)]
abbrev Nq:=[(jf,8),(ae6,6),(oq,5),(wj,5),(nn,5),(lp,7),(kr,7),(31625052189,9)]
abbrev Nr:=[(18538824768,5),(vx,5),(jr,7),(jf,7),(kr,7),(lp,7),(jh,7),(oq,5),(wh,5),(ah1,5),(wj,5),(rg,5),(285213777,5),(ri,5),(201327372,5),(ni,5),(jm,7)]
abbrev Ns:=[(wr,8)]
abbrev Nt:=[(mr,8)]
abbrev Nu:=[(wr,7),(uc,6),(rm,6),(uf,7),(ak5,5)]
abbrev Nv:=[(pc,5)]
abbrev Nw:=[(mr,7)]
abbrev Nx:=[(rm,7),(ue,8),(2928651,6),(yu,8),(uf,6),(uc,7),(pc,5)]
abbrev Ny:=[(wr,7),(rm,6),(vc,5),(vb,5),(yv,5),(pc,5),(mr,7)]
abbrev Nz:List (ℕ×ℕ):=[]
abbrev Oa:List (ℕ×ℕ):=[]
abbrev Ob:=[(af7,4)]
abbrev Oc:=[(wi,6),(rn,4),(zz,5)]
abbrev Od:=[(vw,4),(jm,6),(pt,7),(jh,7),(jr,7)]
abbrev Oe:=[(yf,4),(nl,6),(yd,6)]
abbrev Of:=[(lz,9)]
abbrev Og:=[(yd,6),(mr,6),(uf,7),(rc,10),(ko,10),(s5,7),(sh,8),(nj,6),(ul,10),(s3,10),(vc,5)]
abbrev Oh:=[(nl,8)]
abbrev Oi:=[(nj,8)]
abbrev Oj:=[(rt,4),(po,5)]
abbrev Ok:=[(nj,7),(nl,7),(rm,7),(nt,8)]
abbrev Ol:=[(99864,4)]
abbrev Om:=[(wi,6),(rg,4),(233016,5),(671091240,4),(uj,6)]
abbrev On:=[(nl,7),(ak4,7),(sh,6),(mm,6),(nj,7),(7341824,5),(vp,5),(7340060,5),(zq,5)]
abbrev Oo:=[(kp,7),(7340060,5),(ll,8),(md,5),(ou,5),(rh,7),(jh,7),(nv,8)]
abbrev Op:=[(ix,10),(ot,10),(im,10),(jc,10),(jh,7),(lj,7),(732695275,10),(956538489,10),(64440483900,10),(la,12)]
abbrev Oq:=[(jm,8),(nh,8),(kr,8),(lx,8)]
abbrev Os:=[(sj,4)]
abbrev Ot:=[(1864128,6)]
abbrev Ou:=[(mm,7),(ol,5)]
abbrev Ov:=[(uu,8),(ol,5),(wg,6),(sg,8)]
abbrev Ow:=[(od,9),(mb,9),(wk,9),(xu,10),(wf,8),(oe,5),(ux,5),(ut,5),(si,5)]
abbrev Ox:=[(mm,8)]
abbrev Oy:List (ℕ×ℕ):=[]
abbrev Oz:=[(nj,7),(ml,7),(nt,8),(nl,7)]
abbrev Pa:=[(ol,5),(mm,7),(yp,8),(ml,7)]
abbrev Pb:=[(mm,7),(ak7,4),(uh,5),(sj,5),(zq,5),(nl,7)]
abbrev Pc:=[(nt,8),(mm,7),(ol,5),(sj,5),(vp,5)]
abbrev Pd:=[(md,5),(rb,5),(ow,7),(nd,7)]
abbrev Pe:=[(ma,7),(lx,7),(ae9,5),(kr,7),(jm,7),(yl,8)]
abbrev Pf:=[(yg,8),(ag4,5),(oq,5),(kn,10),(lr,9),(ue,9),(kz,9),(lz,10)]
abbrev Pg:=[(rp,12)]
abbrev Ph:=[(ri,5)]
abbrev Pi:=[(ku,10),(vo,9),(pe,7),(ma,7),(xt,7),(6543114630,6),(rx,10),(aj5,5)]
abbrev Pj:=[(yr,12)]
abbrev Pk:=[(ow,8)]
abbrev Pl:=dk
abbrev Pm:=[(ae2,5),(tm,6)]
abbrev Pn:=[(ml,7),(nj,7),(sg,8),(lh,8)]
abbrev Po:=[(ow,7),(lj,6),(nd,6),(lh,8),(3670912,5),(ol,5),(oe,5),(si,5)]
abbrev Pp:=[(wf,8),(ut,5),(lw,10),(xv,8),(s8,8),(wo,8)]
abbrev Pq:List (ℕ×ℕ):=[]
abbrev Pr:=[(596520960,5),(11814088704,5),(38168309760,5),(45108338688,5)]
abbrev Ps:=[(ac3,8),(ab1,8),(xv,8),(s8,8),(ky,5),(48318569325,8)]
abbrev Pt:=[(mo,10),(ix,10),(ku,10),(sh,7),(ul,11),(392000983,11),(pd,10)]
abbrev Pu:=[(lz,11)]
abbrev Pv:=[(oq,5),(rh,7),(kr,7),(ul,11),(mm,7),(ix,10),(kn,10),(pg,9),(zo,5)]
abbrev Pw:=[(mm,6)]
abbrev Px:=[(2359881,5),(s4,8),(ix,10),(pd,10),(mo,10),(kn,10),(lz,10),(kz,8),(ri,5),(369190294,7),(aj4,8),(408944664,5),(zq,5),(uh,5),(af7,5),(vc,5),(zo,5),(yg,7),(vp,5),(nl,7),(mr,7),(rh,7),(pg,8)]
abbrev Py:=[(vo,9)]
abbrev Pz:=[(lk,9)]
abbrev Qa:=[(tu,9)]
abbrev Qb:=[(29451091995,10)]
abbrev Qc:=[(lk,8),(wn,6),(xp,8),(32220119070,8),(s4,7)]
abbrev Qd:=[(2665,4),(8915106,5),(9177280,5),(10750528,5),(11012736,5),(og,7)]
abbrev Qe:=[(np,9)]
abbrev Qf:=[(13581504,9)]
abbrev Qg:=[(va,8)]
abbrev Qh:=[(mq,6),(lx,7),(nh,7),(lk,8)]
abbrev Qi:=[(ms,10)]
abbrev Qj:=[(tp,6),(oc,6),(af2,5),(va,7),(rv,5),(mt,7)]
abbrev Qk:=dh
abbrev Ql:=[(sc,8),(xn,6),(kp,6),(oe,5),(xw,5),(13958643725,4),(22548664320,4),(xo,4),(31146233856,8)]
abbrev Qm:=[(li,10)]
abbrev Qn:=[(xp,8),(ra,6),(ad4,6),(pe,7),(aj5,5)]
abbrev Qo:=[(li,10)]
abbrev Qp:=di
abbrev Qq:=di
abbrev Qr:=[(ae4,6)]
abbrev Qs:=[(oe,5),(mh,7),(lj,6),(tm,6),(ol,5)]
abbrev Qt:=[(mw,6)]
abbrev Qu:=[(mw,6),(kk,8),(ml,6),(nj,6),(lh,7),(sg,7),(7989120,7),(ak6,4)]
abbrev Qv:=[(xn,6),(oe,5),(sc,8),(xl,9),(xw,5),(ae4,6),(rc,9)]
abbrev Qw:=[(ro,10),(jw,11),(ju,11),(ab4,11)]
abbrev Qx:=[(ro,10)]
abbrev Qy:=dp
abbrev Qz:=[(rp,11),(ku,10)]
abbrev Ra:=[(ix,10),(im,10)]
abbrev Rb:=dr
abbrev Rc:=[(mo,10),(lz,10)]
abbrev Rd:=[(im,10),(ix,10)]
abbrev Re:=dr
abbrev Rf:=dq
abbrev Rg:=[(ix,10)]
abbrev Rh:=[(mo,10)]
abbrev Ri:=[(ix,10)]
abbrev Rj:=dp
abbrev Rk:=[(nj,6),(nl,6),(sh,6),(ml,6),(mm,6),(rm,6),(7987230,7),(7866270,7),(7456540,7),(5858710,7),(nt,7),(yp,7),(ak6,4),(ak7,4)]
abbrev Rl:=[(vw,4)]
abbrev Rm:=[(uq,6),(mq,6),(aj1,4),(nn,4),(5768576,4)]
abbrev Rn:=[(yc,4),(yj,4),(nn,4),(pf,4),(jf,6),(jr,6),(jh,6),(kr,6),(lp,6),(jm,6),(wd,7),(pt,7),(tk,5),(vq,7),(jf,7),(oq,5),(ni,5)]
abbrev Ro:=[(yc,4),(yj,4),(nn,4),(pf,4),(jf,6),(jr,6),(jh,6),(kr,6),(lp,6),(jm,6),(wd,7),(pt,7),(tk,5),(vq,7),(jm,7),(kr,7)]
abbrev Rp:=[(yc,4),(yj,4),(nn,4),(pf,4),(jf,6),(jr,6),(jh,6),(kr,6),(lp,6),(jm,6),(wd,7),(pt,7),(tk,5),(vq,7),(jh,7),(jr,7)]
abbrev Rq:=[(yc,4),(yj,4),(nn,4),(pf,4),(jf,6),(jr,6),(jh,6),(kr,6),(lp,6),(jm,6),(wd,7),(pt,7),(tk,5),(vq,7)]
abbrev Rr:=[(ya,6),(pe,6),(kr,6),(lr,8),(kn,9),(ue,8),(ko,9),(kz,8),(s3,9),(yh,6),(ix,9),(ku,9),(yf,4)]
abbrev Rs:=[(ks,7),(rh,6),(kp,7),(jz,7)]
abbrev Rt:=[(jm,7),(jz,6),(rh,7),(kp,6),(ni,5),(zo,5)]
abbrev Ru:=[(jm,8)]
abbrev Rv:=dm
abbrev Rw:=[(jm,7),(ks,7),(xw,5),(md,5),(ou,5),(ri,5),(ni,5)]
abbrev Rx:=[(jd,11),(yq,12),(vo,9),(mz,10),(ro,10)]
abbrev Ry:=[(ro,10),(jq,10),(ko,10),(uk,10),(42540628416,11)]
abbrev Rz:=dl
abbrev Sa:=[(af4,9)]
abbrev Sb:=[(ko,10)]
abbrev Sc:=dg
abbrev Sd:=[(mz,10)]
abbrev Se:=[(uq,6),(mq,6),(xt,7),(wn,6),(ml,7)]
abbrev Sf:=[(yq,12),(xt,7),(lk,8),(ic,11),(xk,10),(th,7),(aa5,8),(ro,10),(jq,10),(aa2,11),(ab4,11),(ju,11),(wn,6)]
abbrev Sg:=dh
abbrev Sh:=[(pp,10)]
abbrev Si:=dk
abbrev Sj:=[(zp,4)]
abbrev Sk:=[(nq,6)]
abbrev Sl:=[(mi,8),(vz,8)]
abbrev Sm:=[(ac8,10)]
abbrev Sn:=[(af6,5)]
abbrev So:=[(rb,5),(jz,6),(uv,5),(mj,6),(jz,7)]
abbrev Sp:=[(rb,5),(jz,6),(uv,5),(mj,6),(mi,7),(mi,8)]
abbrev Sq:=[(rb,5),(jz,6),(uv,5),(mj,6),(mi,7),(xx,4),(af1,6)]
abbrev Sr:=[(rb,5),(jz,6),(uv,5),(mj,6),(mi,7)]
abbrev Ss:=[(kk,8),(jo,9),(pw,5),(rb,5),(kp,6),(lj,6),(tp,6)]
abbrev Su:=dg
abbrev Sv:=dl
abbrev Sw:=dg
abbrev Sx:=[(mv,9)]
abbrev Sy:=[(ra,6),(jf,6),(mv,8),(oh,5),(ac2,5),(kx,8),(oc,6),(pl,9)]
abbrev Sz:=[(tj,11)]
abbrev Ta:=[(uq,6),(nd,6),(kx,8),(5768576,4),(mq,6),(vz,7),(ye,7)]
abbrev Tb:=[(ux,5)]
abbrev Tc:=[(nh,6),(mq,6)]
abbrev Td:=[(af6,5),(af0,4),(tx,4)]
abbrev Te:=[(vb,5),(mw,6),(rm,6),(pu,7),(tx,4),(vt,7),(sd,5)]
abbrev Tf:=[(lv,10),(jf,7),(uo,8),(mz,9),(yw,6),(py,7),(ng,7),(mq,6),(mg,9),(mh,7)]
abbrev Tg:=[(lv,10),(jf,7),(uo,8),(mz,9),(yw,6),(py,7),(ng,7)]
abbrev Th:=dg
abbrev Ti:=[(ou,5),(ut,5),(ky,5),(wh,5),(jr,7)]
abbrev Tj:=[(af4,9)]
abbrev Tk:=[(ko,10)]
abbrev Tl:=dl
abbrev Tm:=[(kx,8),(ko,9),(zn,6),(s6,6),(oc,7)]
abbrev Tn:=[(jf,6)]
abbrev To:=[(mh,7),(nd,6),(si,5),(pv,8)]
abbrev Tp:=[(uo,7),(py,7),(si,5),(s2,5),(mq,7),(se,7),(lv,10),(mg,9),(mh,7)]
abbrev Tq:=[(mz,9),(yf,4),(uo,7),(mq,6),(yw,6),(ml,6),(ko,9),(si,5),(mg,9),(mh,7)]
abbrev Tr:=dg
abbrev Ts:=[(22900987200,9)]
abbrev Tt:List (ℕ×ℕ):=[]
abbrev Tu:=[(wo,7),(yw,6),(lv,9),(91520,5),(87360,5),(wk,8),(ag3,6),(uu,8)]
abbrev Tv:=[(lv,9),(mz,9),(ra,6),(jf,6),(pw,5),(oh,5),(mg,9)]
abbrev Tw:=dg
abbrev Tx:=[(ml,6),(mq,6),(zn,6),(kx,8),(ko,9),(uv,5),(jf,6),(oc,6),(nh,6),(ts,5)]
abbrev Ty:=[(ot,10),(jc,10)]
abbrev Tz:=[(jf,8)]
abbrev Ua:=[(se,9)]
abbrev Ub:=[(lr,9)]
abbrev Uc:=dh
abbrev Ud:=[(kz,9)]
abbrev Ue:=[(ll,9)]
abbrev Uf:=[(ll,8),(pt,7),(kz,8),(lr,8),(oq,5),(ni,5),(jf,7),(s5,6),(14180156224,7)]
abbrev Ug:=dm
abbrev Uh:=[(ks,7),(s5,7),(jr,6),(lj,6),(jf,6)]
abbrev Ui:=[(ad1,10)]
abbrev Uj:=[(vw,4),(ks,7),(ik,9),(jm,6),(jh,6),(yn,5),(jz,6),(jc,9),(nv,7)]
abbrev Uk:=[(xp,8),(vs,9)]
abbrev Ul:=[(kz,8),(nv,8)]
abbrev Um:=dq
abbrev Un:=[(kz,8),(pt,7),(nv,7)]
abbrev Uo:=[(ll,9)]
abbrev Up:=[(ks,7)]
abbrev Uq:=[(jc,9),(jh,6),(nv,7),(ad0,9),(li,9)]
abbrev Ur:=[(jc,10),(lz,10)]
abbrev Us:=dm
abbrev Ut:=[(jh,6),(ya,6)]
abbrev Uu:=[(ts,5)]
abbrev Uv:=[(ks,7),(ob,7),(ad2,7),(jz,6),(jm,6),(ux,5),(sc,6),(nv,7)]
abbrev Uw:=[(ox,8),(xy,8),(pn,8),(vh,10)]
abbrev Ux:=[(tf,11)]
abbrev Uy:=[(pl,10)]
abbrev Uz:=[(xq,10),(vr,10)]
abbrev Va:=[(np,9)]
abbrev Vb:=[(ms,10)]
abbrev Vc:=[(wz,4),(rn,4),(vj,4)]
abbrev Vd:=[(oc,6),(ra,6),(mu,6),(po,5),(zx,7),(pm,7),(wy,9),(pl,9),(ms,9),(ve,7),(wz,4),(rn,4),(vj,4),(27269529600,4),(zv,7),(zy,7),(26850201600,4)]
abbrev Ve:=[(ac7,11),(iq,12),(ks,7),(ic,11),(io,11),(iz,11),(la,11),(50478189551,11),(jy,10),(jx,11),(je,12),(ja,10),(ik,9),(ab8,7),(ob,7),(zg,9),(pu,7),(ta,7),(vf,7),(mu,6),(jz,6),(ra,6),(jr,6),(yn,5)]
abbrev Vf:=[(yy,10)]
abbrev Vg:=[(pn,8),(10918464,6),(wg,6)]
abbrev Vh:=[(ac3,8),(mb,8),(od,8),(pn,8),(rd,8),(ab1,8),(aa7,9),(xf,9)]
abbrev Vi:=[(mo,10)]
abbrev Vj:=[(tu,9)]
abbrev Vk:=[(lk,9)]
abbrev Vl:=[(ng,9)]
abbrev Vm:=[(s2,5),(si,5),(ae2,5)]
abbrev Vn:=[(si,5),(s2,5),(wc,7),(tb,7),(nd,7)]
abbrev Vo:=[(si,5),(s2,5),(wc,7),(tb,7),(ml,7)]
abbrev Vp:=[(si,5),(s2,5),(wc,7),(tb,7)]
abbrev Vq:=[(wn,6),(lk,8),(jo,9),(af1,6),(mo,9),(lw,9)]
abbrev Js:=[(te,8)]
abbrev Jt:=[(ld,8),(xg,6),(aa7,9),(ac4,6),(rt,4),(562434048,4),(re,8),(aa9,9)]
abbrev Ju:=[(rd,8),(pc,5),(553785408,5),(xy,8)]
abbrev Jv:=[(tv,10)]
abbrev Jw:=[(lr,8),(mb,7),(ur,7),(s8,7),(yx,7),(mb,8)]
abbrev Jx:=[(lr,8),(mb,7),(ur,7),(s8,7),(yx,7)]
abbrev Jy:=[(tv,9),(oe,5),(ky,5),(re,8),(te,8),(ld,8),(49085153325,10)]
abbrev Jz:=[(od,9)]
abbrev Ka:List (ℕ×ℕ):=[]
abbrev Kb:=[(ac0,4)]
abbrev Kc:=[(ld,8),(ur,7),(ac4,6),(te,8),(od,8),(ab2,6),(ab7,6),(re,7)]
abbrev Kd:=[(15179385,10),(ix,10),(rz,11),(ic,11),(aa6,11),(la,11),(iy,11),(jv,11),(wk,8),(od,8),(45801974400,8),(ox,8),(s8,7),(ob,7),(re,7),(oc,6),(rd,8),(971477049,9),(45097331370,8),(xy,8),(jq,9),(zi,7),(mw,6),(nq,6)]
abbrev Ke:=[(io,11),(kn,10)]
abbrev Kf:=[(kn,10),(jc,10)]
abbrev Kg:=[(jf,6),(jh,6),(jr,6),(ik,9),(kn,10),(pu,8)]
abbrev Kh:=[(rc,10),(rz,11)]
abbrev Ki:=[(rp,11)]
abbrev Kj:=dh
abbrev Kk:=[(io,11)]
abbrev Kl:=[(lz,10)]
abbrev Km:=di
abbrev Kn:=di
abbrev Ko:=[(ll,8),(kz,8),(lr,8),(ue,8),(ik,9),(s3,9),(kp,6),(jz,6),(um,6),(lp,6),(s6,6),(kr,6),(io,11)]
abbrev Kp:=[(ll,8),(s6,6),(jz,6),(lr,8),(ue,8),(kz,8),(ya,6),(lp,6),(jm,6),(kn,9),(s3,9),(ts,5)]
abbrev Kq:=dn
abbrev Kr:=[(lv,10),(ku,10)]
abbrev Ks:=[(ku,10),(973319866,10)]
abbrev Kt:=dn
abbrev Ku:=dp
abbrev Kv:=[(xk,10)]
abbrev Kw:=[(rx,10)]
abbrev Kx:=[(rz,11)]
abbrev Ky:=dg
abbrev Kz:=[(jh,6),(zn,6),(ma,6),(vn,8),(pv,7),(yp,7),(ik,9),(ku,9),(uc,6),(kn,9),(kx,8),(jm,6),(120669,7),(ts,5),(tx,4)]
abbrev La:=[(pd,10),(vr,10)]
abbrev Lb:=[(mo,10),(lw,10)]
abbrev Lc:=[(xk,10),(pp,10)]
abbrev Ld:=[(io,11)]
abbrev Le:=dh
abbrev Lf:=[(33814218688,11)]
abbrev Lg:=dq
abbrev Lh:=[(ma,6),(jh,6),(ll,8),(pe,6),(mi,7),(kx,8),(ik,9),(kk,8),(lr,8),(kz,8),(vn,8),(uq,6),(sh,6),(kq,9),(jd,11)]
abbrev Li:=[(ma,6),(jh,6),(ll,8),(pe,6),(mi,7),(kx,8),(ik,9),(kk,8),(lr,8),(kz,8),(vn,8),(uq,6),(sh,6),(kq,9),(io,11)]
abbrev Lj:=[(ma,6),(jh,6),(ll,8),(pe,6),(mi,7),(kx,8),(ik,9),(kk,8),(lr,8),(kz,8),(vn,8),(uq,6),(sh,6),(kq,9)]
abbrev Lk:=[(ac7,11)]
abbrev Ll:=[(rc,10),(xq,10)]
abbrev Lm:=[(ix,10),(kt,10)]
abbrev Ln:=[(rc,10),(im,10)]
abbrev Lo:=dr
abbrev Lp:=[(ja,11)]
abbrev Lq:=[(pp,10)]
abbrev Lr:=[(im,10)]
abbrev Ls:=[(xq,10)]
abbrev Lt:=[(kt,10)]
abbrev Lu:=[(ue,8),(im,9),(pp,9),(ix,9),(kp,6),(oc,6),(jz,6),(ml,6),(yh,6),(tu,7),(tx,4),(22554169344,4),(pv,7),(yp,7)]
abbrev Lv:=[(ic,11),(iu,12),(zt,12),(td,12),(iq,12),(yq,12),(il,12),(aa4,8),(mv,8),(ll,8),(kz,8),(lr,8),(ue,8),(tv,9),(pl,9),(xd,9),(yy,9),(zg,9),(ko,9),(iw,12),(ip,12),(ta,7),(rm,6),(mu,6),(ts,5),(s9,12),(ik,9),(15441978,7),(zi,7),(ku,9),(ur,7),(tb,7),(wy,9),(s3,9),(kx,8),(vf,7),(pd,9),(kq,9),(kk,8),(5059795,7),(839068850,7),(ix,9),(os,7),(uk,9),(nr,6),(rq,6),(vg,7),(ld,7)]
lemma c6:(((((((((((V (X 48720) yw mw Z Z)&&(V (X 600) ra yw Z Z))&&((V (X 259680) mq ra Z Z)&&(V fw sf mq Z Z)))&&((V (X 43352) yh sf Z Z)&&(V (X 852) jz yh Z Z)))&&((V (X 546000) nr jz Z Z)&&(V (X 2) lc nr Z Z)))&&(((((V (X 540000) jf lc Z Z)&&(V eh ac5 jf Z Z))&&((V (X 300) ad4 mw Z Z)&&(V eo tp ad4 Z Z)))&&((V (X 2) ak5 af3 ec dv)&&(V (X 217525) nn ak5 ea ec)))&&((V (X 182916) yi nn ds ea)&&(V (X 261241) ah1 yi dw ds))))&&(((((V gg wh ah1 dw dw)&&(V (X 2) nr lc dw dw))&&((V (X 560400) jz nr ed dw)&&(V (X 43814) ks jz dx ed)))&&((V (X 992787) jf ks ea dx)&&(V (X 18962) kp jf dt ea)))&&((V (X 2) lj kp dt dt)&&(V (X 345624) rk rk dz dt))))&&(((((V (X 65044) rf rk dz dz)&&(V (X 2883) pw rf dx dz))&&((V (X 187512) oh pw dx dx)&&(V gj rb oh dx dx)))&&((V (X 890629) lg vm dy dw)&&(V (X 34608) lg lg dz dy)))&&((V (X 1002792) md lg ds dz)&&(V (X 43680) md md dt ds))))&&((((((((en.all (fun a=>dt.contains a))&&(en.all (fun a=>dx.contains a)))&&((V (X 705864) mv kk er en)&&(V eh ac2 pw dx dx)))&&((V (X 87288) uf ks ec dx)&&(V (X 281139) uf uf eb ec)))&&((V fz s5 uf eb eb)&&(V eh ai6 s5 dz eb)))&&(((((V fr sf ai6 ds dz)&&(V fw mq sf ds ds))&&((V (X 609600) tg mq dz ds)&&(V (X 397969) 42960161280 lg ec dz)))&&((ek.all (fun a=>ec.contains a))&&(ek.all (fun a=>dz.contains a))))&&((V (X 47760) ru mu ek ek)&&(V (X 1002792) ks ru ee ek))))&&(((((V (X 71196) lj ks fl ee)&&(V fz yd mr Z Z))&&((V (X 140042) uj yd Z Z)&&(V (X 2) wi uj Z Z)))&&((V (X 344440) uc wi Z Z)&&(V fk rm uc Z Z)))&&((V (X 86460) mm rm Z Z)&&(V (X 844) ow mm Z Z))))&&(((((V fo um uj Z Z)&&(V (X 17520) ml um Z Z))&&((V (X 840) nd ml Z Z)&&(V eh th nd Z Z)))&&((V eo vi lc Z Z)&&(V (X 518460) mu mw Z Z)))&&((V eo aa4 xe Z Z)&&(V ga mv aa4 Z Z)))))&&((((((((V (X 474387) ll mv Z Z)&&(V (X 228) lr ll Z Z))&&((V (X 10081) uh pc ds dv)&&(V (X 606480) zm uh dz ds)))&&((V fr ri zm ds dz)&&(V (X 145) 79040 rg Z Z)))&&((V (X 17521) ak7 79040 Z Z)&&(V eo ma mm ds ds)))&&(((((V fr ol rk ds dz)&&(V (X 993604) 83906880 rf ds dz))&&((V (X 17284) pg mb ds ds)&&(V fp pd mo eb ds)))&&((V (X 29681) im pd ec eb)&&(eu.all (fun a=>ec.contains a))))&&((V (X 17284) sj ol ds ds)&&(V (X 735360) xj sj dz ds))))&&(((((V (X 4) po xj dz dz)&&(V (X 416148) 208000 pw ec dx))&&((V fk zp 208000 ec ec)&&(V (X 53280) 232960 zp ec ec)))&&((V (X 606240) zk ma dz ds)&&(V fk zj zk dz dz)))&&((V eo og zj dz dz)&&(V (X 207388) va og dy dz))))&&(((((V gk xz va ea dy)&&(V gi s6 xz ea ea))&&((V (X 46322) mr s6 dt ea)&&(V (X 262387) mr mr dv dt)))&&((V (X 365282) mt mr ec dv)&&(V (X 536821) 30072227584 np fd ek)))&&((V gi ml va dy dy)&&(V fw nj ml dt dy)))))&&((((((((V (X 43224) ol ol dt ds)&&(V (X 649236) ky rk ds dz))&&((V (X 44400) oe ky dt ds)&&(V (X 46694) oh uh ea ds)))&&((V (X 105778) vb oh dt ea)&&(V (X 10082) 116480 vb dt dt)))&&((dt.all (fun a=>a==ie||fd.contains a))&&([4032,ie,gr,gn].all (fun r=>(ie::[4032,gr,gn]).contains r))))&&(((((dt.all (fun a=>a==4032||eu.contains a))&&([4032,gr,gn].all (fun r=>(4032::[gr,gn]).contains r)))&&((dt.all (fun a=>a==gn||en.contains a))&&([gr,gn].all (fun r=>(gn::[gr]).contains r))))&&((dt.all (fun a=>a==gr||fl.contains a))&&([gr].all (fun r=>(gr::[]).contains r))))&&((V eo rx im dt dt)&&(V (X 699880) aa3 rx dz dt))))&&(((((V (X 353762) ob zh dt ea)&&(V (X 139682) ve ob dt dt))&&((V (X 862828) 49073359725 ms er en)&&(V (X 87840) pf yi eb ds)))&&((V eh zl pf dz eb)&&(V gl ai9 zl dz dz)))&&((V fk ai4 zm dz dz)&&(V fk aj0 rf dz dz))))&&(((((V fz nv ob dt dt)&&(V (X 691292) xi nv dz dt))&&((V (X 734880) ac6 pg dz ds)&&(er.all (fun a=>dx.contains a))))&&((er.all (fun a=>dz.contains a))&&(h8 iz 11 14 er)))&&((V gb zq vb dt dt)&&(V (X 518760) ag4 rf eb dz)))))=AB:=by decide +kernel
abbrev sX:=I c6
abbrev sZ:=E c6
abbrev tN:=H c6
abbrev tT:=F c6
abbrev uA:=N (H (I sX))
abbrev uC:=O (F (F sX))
abbrev uK:=I sZ
abbrev vU:=N (H uK)
abbrev vV:=O (H (E sZ))
abbrev wG:=I tN
abbrev wH:=F sZ
abbrev wY:=I sX
abbrev yF:=F tT
abbrev yG:=I tT
abbrev yH:=H tT
abbrev yI:=E tT
abbrev yJ:=F sX
abbrev yK:=H sX
abbrev yL:=E sX
abbrev yN:=F tN
abbrev yO:=H tN
abbrev yP:=E tN
abbrev yQ:=H sZ
abbrev qm:=O (H wY)
abbrev qn:=N (H wG)
abbrev qo:=E sZ
lemma b5:(((((((((((V (X 265272) oq ag4 ea eb)&&(V (X 43280) aj7 oq ea ea))&&((V (X 4446) pc aj7 dt ea)&&(V gb vp pc dt dt)))&&((V (X 519840) ai3 pf dz eb)&&(V eo 11012736 ai3 dz dz)))&&((V fr 3670912 11012736 ds dz)&&(V (X 260670) 6553625 3670912 dt ds)))&&(((((V (X 31680) jz kp dt dt)&&(eu.all (fun a=>dt.contains a)))&&((V fo nj ah6 eu eu)&&(V (X 11522) mr nj es eu)))&&((V (X 2) nl nj es eu)&&(V (X 690497) 9666035721 md dv ds)))&&((V eo ou md ds ds)&&(V (X 691997) ae0 ou dv ds))))&&(((((V (X 60) ad7 ae0 dv dv)&&(es.all (fun a=>dt.contains a)))&&((es.all (fun a=>dv.contains a))&&(V fu me li fj es)))&&((V (X 518700) lf me fy fj)&&(h8 lf 10 14 fy)))&&((V (X 734400) 8915106 sj dz ds)&&(V (X 541200) yv lg eb dz))))&&(((((V eh 10750528 yv dz eb)&&(V (X 614881) 11010090 pc ed dt))&&((V (X 172952) wr s5 dt eb)&&(V fp yh wr dt dt)))&&((V (X 18960) 7341824 nn dt ea)&&(V gc ot ot ed dt)))&&((V (X 906927) vr ot eb ed)&&(V eh ab5 vr dz eb))))&&((((((((V (X 47520) ru tg dz dz)&&(V (X 480) 596379840 ru dz dz))&&((V (X 474267) vh ab5 ed dz)&&(V (X 699868) og nj fc eu)))&&((V (X 790227) vg pg ed ds)&&(V eo vi lc ed dw)))&&((fc.all (fun a=>dz.contains a))&&(fc.all (fun a=>ed.contains a))))&&(((((h8 aa1 13 14 fc)&&(V (X 10961) rt xx ef ei))&&((V (X 43680) 42960322560 rt ef ef)&&(V (X 734404) af2 sj dz ds)))&&((ef.all (fun a=>dz.contains a))&&(V (X 47760) ti xh ef ef)))&&((V (X 52320) rd ti ef ef)&&(h8 tf 11 14 ef))))&&(((((V (X 55440) we ou ea ds)&&(V gg ou we dt ea))&&((V (X 534276) jf ru ex ek)&&(V gg jr jf fb ex)))&&((V (X 537120) lc jf fb ex)&&(V (X 47520) rv lg dy dy)))&&((V (X 34608) rv rv dz dy)&&(V (X 172613) 2665 rt ek ef))))&&(((((V (X 979468) 65431388160 rq fb ek)&&(V (X 173059) ai7 oh dw ea))&&((V (X 11318) ky pc dx dv)&&(V (X 44196) ut ky dw dx)))&&((V eh vx vm dw dw)&&(V (X 537120) 738200320 nn dt ea)))&&((V (X 53280) uj xz dt ea)&&(V gg um s6 dt ea)))))&&((((((((fb.all (fun a=>dt.contains a))&&(fb.all (fun a=>dw.contains a)))&&((V (X 836680) lf zu ek fb)&&(h8 lf 10 14 ek)))&&((V (X 916487) 27917395610 np fg ek)&&(V (X 518764) 20401173715 ti fg ef)))&&((V (X 916247) sd nq eb ec)&&(V fk 74898 ag4 eb eb)))&&(((((V (X 228707) uc xz du ea)&&(V (X 103825) uc uc eb du))&&((V fk rm uc eb eb)&&(V (X 97997) vb ol dv ds)))&&((fg.all (fun a=>eb.contains a))&&(fg.all (fun a=>dv.contains a))))&&((V (X 518700) lf me fx fg)&&(h8 lf 10 14 fx))))&&(((((V eo 41439725952 th Z Z)&&(dz.all (fun a=>a==4032||ek.contains a)))&&(([63,4032,gu,gn].all (fun r=>(4032::[63,gu,gn]).contains r))&&(dz.all (fun a=>a==63||fx.contains a))))&&(([63,gu,gn].all (fun r=>(63::[gu,gn]).contains r))&&(dz.all (fun a=>a==gn||er.contains a))))&&(([gu,gn].all (fun r=>(gn::[gu]).contains r))&&(dz.all (fun a=>a==gu||fy.contains a)))))&&((((([gu].all (fun r=>(gu::[]).contains r))&&(h8 iz 11 14 dz))&&((V eh tj iz eb dz)&&(h8 tj 11 14 et)))&&((et.all (fun a=>eb.contains a))&&(V (X 520080) lp og fm fc)))&&((V (X 178807) wj aj7 dw ea)&&(V eh jh nr dw dw)))))&&((((((((V (X 21602) jf jh dw dw)&&(V (X 2) jr jh dw dw))&&((V (X 810555) ae6 ae1 dw ea)&&(fm.all (fun a=>dw.contains a))))&&((fm.all (fun a=>eb.contains a))&&(V (X 18722) 469762076 nn dt ea)))&&((V (X 71684) jh ks fb ee)&&(V (X 544) lx ma ds ds)))&&(((((V (X 467185) lx lx dw ds)&&(V (X 1498) jm lx dw dw))&&((V (X 87108) lp jm dw dw)&&(V (X 708) kr jm dw dw)))&&((V (X 649680) kr og ep fc)&&(V (X 993600) oq rf ds dz)))&&((V (X 22152) ae9 yi ds ds)&&(V (X 650772) jm og ep fc))))&&(((((ep.all (fun a=>ds.contains a))&&(ep.all (fun a=>dw.contains a)))&&((V (X 995584) ag6 rf ds dz)&&(V (X 474927) yn we dx ea)))&&((V eo s2 ag6 ds ds)&&(V (X 4864) nh ma ds ds)))&&((ee.all (fun a=>ds.contains a))&&(ee.all (fun a=>dx.contains a)))))&&(((((V (X 992787) 31625052189 ng ex ee)&&(ex.all (fun a=>dw.contains a)))&&((ex.all (fun a=>ea.contains a))&&(V (X 810555) 18538824768 we dw ea)))&&((V (X 853827) ni oh dw ea)&&(V (X 708) oq ni dw dw)))&&((V (X 51925) rg pf dw eb)&&(V (X 216708) 285213777 ni dw dw)))))=AB:=by decide +kernel
abbrev q6l:=H (E b5)
abbrev q6r:=H b5
abbrev tG:=I b5
abbrev tJ:=F b5
abbrev tM:=E b5
abbrev tW:=O (E q6l)
abbrev uB:=F (F q6r)
abbrev uG:=N (I (F tM))
abbrev uM:=E q6r
abbrev uT:=E (F tG)
abbrev uW:=I q6r
abbrev vW:=H tJ
abbrev vX:=E tM
abbrev wI:=I tG
abbrev wJ:=H q6r
abbrev wK:=F q6l
abbrev wZ:=I tJ
abbrev xL:=N (F vW)
abbrev xM:=O (H uW)
abbrev xN:=O (F uM)
abbrev xP:=N (F vX)
abbrev xY:=O (H uM)
abbrev yS:=F tJ
abbrev yT:=E tJ
abbrev yV:=H tG
abbrev yW:=E tG
abbrev yX:=I tM
abbrev ql:=F q6r
abbrev qp:=O (H wI)
abbrev qq:=N uB
abbrev qr:=F tM
abbrev q1b:=N (E q6l)
abbrev q1c:=F tG
lemma b9:(((((((((((V fp ri wj dw dw)&&(V (X 710) 201327372 wh dw dw))&&((dw.all (fun a=>a==gp||ex.contains a))&&([gp,gv,gy,gm].all (fun r=>(gp::[gv,gy,gm]).contains r))))&&((dw.all (fun a=>a==gv||ep.contains a))&&([gv,gy,gm].all (fun r=>(gv::[gy,gm]).contains r))))&&((dw.all (fun a=>a==gy||fb.contains a))&&([gy,gm].all (fun r=>(gy::[gm]).contains r))))&&(((((dw.all (fun a=>a==gm||fm.contains a))&&([gm].all (fun r=>(gm::[]).contains r)))&&((h8 ik 10 14 fm)&&(V (X 886914) wr mu fl ek)))&&((V fk rm uc du du)&&(V fp kz lr Z Z)))&&((V fz ue kz Z Z)&&(V (X 86520) uf sf Z Z))))&&(((((fd.all (fun a=>du.contains a))&&(fd.all (fun a=>dt.contains a)))&&((V (X 1500) vc vb dt dt)&&(V (X 119028) yv md dt dt)))&&(([63,4032,ie,gr].all (fun r=>(ie::[63,4032,gr]).contains r))&&([63,4032,gr].all (fun r=>(4032::[63,gr]).contains r))))&&((dt.all (fun a=>a==63||es.contains a))&&([63,gr].all (fun r=>(63::[gr]).contains r)))))&&(((((V fu rc kt eb dt)&&(V (X 615240) rn vj Z Z))&&((V (X 64800) wz rn Z Z)&&(V (X 465108) af0 wz Z Z)))&&((V (X 4386) tx af0 Z Z)&&(V (X 95088) vw tx Z Z)))&&((V (X 300) pe rm Z Z)&&(V fk lp pe Z Z))))&&((((((((V (X 86952) jm lp Z Z)&&(V (X 21663) af7 sj Z Z))&&((V (X 1023438) zz af6 Z Z)&&(V eo vf ta Z Z)))&&((V (X 171360) ob vf Z Z)&&(V (X 172828) pu ob Z Z)))&&((V (X 300) pt pu Z Z)&&(V eo jh kp dt dt)))&&(((((V gg jr jf dt ea)&&(V (X 274120) ko ik ev en))&&((V eh sh og ev fc)&&(V fo ya wi Z Z)))&&((V eo nl ya Z Z)&&(V (X 2) nj nl Z Z)))&&((V (X 151680) yf rn Z Z)&&(V (X 265480) s3 ik ev en))))&&(((((V gk vc wj ed dw)&&(ev.all (fun a=>eb.contains a)))&&((ev.all (fun a=>ed.contains a))&&(h8 il 12 14 ev)))&&((h8 me 10 14 fj)&&(V (X 274120) ko ik ec dw)))&&((h8 ko 10 14 gf)&&(gf.all (fun a=>ec.contains a)))))&&(((((h8 me 10 14 fg)&&(h8 tj 11 14 eb))&&((V (X 878440) la iz en er)&&(h8 la 11 14 en)))&&((h8 ik 10 14 fb)&&(V (X 474387) jd iz ed dz)))&&((h8 jd 11 14 fl)&&(fl.all (fun a=>ed.contains a))))))&&((((((((V (X 878440) la iz dt dz)&&(h8 la 11 14 fd))&&((h8 la 11 14 eu)&&(h8 li 10 14 es)))&&((V (X 17282) nl ml dt dy)&&(V (X 873394) nt os fd ef)))&&((V (X 360) 99864 rg Z Z)&&(V eh 671091240 rg Z Z)))&&(((((V (X 344320) 419534425 ai2 Z Z)&&(V gk ak4 419534425 Z Z))&&((V fp sh mm Z Z)&&(V gb 7340060 6553625 dt dt)))&&(([63,4032,ie].all (fun r=>(ie::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r))))&&(([63].all (fun r=>(63::[]).contains r))&&(V (X 86520) rh mr dt dt))))&&(((((V (X 518520) 732695275 kt dt dt)&&(V (X 131280) 956538489 ix dt dt))&&((V eh tn lf eb dz)&&(V (X 474747) jo tn ed eb)))&&((V (X 29681) 64440483900 jo dt ed)&&(V (X 474927) kq ik ds dw)))&&((h8 kq 10 14 ee)&&(V (X 653644) nh og ep fc))))&&(((((V (X 649324) lx og ep fc)&&(h8 lw 10 14 ep))&&((h8 kq 10 14 ff)&&(ff.all (fun a=>ds.contains a))))&&((V (X 648048) od rd eg ef)&&(V fr mb rd eg ef)))&&((V (X 994080) wk ti eg ef)&&(V (X 4) 1864128 ak8 du dv)))))&&((((((((V (X 202567) tm ak8 ds dv)&&(V (X 17761) ab2 tm du ds))&&((V eo xg ab2 du du)&&(V (X 560160) wg xg du du)))&&((V (X 728) sg nt ds ds)&&(eg.all (fun a=>du.contains a))))&&((eg.all (fun a=>ds.contains a))&&(V (X 1208) wf nt ds ds)))&&(((((V eo oe ky ds ds)&&(V (X 994108) ux rf ds dz))&&((V eo ut ol ds ds)&&(V fw si ol ds ds)))&&((h8 ae7 11 14 eg)&&(h8 ko 10 14 fq)))&&((fq.all (fun a=>ec.contains a))&&(V (X 4324) yl wf ds ds))))&&(((((V (X 236856) yg yl ea ds)&&(V (X 5772) ag4 ag4 ea eb))&&((V fr mm og ff fc)&&(V (X 475740) nd mt ee ef)))&&((V (X 18180) nj nd eg ee)&&(V (X 900) ml nd eg ee)))&&((V (X 485042) nl mt eg ef)&&(V (X 554393) yp os fq ef))))&&(((((V (X 173041) ml ml ec dy)&&(fq.all (fun a=>ds.contains a)))&&((V gb zq vb dv dv)&&(V gb nl mr dv dv)))&&((fa.all (fun a=>ds.contains a))&&(fa.all (fun a=>dv.contains a))))&&((V (X 2) vp ol ds ds)&&(ds.all (fun a=>a==63||fa.contains a))))))=AB:=by decide +kernel
abbrev q6j:=O (E (F (E b9)))
abbrev q6o:=H (E (E b9))
abbrev tE:=F b9
abbrev tK:=E b9
abbrev tO:=I b9
abbrev tS:=H b9
abbrev uO:=F (H tE)
abbrev vY:=N (H (F tK))
abbrev wD:=O q6o
abbrev wL:=H tO
abbrev xA:=I tE
abbrev xB:=I tK
abbrev xI:=N q6o
abbrev xO:=F tE
abbrev xQ:=E tS
abbrev xR:=E tK
abbrev yZ:=H tE
abbrev zA:=E tE
abbrev zB:=F tO
abbrev zC:=I tO
abbrev zD:=E tO
abbrev zE:=F tS
abbrev zG:=I tS
abbrev zH:=H tS
abbrev zJ:=H tK
abbrev qs:=N uO
abbrev q1e:=F tK
lemma c0:((((((((((([63,4032,ie,gr].all (fun r=>(63::[4032,ie,gr]).contains r))&&(ds.all (fun a=>a==4032||fq.contains a)))&&(([4032,ie,gr].all (fun r=>(4032::[ie,gr]).contains r))&&(ds.all (fun a=>a==ie||eg.contains a))))&&(([ie,gr].all (fun r=>(ie::[gr]).contains r))&&(ds.all (fun a=>a==gr||ff.contains a))))&&((V (X 100961) ix ix dv ds)&&(V eo ku ix dv dv)))&&(((((V fk kn ku dv dv)&&(V (X 844) ow mm ds ds))&&((V (X 187464) kx kk ei ee)&&(V (X 474063) lr kx ew ei)))&&((V (X 560321) ue kk ew ee)&&(V (X 560201) kz kk ew ee)))&&((V fr kr zk ds dz)&&(V (X 1992) jm ma ds ds))))&&(((((V (X 878440) ro lw dy ds)&&(V eo jq ro dy dy))&&((V (X 1006083) lz jq dv dy)&&(ew.all (fun a=>ea.contains a))))&&((ew.all (fun a=>dv.contains a))&&(V (X 204507) ku ix ec dt)))&&((V (X 181480) ku ku dw ec)&&(V (X 186135) lk rd ei ef))))&&(((((V (X 50084) vo lk em ei)&&(V (X 300) pe rm dw du))&&((V (X 670) ma lx dw dw)&&(V (X 181476) xt lx dy ds)))&&((V (X 261267) 6543114630 aj6 dw ds)&&(V (X 102161) rx kt dw dt)))&&((V (X 174567) aj5 uh dw ds)&&(em.all (fun a=>dw.contains a)))))&&((((((((em.all (fun a=>dy.contains a))&&(V (X 387627) yr ac9 fg em))&&((V (X 648844) ow og ff fc)&&(V (X 329358) ae2 233016 Z Z)))&&((V eh jr lc Z Z)&&(V eo lj jr Z Z)))&&(([ie,gr,gn].all (fun r=>(ie::[gr,gn]).contains r))&&(ds.all (fun a=>a==gn||ee.contains a))))&&(((((V (X 664001) kt im dv ds)&&(V fz pd kt dv dv))&&((V fp mo pd dv dv)&&(V (X 17305) kn kn ea dv)))&&((V gk ix kn dy ea)&&(V (X 727012) sh mt ey ef)))&&((V (X 2676) xv nt ds ds)&&(V (X 1930) s8 wf ds ds))))&&(((((V (X 4) wo yl ds ds)&&(V (X 829601) ul ae8 dv ds))&&((V (X 906723) ox lh du ds)&&(V (X 545760) ld ox du du)))&&((V (X 2) pn ld du du)&&(V (X 21840) ac3 pn du du)))&&((V eo ab1 pn du du)&&(V (X 696840) 596520960 tw ej em))))&&(((((V fz 11814088704 tw ej em)&&(V (X 695880) 38168309760 tw ej em))&&((V (X 607800) 45108338688 tw ej em)&&(V (X 354512) 48318569325 ab3 eg ej)))&&((V (X 1009960) 392000983 aa8 ey eg)&&(ey.all (fun a=>dv.contains a))))&&((ey.all (fun a=>dy.contains a))&&(V (X 287660) lz lw es ep)))))&&((((((((V (X 86520) rh mr dv dv)&&(V gk kn ix ds ds))&&((V (X 994084) pg ti fa ef)&&(V (X 86760) zo af3 dv dv)))&&((V (X 119028) 2359881 ad7 dv dv)&&(V (X 95057) yu nt dv ds)))&&((V fz s4 yu dv dv)&&(V (X 86700) ri vb dv dv)))&&(((((V (X 888013) tb nt Z Z)&&(V (X 241) os tb Z Z))&&((V (X 55442) re os Z Z)&&(V fr ur re Z Z)))&&((V (X 187567) s4 ur Z Z)&&(V (X 181592) 120669 s4 Z Z)))&&((V fk yp 120669 Z Z)&&(V (X 229361) 369190294 yp Z Z))))&&(((((V ga pv lh ds ds)&&(V (X 704476) aa5 pv dy ds))&&((V (X 1036647) ai8 aa5 dv dy)&&(V eh aj4 ai8 dv dv)))&&((V fz 408944664 af3 dv dv)&&(V (X 5518) uh oh dv dx)))&&((V (X 1500) vc vb dv dv)&&(V (X 92160) af7 vc dv dv))))&&(((((V (X 193241) yg 120669 Z Z)&&(V gb vp pc dv dv))&&((V (X 259200) pg aj4 dv dv)&&(dv.all (fun a=>a==gv||fa.contains a))))&&(([gp,gw,gv,gy,gm].all (fun r=>(gv::[gp,gw,gy,gm]).contains r))&&(dv.all (fun a=>a==gy||es.contains a))))&&(([gp,gw,gy,gm].all (fun r=>(gy::[gp,gw,gm]).contains r))&&(dv.all (fun a=>a==gw||ey.contains a))))))&&(((((((([gp,gw,gm].all (fun r=>(gw::[gp,gm]).contains r))&&(dv.all (fun a=>a==gm||fg.contains a)))&&(([gp,gm].all (fun r=>(gm::[gp]).contains r))&&(dv.all (fun a=>a==gp||ew.contains a))))&&(([gp].all (fun r=>(gp::[]).contains r))&&(h8 il 12 14 fa)))&&((h8 kq 10 14 ds)&&(V (X 6000) tu vo ez em)))&&(((((V (X 664061) 29451091995 xu ey eg)&&(V (X 43718) od ox du du))&&((V (X 315819) lk od dy du)&&(V (X 661419) wn wg dy du)))&&((V ft sc uu ds du)&&(V (X 8940) xp sc dy ds)))&&((V (X 181516) 32220119070 lh dy ds)&&(dy.all (fun a=>a==63||ey.contains a)))))&&((((([63,gr,gu,gn].all (fun r=>(63::[gr,gu,gn]).contains r))&&(dy.all (fun a=>a==gr||ez.contains a)))&&(([gr,gu,gn].all (fun r=>(gr::[gu,gn]).contains r))&&(dy.all (fun a=>a==gn||ei.contains a))))&&((dy.all (fun a=>a==gu||em.contains a))&&(V (X 578880) 9177280 yv dz eb)))&&((V (X 297628) np 11274987 ei ek)&&(V (X 48720) 13581504 np ez ei))))&&(((((V gl va ah6 fh eu)&&(V ga nh lx dw dw))&&((V (X 26661) ms kq ej em)&&(V (X 47520) oc mw Z Z)))&&((V gl af2 rk dy dt)&&(V (X 960) mt va dy dy)))&&((dy.all (fun a=>a==ie||ej.contains a))&&(dy.all (fun a=>a==4032||fh.contains a))))))=AB:=by decide +kernel
abbrev q6m:=N (E (E (F c0)))
abbrev tA:=E c0
abbrev tF:=I c0
abbrev tI:=F c0
abbrev tU:=H c0
abbrev uZ:=N (H (E tF))
abbrev vA:=H tA
abbrev vM:=F tI
abbrev vN:=F tF
abbrev vO:=F tA
abbrev wM:=H tI
abbrev wN:=E tA
abbrev xS:=O (H vO)
abbrev xT:=I tA
abbrev zK:=I tI
abbrev zM:=I tF
abbrev zN:=H tF
abbrev zO:=F tU
abbrev zP:=I tU
abbrev zQ:=H tU
abbrev zR:=E tU
abbrev qt:=N (H vM)
abbrev qu:=N (I vM)
abbrev qv:=E tI
abbrev qw:=N (E vN)
abbrev qx:=O (F vN)
abbrev qy:=E tF
abbrev qz:=N (I vA)
abbrev q10:=N (F vA)
lemma a9:((((((((((([gr,gn].all (fun r=>(gr::[gn]).contains r))&&([gn].all (fun r=>(gn::[]).contains r)))&&((ff.all (fun a=>ed.contains a))&&(V (X 2) xn tm ds ds)))&&((V eh jh nr Z Z)&&(V eo kp jh Z Z)))&&((V (X 31680) xw md ds ds)&&(V (X 518417) xo rt ee ef)))&&(((((V (X 31680) 13958643725 xo ee ee)&&(V (X 204494) 22548664320 xo ee ee))&&((V (X 1002748) 31146233856 rq ee ek)&&(V (X 181820) li tn fa em)))&&((V gh rc im ec dt)&&(V (X 992427) 15179385 im du ds)))&&((V fo rc 15179385 du du)&&(V (X 21600) ae4 tm ds ds))))&&(((((V eh kk xe Z Z)&&(V (X 728) sg nt Z Z))&&((V fu 7456540 ak4 Z Z)&&(V (X 204745) 7989120 7456540 Z Z)))&&((V (X 285138) ak6 99864 Z Z)&&(V gh rc im Z Z)))&&(([63,4032,ie,gr,gn].all (fun r=>(ie::[63,4032,gr,gn]).contains r))&&([63,4032,gr,gn].all (fun r=>(4032::[63,gr,gn]).contains r)))))&&((((([63,gr,gn].all (fun r=>(63::[gr,gn]).contains r))&&(V (X 699988) ab4 ja dy ds))&&((ei.all (fun a=>dy.contains a))&&(V (X 707141) jd iy dw dy)))&&((V fk kn ku dw dw)&&(V (X 664001) yr ry ed dt)))&&((V gh yr ry du ds)&&(V fp kr lp Z Z))))&&((((((((V (X 3000) 7987230 s4 Z Z)&&(V (X 204807) 7866270 ak4 Z Z))&&((V (X 260967) 5858710 s4 Z Z)&&(V eo ku ix Z Z)))&&((V fk kn ku Z Z)&&(V (X 229357) aj1 99864 Z Z)))&&((V fw yc aj1 Z Z)&&(V (X 268140) yj 79040 Z Z)))&&(((((V (X 101112) nn 79040 Z Z)&&(V (X 51925) pf rg Z Z))&&((V ga pv lh Z Z)&&(V (X 520385) wd pv Z Z)))&&((V (X 480) uq ra Z Z)&&(V (X 173041) 5768576 ak6 Z Z)))&&((V (X 134400) zv ye Z Z)&&(V (X 344196) vq zv Z Z))))&&(((((V (X 552) ni oq ea ea)&&(Z.all (fun a=>a==gy||dt.contains a)))&&(([gp,gv,gy].all (fun r=>(gy::[gp,gv]).contains r))&&(Z.all (fun a=>a==gv||ds.contains a))))&&(([gp,gv].all (fun r=>(gv::[gp]).contains r))&&(Z.all (fun a=>a==gp||ea.contains a))))&&((V (X 474927) kq ik Z Z)&&(V (X 194661) zg kq Z Z))))&&(((((V gl uk zg Z Z)&&(V gi ko uk Z Z))&&((V fw s3 ko Z Z)&&([63,ie,gr,gu,gp,gw,gv,gy,gm].all (fun r=>(gp::[63,ie,gr,gu,gw,gv,gy,gm]).contains r))))&&((Z.all (fun a=>a==gw||dy.contains a))&&([63,ie,gr,gu,gw,gv,gy,gm].all (fun r=>(gw::[63,ie,gr,gu,gv,gy,gm]).contains r))))&&(([63,ie,gr,gu,gv,gy,gm].all (fun r=>(gv::[63,ie,gr,gu,gy,gm]).contains r))&&([63,ie,gr,gu,gy,gm].all (fun r=>(gy::[63,ie,gr,gu,gm]).contains r))))))&&((((((((Z.all (fun a=>a==gm||eb.contains a))&&([63,ie,gr,gu,gm].all (fun r=>(gm::[63,ie,gr,gu]).contains r)))&&((Z.all (fun a=>a==ie||du.contains a))&&([63,ie,gr,gu].all (fun r=>(ie::[63,gr,gu]).contains r))))&&((Z.all (fun a=>a==63||dv.contains a))&&([63,gr,gu].all (fun r=>(63::[gr,gu]).contains r))))&&((Z.all (fun a=>a==gr||ed.contains a))&&([gr,gu].all (fun r=>(gr::[gu]).contains r))))&&(((((Z.all (fun a=>a==gu||dw.contains a))&&(V fo yq il Z Z))&&((V (X 17472) ks mq ds ds)&&(V fp rh yd Z Z)))&&((V eo kp jh ed dw)&&(V (X 994152) ni rf ds dz)))&&(([63,gr,gu,gn].all (fun r=>(gn::[63,gr,gu]).contains r))&&(ds.all (fun a=>a==gu||ep.contains a)))))&&((((([63,gr,gu].all (fun r=>(gu::[63,gr]).contains r))&&(V (X 993327) mz jc dw ds))&&((h8 jd 11 14 ez)&&(ez.all (fun a=>ed.contains a))))&&((V (X 160101) ko kq ej em)&&(V (X 73701) uk kq ej em)))&&((V eh aa2 jw dy dy)&&(V (X 475053) 42540628416 aa2 du dy))))&&(((((ej.all (fun a=>dy.contains a))&&(ej.all (fun a=>du.contains a)))&&((h8 L0 12 14 ej)&&(h8 ko 10 14 fh)))&&((fh.all (fun a=>ec.contains a))&&(h8 il 12 14 ey)))&&((V (X 135120) af4 np ez ei)&&(V gj lv im ec ec)))))&&(((((((([4032,ie,gr,gu,gn].all (fun r=>(gu::[4032,ie,gr,gn]).contains r))&&([4032,ie,gr,gn].all (fun r=>(4032::[ie,gr,gn]).contains r)))&&((V (X 101681) pp rc dy du)&&(V eo xk pp dy dy)))&&((V (X 510628) th og dy dz)&&(V (X 188680) iy iz ea dz)))&&((h8 iy 11 14 el)&&(el.all (fun a=>ea.contains a))))&&(((((h8 ik 10 14 ex)&&(h8 jd 11 14 fs))&&((fs.all (fun a=>ed.contains a))&&(h8 iy 11 14 fe)))&&((fe.all (fun a=>ea.contains a))&&(h8 ko 10 14 fv)))&&((fv.all (fun a=>ec.contains a))&&(h8 rp 11 14 ew))))&&(((((h8 iy 11 14 ea)&&(V gc jl ja eb ec))&&((V (X 960481) zp sj Z Z)&&(V (X 707319) mi pm el er)))&&((V (X 353043) vz pm el er)&&(V (X 537781) ad3 zz Z Z)))&&((V (X 181720) sd ad3 Z Z)&&(V (X 91264) uv sd Z Z))))&&(((((V ft mi pu Z Z)&&(el.all (fun a=>dx.contains a)))&&((V (X 100860) af1 xn dy ds)&&(ei.all (fun a=>dx.contains a))))&&((dx.all (fun a=>a==gw||ei.contains a))&&([gp,gw,gy].all (fun r=>(gw::[gp,gy]).contains r))))&&((dx.all (fun a=>a==gp||el.contains a))&&([gp,gy].all (fun r=>(gp::[gy]).contains r))))))=AB:=by decide +kernel
abbrev q6n:=H (I a9)
abbrev q6q:=F (H a9)
abbrev tC:=F a9
abbrev tD:=E a9
abbrev tV:=H a9
abbrev tY:=I a9
abbrev uQ:=O (I (E tC))
abbrev uS:=E tD
abbrev uU:=N (H q6n)
abbrev vB:=F tC
abbrev vE:=O (H (E tY))
abbrev vR:=N (I q6n)
abbrev vS:=N (F q6n)
abbrev vT:=O (F q6q)
abbrev vZ:=O (F (I tV))
abbrev wA:=I tD
abbrev wE:=O (I q6q)
abbrev wQ:=E tV
abbrev wR:=F tD
abbrev wS:=O (E uS)
abbrev xC:=H tC
abbrev xD:=O (E q6q)
abbrev xE:=O (H q6q)
abbrev xV:=N (F vB)
abbrev zS:=I tC
abbrev zU:=E tC
abbrev zV:=F tY
abbrev zW:=I tY
abbrev zY:=I tV
abbrev zZ:=H tV
abbrev qa:=H tD
abbrev q12:=O (H uS)
abbrev q15:=O (I wA)
abbrev q17:=E tY
lemma d6:(((((((((((dx.all (fun a=>a==gy||en.contains a))&&([gy].all (fun r=>(gy::[]).contains r)))&&(([gp,gw,gv,gy,gm].all (fun r=>(gp::[gw,gv,gy,gm]).contains r))&&(dx.all (fun a=>a==gv||ee.contains a))))&&(([gw,gv,gy,gm].all (fun r=>(gv::[gw,gy,gm]).contains r))&&([gw,gy,gm].all (fun r=>(gw::[gy,gm]).contains r))))&&((dx.all (fun a=>a==gm||et.contains a))&&(V gc ja jl ea dx)))&&(((((V ft ac7 ja dx ea)&&(V gj lv im ds ds))&&((V eh kx mv et er)&&(V ga lv rx ea dt)))&&((V eh kx mv Z Z)&&(V (X 480) pl uk Z Z)))&&((dx.all (fun a=>a==it||er.contains a))&&([gp,gw,gv,gm,it].all (fun r=>(it::[gp,gw,gv,gm]).contains r)))))&&((((([gp,gw,gv,gm].all (fun r=>(gp::[gw,gv,gm]).contains r))&&([gw,gv,gm].all (fun r=>(gm::[gw,gv]).contains r)))&&(([gw,gv].all (fun r=>(gw::[gv]).contains r))&&([gv].all (fun r=>(gv::[]).contains r))))&&((V (X 188680) iz iy dx dx)&&(V eh tj iz dx dx)))&&((V gi uo zh ea ea)&&(V (X 181464) vz mi Z Z))))&&(((((V (X 3600) py py ea ds)&&(V (X 91264) nh pe Z Z))&&((V ft vt mj dt ec)&&(V gc mg me ed dt)))&&((V fu mh mj ed ec)&&(fs.all (fun a=>ea.contains a))))&&((ea.all (fun a=>a==gr||fs.contains a))&&(V (X 53917) ky uh dw ds))))&&((((((((V (X 353065) af4 xm fj ep)&&(V fw zn um Z Z))&&((V (X 151202) s6 wi Z Z)&&(V (X 566280) oc tg eb dz)))&&((eb.all (fun a=>a==gu||fm.contains a))&&(eb.all (fun a=>a==gn||et.contains a))))&&(([4032,ie,gr,gn].all (fun r=>(gn::[4032,ie,gr]).contains r))&&(eb.all (fun a=>a==gr||ev.contains a))))&&((((([4032,ie,gr].all (fun r=>(gr::[4032,ie]).contains r))&&(eb.all (fun a=>a==ie||fj.contains a)))&&(([4032,ie].all (fun r=>(ie::[4032]).contains r))&&(eb.all (fun a=>a==4032||gf.contains a))))&&(([4032].all (fun r=>(4032::[]).contains r))&&(V (X 2) zy ta Z Z)))&&((V (X 64800) pm zy Z Z)&&(V (X 475680) uo pm Z Z))))&&(((((V (X 61200) po ai7 dx dw)&&(V (X 994800) si po ed dx))&&((fj.all (fun a=>eb.contains a))&&(V (X 236856) 22900987200 ng fe ee)))&&((V gj wo sg Z Z)&&(V gj lv im Z Z)))&&((V (X 1380) 91520 pw du dx)&&(V (X 2820) 87360 pw du dx))))&&(((((V (X 4) wk pg du dv)&&(du.all (fun a=>a==gp||fe.contains a)))&&((du.all (fun a=>a==gm||fj.contains a))&&(du.all (fun a=>a==gv||eg.contains a))))&&(([gw,gv].all (fun r=>(gv::[gw]).contains r))&&(du.all (fun a=>a==gw||ej.contains a))))&&(([gw].all (fun r=>(gw::[]).contains r))&&(V fu mg jo dx dx)))))&&((((((((V (X 21600) ts ad3 Z Z)&&(Z.all (fun a=>a==4032||ec.contains a)))&&(([4032,ie,gr,gu,gn,gp,gw,gv,gm].all (fun r=>(4032::[ie,gr,gu,gn,gp,gw,gv,gm]).contains r))&&(Z.all (fun a=>a==gn||dx.contains a))))&&(([ie,gr,gu,gn,gp,gw,gv,gm].all (fun r=>(gn::[ie,gr,gu,gp,gw,gv,gm]).contains r))&&([ie,gr,gu,gp,gw,gv,gm].all (fun r=>(ie::[gr,gu,gp,gw,gv,gm]).contains r))))&&(([gr,gu,gp,gw,gv,gm].all (fun r=>(gr::[gu,gp,gw,gv,gm]).contains r))&&([gu,gp,gw,gv,gm].all (fun r=>(gu::[gp,gw,gv,gm]).contains r))))&&((((([gp,gw,gv,gm].all (fun r=>(gv::[gp,gw,gm]).contains r))&&(V (X 906087) kz kk fv en))&&((V (X 862949) ll mv el er)&&(V fp s5 sf Z Z)))&&((V (X 238519) 14180156224 ye Z Z)&&(ea.all (fun a=>a==gn||el.contains a))))&&(([63,4032,gr,gu,gn].all (fun r=>(gn::[63,4032,gr,gu]).contains r))&&(ea.all (fun a=>a==4032||fv.contains a)))))&&((((([63,4032,gr,gu].all (fun r=>(4032::[63,gr,gu]).contains r))&&([63,gr,gu].all (fun r=>(gr::[63,gu]).contains r)))&&((ea.all (fun a=>a==63||ew.contains a))&&([63,gu].all (fun r=>(63::[gu]).contains r))))&&((ea.all (fun a=>a==gu||ex.contains a))&&(et.all (fun a=>dx.contains a))))&&((V (X 993327) jc mz Z Z)&&(V (X 518520) ab8 ob Z Z))))&&(((((V eh nv ab8 Z Z)&&([gp,gv,gy,gm].all (fun r=>(gm::[gp,gv,gy]).contains r)))&&(([gp,gv,gy].all (fun r=>(gv::[gp,gy]).contains r))&&(V ga la iy dx dx)))&&((V eh 50478189551 jl dx dx)&&(V gc vs xl dv ds)))&&((V ft vs vs dy dv)&&(V (X 906927) jy jl ea dx)))))&&(((((((([gp,gw,gy,gm].all (fun r=>(gp::[gw,gy,gm]).contains r))&&([gw,gy,gm].all (fun r=>(gm::[gw,gy]).contains r)))&&(([gw,gy].all (fun r=>(gy::[gw]).contains r))&&(V ft li mg eb ed)))&&((V (X 262387) lz lz dt dv)&&(V (X 21600) ux ky dx dx)))&&((V (X 694805) sc ae3 Z Z)&&([gp,gv,gy,gm].all (fun r=>(gv::[gp,gy,gm]).contains r))))&&((((([gp,gy,gm].all (fun r=>(gy::[gp,gm]).contains r))&&(V (X 44204) ox mb dt ds))&&((V (X 545760) ld ox dt dt)&&(V (X 172128) xy ld dt dt)))&&((V (X 2) pn ld dt dt)&&(V eh vh ot dt dt)))&&((V (X 354272) tf ab0 dz dt)&&(V (X 47760) pl ms el en))))&&(((((V fz xq vr eb eb)&&(V (X 46080) wy pl Z Z))&&((V eo ms wy Z Z)&&(V (X 2) ve vf Z Z)))&&((V (X 172948) 27269529600 vw Z Z)&&(V (X 171600) 26850201600 rn Z Z)))&&(([gp,gw,gy,gm,it].all (fun r=>(gy::[gp,gw,gm,it]).contains r))&&([gp,gw,gm,it].all (fun r=>(gw::[gp,gm,it]).contains r)))))&&((((([gp,gm,it].all (fun r=>(gm::[gp,it]).contains r))&&([gp,it].all (fun r=>(gp::[it]).contains r)))&&(([it].all (fun r=>(it::[]).contains r))&&(V (X 181592) ja jy Z Z)))&&((h8 ik 10 14 dw)&&(h8 jd 11 14 ed)))&&((V (X 100961) ix ix du dy)&&(V fo yy ix dv dv)))))=AB:=by decide +kernel
abbrev sY:=F d6
abbrev tH:=H d6
abbrev tQ:=I d6
abbrev tR:=E d6
abbrev uL:=F sY
abbrev vQ:=F tH
abbrev wF:=E sY
abbrev wT:=H sY
abbrev wU:=E tQ
abbrev wV:=H tH
abbrev xH:=E tR
abbrev xW:=O (F uL)
abbrev xX:=O (E uL)
abbrev xZ:=I sY
abbrev yA:=N (I vQ)
abbrev qc:=F tQ
abbrev qd:=I tQ
abbrev qe:=H tQ
abbrev qf:=I tH
abbrev qh:=E tH
abbrev qi:=F tR
abbrev qj:=I tR
abbrev qk:=H tR
abbrev q13:=N (I uL)
abbrev q14:=N (H wF)
abbrev q16:=N (F vQ)
lemma e4:((((((((((V (X 344428) rz zw du dv)&&((V (X 48) mb od du du)&&(V (X 604800) rd mb du du)))&&(V (X 605568) 10918464 wg du du))&&((V (X 50916) aa7 xf du du)&&(V (X 230976) ng xm fh ep)))&&((((V fu jo mg dy ds)&&((V (X 620081) xd rc Z Z)&&(V (X 950247) mo xd Z Z)))&&([ie,gn].all (fun r=>(ie::[gn]).contains r)))&&((V (X 707308) lw jq dy ds)&&([63,4032,gr,gu,gn].all (fun r=>(4032::[63,gr,gu,gn]).contains r)))))&&((((V (X 30021) la jd du dy)&&((V ga iy la du du)&&(V (X 21840) ac4 xg du du)))&&(V (X 12240) 562434048 rt ef ef))&&((V (X 55442) re os ef ef)&&(V eo te ld du du))))&&((((ef.all (fun a=>du.contains a))&&((V (X 4326) pc pc ea dt)&&(V (X 736503) 553785408 zp ea ec)))&&(V (X 605568) xy ox du du))&&((fe.all (fun a=>du.contains a))&&(V (X 648048) tv ai5 fe fe))))&&(((((((V gh yx lh Z Z)&&((V (X 43232) mb yx Z Z)&&(V (X 43232) s8 ur Z Z)))&&([ie].all (fun r=>(ie::[]).contains r)))&&((V (X 48) tv s7 Z Z)&&(V (X 43920) ky ky dt ds)))&&((((V (X 778088) re xv dt ds)&&((V eo te ld dt dt)&&(V eh 49085153325 jc dt dt)))&&([gp,gv,gy,it].all (fun r=>(gv::[gp,gy,it]).contains r)))&&((du.all (fun a=>a==gy||fd.contains a))&&([gp,gy,it].all (fun r=>(gy::[gp,it]).contains r)))))&&((((du.all (fun a=>a==it||ef.contains a))&&((V (X 46564) 45801974400 ai8 du dv)&&(V (X 173041) jq jq du ds)))&&(V (X 55442) 971477049 jq du du))&&((V (X 609610) 45097331370 uu du du)&&(V (X 605040) zi nt Z Z))))&&((((V (X 745561) nq sd du eb)&&((h8 ko 10 14 ec)&&(h8 il 12 14 dv)))&&((V (X 17305) kn kn eb dw)&&(V (X 518760) pu xi eb dz)))&&(([63,4032,ie,gr,gu,gn,gp,gv,gy,gm].all (fun r=>(gy::[63,4032,ie,gr,gu,gn,gp,gv,gm]).contains r))&&([63,4032,ie,gr,gu,gn,gp,gv,gm].all (fun r=>(4032::[63,ie,gr,gu,gn,gp,gv,gm]).contains r))))))&&((((((([63,ie,gr,gu,gn,gp,gv,gm].all (fun r=>(ie::[63,gr,gu,gn,gp,gv,gm]).contains r))&&(([63,gr,gu,gn,gp,gv,gm].all (fun r=>(63::[gr,gu,gn,gp,gv,gm]).contains r))&&([gr,gu,gn,gp,gv,gm].all (fun r=>(gn::[gr,gu,gp,gv,gm]).contains r))))&&([gr,gu,gp,gv,gm].all (fun r=>(gr::[gu,gp,gv,gm]).contains r)))&&(([gu,gp,gv,gm].all (fun r=>(gu::[gp,gv,gm]).contains r))&&([gp,gv,gm].all (fun r=>(gm::[gp,gv]).contains r))))&&((((V fo 973319866 ku dv dv)&&((V (X 188680) iq s9 du dv)&&(V eo ma mm Z Z)))&&(V eo vn kk Z Z))&&(([63,4032,ie,gu,gn,gp,gw,gv,gy,gm].all (fun r=>(gv::[63,4032,ie,gu,gn,gp,gw,gy,gm]).contains r))&&([63,4032,ie,gu,gn,gp,gw,gy,gm].all (fun r=>(gm::[63,4032,ie,gu,gn,gp,gw,gy]).contains r)))))&&(((([63,4032,ie,gu,gn,gp,gw,gy].all (fun r=>(gy::[63,4032,ie,gu,gn,gp,gw]).contains r))&&(([63,4032,ie,gu,gn,gp,gw].all (fun r=>(gw::[63,4032,ie,gu,gn,gp]).contains r))&&([63,4032,ie,gu,gn,gp].all (fun r=>(gp::[63,4032,ie,gu,gn]).contains r))))&&([63,4032,ie,gu,gn].all (fun r=>(gu::[63,4032,ie,gn]).contains r)))&&(([63,4032,ie,gn].all (fun r=>(ie::[63,4032,gn]).contains r))&&([63,4032,gn].all (fun r=>(4032::[63,gn]).contains r)))))&&(((([63,gn].all (fun r=>(63::[gn]).contains r))&&((V (X 188920) zt iq Z Z)&&(V (X 993327) 33814218688 io dx ea)))&&(([63,gr,gu,gn,gp,gw,gv,gy,gm].all (fun r=>(gy::[63,gr,gu,gn,gp,gw,gv,gm]).contains r))&&([63,gr,gu,gn,gp,gw,gv,gm].all (fun r=>(gu::[63,gr,gn,gp,gw,gv,gm]).contains r))))&&(([63,gr,gn,gp,gw,gv,gm].all (fun r=>(63::[gr,gn,gp,gw,gv,gm]).contains r))&&([gr,gn,gp,gw,gv,gm].all (fun r=>(gn::[gr,gp,gw,gv,gm]).contains r))))))&&((((((([gr,gp,gw,gv,gm].all (fun r=>(gr::[gp,gw,gv,gm]).contains r))&&(([gw,gv,gm].all (fun r=>(gw::[gv,gm]).contains r))&&([gv,gm].all (fun r=>(gv::[gm]).contains r))))&&(V eh td iw Z Z))&&((V fo yy ix Z Z)&&(V ft ip ip ed eb)))&&((((V eh pp xd Z Z)&&((V (X 185836) tu lh Z Z)&&(V (X 3600) 22554169344 yf Z Z)))&&([63,4032,ie,gr,gn,gp,gw,gv,gy,gm].all (fun r=>(gy::[63,4032,ie,gr,gn,gp,gw,gv,gm]).contains r)))&&(([63,4032,ie,gr,gn,gp,gw,gv,gm].all (fun r=>(gm::[63,4032,ie,gr,gn,gp,gw,gv]).contains r))&&([63,4032,ie,gr,gn,gp,gw,gv].all (fun r=>(gv::[63,4032,ie,gr,gn,gp,gw]).contains r)))))&&(((([63,4032,ie,gr,gn,gp,gw].all (fun r=>(gw::[63,4032,ie,gr,gn,gp]).contains r))&&(([63,4032,ie,gr,gn,gp].all (fun r=>(gp::[63,4032,ie,gr,gn]).contains r))&&(V eo s9 zt Z Z)))&&(V fo 15441978 7987230 Z Z))&&((V fp pd mo Z Z)&&(V fu 5059795 yx Z Z))))&&((((V (X 207400) 839068850 zi Z Z)&&((V (X 543843) vt mj Z Z)&&(V (X 529325) mh vt Z Z)))&&((V (X 137537) rq mh Z Z)&&(V (X 54459) lk yx Z Z)))&&((V (X 568004) vg lk Z Z)&&(V (X 433123) ld lk Z Z)))))=AB:=by decide +kernel
abbrev tZ:=F e4
abbrev uD:=I e4
abbrev uE:=H e4
abbrev uF:=E e4
abbrev wW:=E tZ
abbrev q18:=E uD
abbrev q19:=E uE
abbrev q1a:=E uF
abbrev q1g:=F tZ
abbrev q1h:=I tZ
abbrev q1i:=H tZ
abbrev q1j:=F uD
abbrev q1k:=H uD
abbrev q1l:=I uE
abbrev q1m:=H uE
abbrev q1n:=F uF
abbrev q1o:=H uF
abbrev q1p:=I uF
abbrev q1q:=F uE
abbrev q1s:=I uD
lemma j7:((((((((d9 mw 2147525632 vy ly 0 0 5 dG)&&(d9 af3 2129936 4259848 511 0 0 4 bX))&&((d9 vm 134219776 43486544384 255 0 0 4 bY)&&(d9 lc 4429187328 43553653248 ly 528 561 6 bZ)))&&((d9 rk 2263040 8389120 255 0 0 4 cA)&&(d9 kk wu ad9 kg kh 0x9ce32 8 cB)))&&((d9 mu 2150107136 ac1 ly 528 594 7 cC)&&(d9 mr 2134033 4521992 ly 0 0 5 cF)))&&(((((d9 xe 6445074688 42959110784 kg kh 0x8c631 7 cG)&&(d9 pc 2134017 262152 255 0 0 4 cH))&&((d9 rg 134218768 268435976 511 0 0 3 cI)&&(d9 mm 2621702 af9 ly 16 18 6 cJ)))&&((d9 mb 153145600 68420160 jg sv 16978 7 cK)&&(d9 mo 187171079 68420296 ii jk 0x8ca52a5291 9 cL)))&&((d9 np 2147658752 60129608320 kg jb ak1 8 Mm)&&(d9 zh 16915456 818217024 jg 16 16 7 Mp))))&&(((((d9 ms 2150280192 60142191232 ij kh 0x9ce71 9 Mq)&&(d9 ab6 2147485696 44023415488 4095 16 16 5 Mr))&&((d9 lf 2332035107 44560286408 ij kd 0x2528c694a5294 9 Ms)&&(d9 ah6 2264064 12648960 ly 528 594 7 Mu)))&&((d9 li ah3 ad5 ij jt 0x15aca539d6b5 10 Mv)&&(d9 ot 4297065749 26849051208 ii jn 0x29294a52 9 Mw)))&&((d9 td 6629624103 ab9 ib kd 0x2b4a4ab2adef7 12 Mx)&&(d9 aa1 6629816615 ab9 ty 16 16 13 My))))&&(((((d9 xx 2147483651 9663676424 511 0 0 3 Mz)&&(d9 xh 2150279168 ac1 jg kh 0x9ce93 8 Na))&&((d9 tf 2334832640 44568937152 gx sv 19026 11 Nb)&&(d9 rq 2147485731 44023415496 jg sv 20050 7 Nc)))&&((d9 zu 4429368576 61002023424 ij kd 0x273ad6b594a55 10 Nd)&&(d9 nq 138240 St ly 16 16 5 Nf)))&&((d9 me ah5 ad6 ij jt 0x159ceb5ad231 10 Ng)&&(d9 ae1 6492782592 18589155328 65535 16 16 5 Nl))))=AB:=by decide +kernel
abbrev yE:=F j7
abbrev yM:=I j7
abbrev yR:=H j7
abbrev yU:=E j7
lemma j8:((((((((d9 ng ag7 ah7 kg jb ak1 8 Np)&&(d9 2928651 2666499 262152 16383 16 16 5 Nv))&&((d9 yu 2666515 4521992 ln 16 16 7 Nw)&&(d9 vj 153092096 vl ag0 0 0 3 Nz)))&&((d9 sj 524550 1048704 255 0 0 3 Oa)&&(d9 af6 2621443 262856 ly 16 16 4 Ob)))&&((d9 ta 134381616 60934914056 jg sv 18000 6 Oc)&&(d9 lz 153145365 aj3 ii sv 19028 8 Oe)))&&(((((d9 ul 187232279 aj3 rj 16 16 9 Of)&&(d9 os 6443133184 34369175680 ln 528 595 7 Oj))&&((d9 233016 166960 66056 ag0 16 16 4 Ol)&&(d9 ai2 134384688 805372424 jg jb 0x1094650 6 Om)))&&((d9 lw ag5 wm ii kh 0x94a52 10 Oq)&&(d9 ak8 524551 1310912 ly 16 17 5 Os)))&&((d9 uu 6443004160 1075052736 jg 16 17 7 Ot)&&(d9 nt 2679046 af9 ln 528 592 7 Ou))))&&(((((d9 xu 6445134080 9664987840 ii kh 0x8ce91 9 Ov)&&(d9 ae7 6629683456 ag1 jp jt 0x16b5ad38ca52 11 Ow))&&((d9 mt 2147625984 51539673216 ly 0 0 6 Oy)&&(d9 kk wu ad9 kg kh 0x8c673 8 Pd)))&&((d9 lw ag5 wm ii jn 0x23295252 9 Pe)&&(d9 rp aj9 aj2 gx jk 0x8ca528dad3 11 Pf)))&&((d9 aj6 184549383 67108872 4095 16 16 5 Ph)&&(d9 ac9 6610281750 26105414280 jp jk 0xb46b4a5251 11 Pi))))&&(((((d9 lh ah0 vy jg 528 562 7 Pm)&&(d9 ae8 6627062023 wm rj jn 0x252942b2 10 Pp))&&((d9 tw 2334654464 9663938560 ag0 0 0 4 Pq)&&(d9 ab3 2334830592 vl ji kh 0x94a52 7 Pr)))&&((d9 aa8 4446148901 44627395144 jp jn 0x25594a52 10 Ps)&&(d9 nt 2679046 af9 ln 16 16 6 Pw)))&&((d9 11274987 2623523 8651464 kg jn 0x2339ce74 8 Qd)&&(d9 kq 6629622016 ag1 ij kh 0x8ca53 9 Qh))))=AB:=by decide +kernel
abbrev yY:=F j8
abbrev zF:=I j8
abbrev zI:=H j8
abbrev zL:=E j8
lemma j9:((((((((d9 li ah3 ad5 ij jt 0x11ad6b4a4e71 9 Ql)&&(d9 tn 2332034067 27111981768 ij jb 0x1494e71 9 Qn))&&((d9 mh 4294989056 18259181632 jg 16 16 6 Qr)&&(d9 xl 4297118976 26849116736 ii jb 0x1394a33 8 Qs)))&&((d9 lh ah0 vy jg 16 16 6 Qt)&&(d9 rp aj9 aj2 gx 16 16 10 Qy)))&&((d9 ry ag8 ad8 jp 528 528 10 Ra)&&(d9 ry ag8 ad8 jp 528 528 10 Rd)))&&(((((d9 tk 4294968597 26843546184 kg 16 16 4 Rl)&&(d9 ye 50857216 341049536 jg jb 0x1294a10 6 Rm))&&((d9 L0 6493469952 53499723968 ib jb 0x1194a52 12 Ry)&&(d9 nq 138240 St ly 16 17 5 Sj)))&&((d9 pm 16915456 53418721344 jg 16 17 7 Sk)&&(d9 ac8 wu 26849051328 nf 528 561 9 Sl)))&&((d9 mj ah4 ag2 jg 16 16 5 Sn)&&(d9 mz 6493308160 18594660544 ii js 0x4632a4252 8 Ta))))&&(((((d9 py 4311764992 18594725888 ln 16 17 6 Tb)&&(d9 ng ag7 ah7 kg 528 528 6 Tc))&&((d9 mj ah4 ag2 jg sv 19025 6 Td)&&(d9 me ah5 ad6 ij js 0x4e348ca53 8 Te)))&&((d9 xm 4429235456 26105414144 kg jb 0x119ce73 8 Ti)&&(d9 se ah2 ae5 ln 16 16 6 Tn)))&&((d9 mg 6443005184 18259181760 ij kh 0x84e51 8 To)&&(d9 ag3 6493335552 1142161408 ln 0 0 5 Tt))))&&(((((d9 se ah2 ae5 ln 16 16 8 Tz)&&(d9 ad1 4448060672 27184595520 ji jb 0x139ce52 9 Uh))&&((d9 ad0 4448112640 27184660480 ii 16 17 8 Up)&&(d9 ad2 4429234196 26105413640 kg 528 528 6 Ut)))&&((d9 ae3 4311765013 18589220864 jg 16 16 5 Uu)&&(d9 ab0 4297251109 44033114696 gx kh 0x84a52 10 Uw)))&&((d9 zx aj8 62021500928 ji sv 19026 6 Vc)&&(d9 zw 2150280242 60142191240 gx 16 16 10 Vf))))=AB:=by decide +kernel
abbrev zT:=F j9
abbrev zX:=I j9
abbrev qb:=H j9
abbrev qg:=E j9
lemma y0:(((((d9 xf 4297251072 44033114688 ij sv 19024 8 Vg)&&(d9 aa6 4448246016 44637094464 gz jk 0x8c65294a52 10 Vh))&&((d9 wc 6443001088 17185177728 jg sv 17969 6 Vm)&&((d9 aa9 4446146597 44627394568 ji 16 16 8 Js)&&(d9 ai5 153262113 545522248 nf kh 0x8d291 9 Ju))))&&((d9 s7 ak0 68420168 nf jn 0x2118c630 8 Jw)&&((d9 s7 ak0 68420168 nf jb 0x118c630 8 Jx)&&(d9 ac0 2265088 44032065536 ly 0 0 3 Ka))))&&((d9 ab7 aj8 vl kg 16 17 5 Kb)&&((d9 rz 4446016789 27179156040 gx jn 0x2508d294 10 Kg)&&(d9 s9 6610414902 61002023560 ia 528 561 11 Ks))))=AB:=by decide +kernel
lemma b6:(((((((l8 im ph ov ii)&&((l8 iz rl rr gx)&&(l8 ik pb oa ij)))&&(l8 kt af8 af5 ii))&&((l8 il lu lq ia)&&(l8 ix ui ug ji)))&&((((l8 jc uy mf ii)&&((l8 d5 ke km gq)&&(l8 jw wq mf gx)))&&((l8 ju wx vd gx)&&(l8 ja uz tq gz)))&&((l8 iy uw tc gx)&&(l8 ic kl kf gz))))&&((((l8 jl wt vv gz)&&((l8 jo ym yk ij)&&(l8 iq oz nz ia)))&&(l8 io pa ny gx))&&((l8 jy yo xr gz)&&(l8 jx ww vu gz))))&&((((l8 je px pk ib)&&((l8 jd wp wl gx)&&(l8 jq ag9 aa0 ii)))&&((l8 jv wv vk gx)&&(l8 iu oj mx iv)))&&((l8 iw oy nx ib)&&(l8 ip oi my ir))))=AB:=by decide +kernel
abbrev q6k:=N (E (I b6))
abbrev q6p:=E (F b6)
abbrev tB:=E b6
abbrev tL:=H b6
abbrev tP:=I b6
abbrev tX:=F b6
abbrev uH:=O q6p
abbrev uI:=E tB
abbrev uJ:=N (H tB)
abbrev uN:=N (I tX)
abbrev uR:=N (I tL)
abbrev wB:=O (I tP)
abbrev wC:=N q6p
abbrev wO:=H tP
abbrev wP:=O (E tP)
abbrev wX:=N uI
abbrev xF:=H tL
abbrev xG:=O uI
abbrev xJ:=F tX
abbrev xK:=O (I tX)
abbrev xU:=N (I tP)
abbrev yB:=E tL
abbrev yC:=O (I tB)
abbrev yD:=O (H tB)
abbrev q11:=O (I tL)
abbrev q1d:=F tP
abbrev q1f:=N wO
abbrev q1r:=F tB
lemma f4:((((((((((b4 im 16 17 9 cD)&&(b4 im 16 16 9 cE))&&(b4 im 16 16 9 Mn))&&(b4 im jn 0x294a4a72 9 Mo))&&((((b4 iz kd 0x2358c696956b5 11 Mt)&&(b4 iz 16 16 11 Nh))&&(b4 iz 16 16 11 Ni))&&(b4 iz 16 16 11 Nj)))&&((((b4 iz kv zr 11 Nk)&&(b4 ik jk 0xa4e73ad655 10 Nm))&&(b4 ik jn ah8 10 Nn))&&(b4 ik jn ah8 10 No)))&&((((b4 ik jk 0x8ce75ad692 10 Nq)&&(b4 ik kc ai0 10 Nr))&&(b4 kt 16 17 9 Ns))&&(b4 kt 16 17 9 Nt)))&&(((((((b4 kt jb 0x1494e72 9 Nu)&&(b4 kt js 0x52538ce32 9 Nx))&&(b4 kt js 0x4a94a5272 9 Ny))&&(b4 ik jb 0x1294a75 9 Od))&&((((b4 il 0x42108421084210 0x5e52b52b2956d6 12 Og)&&(b4 ix 16 17 9 Oh))&&(b4 ix 16 17 9 Oi))&&(b4 ix kh 0x8ca52 9 Ok)))&&((((b4 ix jt 0x14a52929ce52 9 On)&&(b4 jc jk 0x8ca54a4692 9 Oo))&&(b4 d5 kd 0x254a52f7a5294 14 Op))&&(b4 ix 16 17 9 Ox)))&&((((b4 ix kh 0x94652 9 Oz)&&(b4 ix kh 0x94654 9 Pa))&&(b4 ix jn 0x254a52b2 9 Pb))&&(b4 ix jb 0x14a5251 9 Pc))))&&(((((((b4 il 16 16 12 Pg)&&(b4 il 16 16 12 Pj))&&(b4 im 16 17 9 Pk))&&(b4 im 16 16 9 Pl))&&((((b4 im kh 0x8c652 9 Pn)&&(b4 im jk 0xa52948ce72 9 Po))&&(b4 il js 0x4a31aca52 12 Pt))&&(b4 il 16 17 12 Pu)))&&((((b4 il jt 0x179ca558d6b7 12 Pv)&&(b4 il zf ze 12 Px))&&(b4 jw 16 17 10 Py))&&(b4 jw 16 17 10 Pz)))&&((((b4 jw 16 17 10 Qa)&&(b4 jw 16 16 10 Qb))&&(b4 jw jb 0x1394a92 10 Qc))&&(b4 ju 16 17 10 Qe))))&&(((((((b4 ju 16 17 10 Qf)&&(b4 ju 16 18 10 Qg))&&(b4 ju 16 16 10 Qi))&&(b4 ju jn 0x2759d694 10 Qj))&&((((b4 ja 16 16 10 Qk)&&(b4 ja 16 16 10 Qm))&&(b4 ja 16 16 10 Qo))&&(b4 ja 16 16 10 Qp)))&&((((b4 ja 16 16 10 Qq)&&(b4 im jk 0xa463194a12 8 Qu))&&(b4 ja js 0x46958cab4 10 Qv))&&(b4 d5 kh 0x9ce74 14 Qw)))&&((((b4 iy 16 16 10 Qx)&&(b4 il 528 560 11 Qz))&&(b4 il 16 16 11 Rb))&&(b4 il 528 561 11 Rc))))=AB:=by decide +kernel
abbrev uV:=F f4
abbrev uX:=I f4
abbrev uY:=H f4
abbrev vC:=E f4
lemma f5:((((((((((b4 il 16 16 11 Re)&&(b4 il 16 17 11 Rf))&&(b4 il 16 17 11 Rg))&&(b4 il 16 17 11 Rh))&&((((b4 il 16 17 11 Ri)&&(b4 il 16 17 11 Rj))&&(b4 ix lm 0x2948c6318c65294a52 8 Rk))&&(b4 ik kc ai1 8 Rn)))&&((((b4 ik sn sl 8 Ro)&&(b4 ik sn sl 8 Rp))&&(b4 ik lm 0x2338c65294a52a5294 8 Rq))&&(b4 il oo 0x1794ab29ca729d6b5 11 Rr)))&&((((b4 jc kh 0x94a72 9 Rs)&&(b4 jc jn 0x2949ca72 9 Rt))&&(b4 jc 16 17 9 Ru))&&(b4 jc 16 17 9 Rv)))&&(((((((b4 jc js 0x5294a5252 9 Rw)&&(b4 d5 jb 0x14a5653 14 Rx))&&(b4 ic 16 17 10 Rz))&&(b4 ic 16 17 10 Sa))&&((((b4 ic 16 16 10 Sb)&&(b4 ic 16 16 10 Sc))&&(b4 ic 16 16 10 Sd))&&(b4 ic jb 0x13a4e94 10 Se)))&&((((b4 d5 oo 0x189ce74a5af49daf2 14 Sf)&&(b4 jl 16 16 10 Sg))&&(b4 jl 16 16 10 Sh))&&(b4 jl 16 17 10 Si)))&&((((b4 jl 16 16 10 Sm)&&(b4 jo jb ak2 8 So))&&(b4 jo jn 0x21194e53 8 Sp))&&(b4 jo js 0x4a9194e53 8 Sq))))&&(((((((b4 jo jb ak2 8 Sr)&&(b4 jl js 0x5294ad632 10 Ss))&&(b4 iy 16 16 10 Su))&&(b4 iy 16 17 10 Sv))&&((((b4 iy 16 16 10 Sw)&&(b4 iy 16 17 10 Sx))&&(b4 iy jk 0x8d255aca94 10 Sy))&&(b4 iq 16 16 11 Sz)))&&((((b4 ic kd 0x271a4e748ca70 10 Tf)&&(b4 ic js 0x4e748ca70 10 Tg))&&(b4 ic 16 16 10 Th))&&(b4 ic 16 17 10 Tj)))&&((((b4 ic 16 16 10 Tk)&&(b4 ic 16 17 10 Tl))&&(b4 ic jb 0x13a5232 10 Tm))&&(b4 ic jt 0x138c273ad673 10 Tp))))&&(((((((b4 ic kd 0x271ac694a4ed1 10 Tq)&&(b4 ic 16 16 10 Tr))&&(b4 ic 16 17 10 Ts))&&(b4 ic jk 0x95255ac693 10 Tu))&&((((b4 ic js 0x46b5a5231 10 Tv)&&(b4 ic 16 16 10 Tw))&&(b4 ic kd 0x2b4a52b195294 10 Tx))&&(b4 io 528 528 10 Ty)))&&((((b4 io 16 17 10 Ua)&&(b4 io 16 17 10 Ub))&&(b4 io 16 16 10 Uc))&&(b4 io 16 17 10 Ud)))&&((((b4 io 16 17 10 Ue)&&(b4 io jt 0x13a4eb594a72 10 Uf))&&(b4 io 16 18 10 Ug))&&(b4 io 16 16 10 Ui))))=AB:=by decide +kernel
abbrev vD:=F f5
abbrev vF:=I f5
abbrev vG:=H f5
abbrev vH:=E f5
lemma f6:((((((((((b4 io jt 0x138d2b4a4676 10 Uj)&&(b4 jy 528 529 9 Uk))&&(b4 jy 528 561 9 Ul))&&(b4 jy 16 15 9 Um))&&((((b4 jy sv 19025 9 Un)&&(b4 jx 16 17 10 Uo))&&(b4 jx jb 0x118ce91 10 Uq))&&(b4 jx 528 528 10 Ur)))&&((((b4 jx 16 18 10 Us)&&(b4 jx jk 0x9d2b4a4e73 10 Uv))&&(b4 je 16 16 11 Ux))&&(b4 je 16 17 11 Uy)))&&((((b4 je 528 561 11 Uz)&&(b4 je 16 18 11 Va))&&(b4 je 16 17 11 Vb))&&(b4 je kc ah9 11 Vd)))&&(((((((b4 d5 jj yz 14 Ve)&&(b4 jd 16 16 10 Vi))&&(b4 jd 16 17 10 Vj))&&(b4 jd 16 17 10 Vk))&&((((b4 jd 16 17 10 Vl)&&(b4 jq jb ak3 8 Vn))&&(b4 jq jb ak3 8 Vo))&&(b4 jq kh 0x8c673 8 Vp)))&&((((b4 jd jn 0x231a4654 10 Vq)&&(b4 jv jk 0x8cad6a4692 10 Jt))&&(b4 jv 16 16 10 Jv))&&(b4 jv js 0x4252956b1 10 Jy)))&&((((b4 jv 16 17 10 Jz)&&(b4 jv jk 0x9d29295272 10 Kc))&&(b4 d5 jj zd 14 Kd))&&(b4 iu 528 560 11 Ke))))&&(((((((b4 iu 528 561 11 Kf)&&(b4 iu 528 529 11 Kh))&&(b4 iu 16 16 11 Ki))&&(b4 iu 16 17 11 Kj))&&((((b4 iu 16 16 11 Kk)&&(b4 iu 16 17 11 Kl))&&(b4 iu 16 17 11 Km))&&(b4 iu 16 17 11 Kn)))&&((((b4 iu oo 0x10ad6b5ad6529ce73 11 Ko)&&(b4 iu 0x842108421084210 0xb4a55ad6739d6b3 11 Kp))&&(b4 iq 528 561 11 Kq))&&(b4 iq 528 561 11 Kr)))&&((((b4 iq 528 561 11 Kt)&&(b4 iq 16 17 11 Ku))&&(b4 iq 16 17 11 Kv))&&(b4 iq 16 17 11 Kw))))&&(((((((b4 iq 16 16 11 Kx)&&(b4 iq 16 17 11 Ky))&&(b4 iq nm ak9 11 Kz))&&(b4 iw 528 561 11 La))&&((((b4 iw 528 561 11 Lb)&&(b4 iw 528 561 11 Lc))&&(b4 iw 16 16 11 Ld))&&(b4 iw 16 17 11 Le)))&&((((b4 iw 16 16 11 Lf)&&(b4 iw 16 17 11 Lg))&&(b4 iw nm sw 11 Lh))&&(b4 iw nm sw 11 Li)))&&((((b4 iw lm 0x255ace739ca74aceb5 11 Lj)&&(b4 ip 16 16 11 Lk))&&(b4 ip 528 561 11 Ll))&&(b4 ip 528 561 11 Lm))))=AB:=by decide +kernel
abbrev vI:=F f6
abbrev vJ:=I f6
abbrev vK:=H f6
abbrev vL:=E f6
lemma z6:(((((b4 ip 528 561 11 Ln)&&(b4 ip 16 16 11 Lo))&&((b4 ip 16 16 11 Lp)&&(b4 ip 16 17 11 Lq)))&&((b4 ip 16 17 11 Lr)&&(b4 ip 16 17 11 Ls)))&&((b4 ip 16 17 11 Lt)&&((b4 ip lm 0x294bde95ad6b594a53 11 Lu)&&(b4 d5 ig sk 14 Lv))))=AB:=by decide +kernel
lemma q6h:(!w6 gq kd 0x254a52f7a5294 14 (l7 d5 ke Op dt))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a6 mw 2147525632 vy ly 0 0 5 [] dG Z)&&(a6 af3 2129936 4259848 511 0 0 4 [] bX dv))&&(a6 vm 134219776 43486544384 255 0 0 4 [] bY dw))&&(a6 lc 4429187328 43553653248 ly 528 561 6 [] bZ dw))&&((((a6 rk 2263040 8389120 255 0 0 4 [] cA dt)&&(a6 kk wu ad9 kg kh 0x9ce32 8 [] cB en))&&(a6 mu 2150107136 ac1 ly 528 594 7 [] cC ek))&&(a6 im ph ov ii 16 17 9 [] cD fl)))&&((((a6 im ph ov ii 16 16 9 [gr] cE en)&&(a6 mr 2134033 4521992 ly 0 0 5 [] cF Z))&&(a6 xe 6445074688 42959110784 kg kh 0x8c631 7 [] cG Z))&&(a6 pc 2134017 262152 255 0 0 4 [] cH dv)))&&((((a6 rg 134218768 268435976 511 0 0 3 [] cI Z)&&(a6 mm 2621702 af9 ly 16 18 6 [] cJ ds))&&(a6 mb 153145600 68420160 jg sv 16978 7 [] cK ds))&&(a6 mo 187171079 68420296 ii jk 0x8ca52a5291 9 [] cL ds)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a6 np 2147658752 60129608320 kg jb ak1 8 [] Mm ek)&&(a6 im ph ov ii 16 16 9 [4032,gr,gn] Mn fd))&&(a6 zh 16915456 818217024 jg 16 16 7 [] Mp ea))&&(a6 ab6 2147485696 44023415488 4095 16 16 5 [] Mr dz))&&((((a6 lf 2332035107 44560286408 ij kd 0x2528c694a5294 9 [] Ms dz)&&(a6 ah6 2264064 12648960 ly 528 594 7 [] Mu eu))&&(a6 ot 4297065749 26849051208 ii jn 0x29294a52 9 [] Mw dt))&&(a6 aa1 6629816615 ab9 ty 16 16 13 [] My fc)))&&((((a6 xx 2147483651 9663676424 511 0 0 3 [] Mz ei)&&(a6 xh 2150279168 ac1 jg kh 0x9ce93 8 [] Na ef))&&(a6 tf 2334832640 44568937152 gx sv 19026 11 [] Nb ef))&&(a6 rq 2147485731 44023415496 jg sv 20050 7 [] Nc ek)))&&((((a6 nq 138240 St ly 16 16 5 [] Nf ec)&&(a6 iz rl rr gx 16 16 11 [] Nh fy))&&(a6 iz rl rr gx 16 16 11 [gu,gn] Ni fx))&&(a6 iz rl rr gx 16 16 11 [63,gu,gn] Nj ek)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a6 ae1 6492782592 18589155328 65535 16 16 5 [] Nl ea)&&(a6 ik pb oa ij jn ah8 10 [gm] Nn fb))&&(a6 ik pb oa ij jn ah8 10 [gy,gm] No ep))&&(a6 ng ag7 ah7 kg jb ak1 8 [] Np ee))&&((((a6 ik pb oa ij jk 0x8ce75ad692 10 [gv,gy,gm] Nq ex)&&(a6 kt af8 af5 ii 16 17 9 [] Ns fl))&&(a6 kt af8 af5 ii 16 17 9 [gr] Nt es))&&(a6 kt af8 af5 ii jb 0x1494e72 9 [63,gr] Nu eu)))&&((((a6 2928651 2666499 262152 16383 16 16 5 [] Nv dt)&&(a6 yu 2666515 4521992 ln 16 16 7 [] Nw dt))&&(a6 kt af8 af5 ii js 0x52538ce32 9 [63,4032,gr] Nx fd))&&(a6 vj 153092096 vl ag0 0 0 3 [] Nz Z)))&&((((a6 sj 524550 1048704 255 0 0 3 [] Oa Z)&&(a6 af6 2621443 262856 ly 16 16 4 [] Ob Z))&&(a6 ta 134381616 60934914056 jg sv 18000 6 [] Oc Z))&&(a6 lz 153145365 aj3 ii sv 19028 8 [] Oe ev)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a6 ul 187232279 aj3 rj 16 16 9 [] Of ev)&&(a6 il lu lq ia 0x42108421084210 0x5e52b52b2956d6 12 [] Og ev))&&(a6 ix ui ug ji 16 17 9 [] Oh es))&&(a6 ix ui ug ji 16 17 9 [63] Oi eu))&&((((a6 os 6443133184 34369175680 ln 528 595 7 [] Oj ef)&&(a6 ix ui ug ji kh 0x8ca52 9 [63,4032] Ok fd))&&(a6 233016 166960 66056 ag0 16 16 4 [] Ol Z))&&(a6 ai2 134384688 805372424 jg jb 0x1094650 6 [] Om Z)))&&((((a6 jc uy mf ii jk 0x8ca54a4692 9 [] Oo dt)&&(a6 lw ag5 wm ii kh 0x94a52 10 [] Oq ep))&&(a6 ak8 524551 1310912 ly 16 17 5 [] Os dv))&&(a6 nt 2679046 af9 ln 528 592 7 [] Ou ds)))&&((((a6 xu 6445134080 9664987840 ii kh 0x8ce91 9 [] Ov eg)&&(a6 ae7 6629683456 ag1 jp jt 0x16b5ad38ca52 11 [] Ow eg))&&(a6 ix ui ug ji 16 17 9 [] Ox ff))&&(a6 mt 2147625984 51539673216 ly 0 0 6 [] Oy ef)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a6 ix ui ug ji kh 0x94652 9 [gr] Oz eg)&&(a6 ix ui ug ji kh 0x94654 9 [ie,gr] Pa fq))&&(a6 ix ui ug ji jn 0x254a52b2 9 [4032,ie,gr] Pb fa))&&(a6 kk wu ad9 kg kh 0x8c673 8 [] Pd ee))&&((((a6 lw ag5 wm ii jn 0x23295252 9 [] Pe ds)&&(a6 rp aj9 aj2 gx jk 0x8ca528dad3 11 [] Pf ew))&&(a6 il lu lq ia 16 16 12 [] Pg ew))&&(a6 aj6 184549383 67108872 4095 16 16 5 [] Ph ds)))&&((((a6 ac9 6610281750 26105414280 jp jk 0xb46b4a5251 11 [] Pi em)&&(a6 il lu lq ia 16 16 12 [gp] Pj fg))&&(a6 im ph ov ii 16 17 9 [] Pk ff))&&(a6 im ph ov ii 16 16 9 [gr] Pl ee)))&&((((a6 lh ah0 vy jg 528 562 7 [] Pm ds)&&(a6 im ph ov ii kh 0x8c652 9 [gr,gn] Pn eg))&&(a6 ae8 6627062023 wm rj jn 0x252942b2 10 [] Pp ds))&&(a6 tw 2334654464 9663938560 ag0 0 0 4 [] Pq em)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r0:(((((((a6 ab3 2334830592 vl ji kh 0x94a52 7 [] Pr ej)&&(a6 aa8 4446148901 44627395144 jp jn 0x25594a52 10 [] Ps eg))&&(a6 il lu lq ia js 0x4a31aca52 12 [gp,gm] Pt ey))&&(a6 il lu lq ia 16 17 12 [gp,gw,gm] Pu es))&&((((a6 il lu lq ia jt 0x179ca558d6b7 12 [gp,gw,gy,gm] Pv fa)&&(a6 nt 2679046 af9 ln 16 16 6 [] Pw Z))&&(a6 jw wq mf gx 16 17 10 [] Py em))&&(a6 jw wq mf gx 16 17 10 [gu] Pz ei)))&&((((a6 jw wq mf gx 16 17 10 [gu,gn] Qa ez)&&(a6 jw wq mf gx 16 16 10 [gr,gu,gn] Qb ey))&&(a6 11274987 2623523 8651464 kg jn 0x2339ce74 8 [] Qd ek))&&(a6 ju wx vd gx 16 17 10 [] Qe ei)))&&((((a6 ju wx vd gx 16 17 10 [gn] Qf ez)&&(a6 ju wx vd gx 16 18 10 [gr,gn] Qg fh))&&(a6 kq 6629622016 ag1 ij kh 0x8ca53 9 [] Qh em))&&(a6 ju wx vd gx 16 16 10 [4032,gr,gn] Qi ej)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a6 ja uz tq gz 16 16 10 [] Qk ed)&&(a6 ja uz tq gz 16 16 10 [gr] Qm ee))&&(a6 tn 2332034067 27111981768 ij jb 0x1494e71 9 [] Qn em))&&(a6 ja uz tq gz 16 16 10 [gr,gn] Qo fa))&&((((a6 ja uz tq gz 16 16 10 [] Qp ec)&&(a6 ja uz tq gz 16 16 10 [] Qq du))&&(a6 mh 4294989056 18259181632 jg 16 16 6 [] Qr ds))&&(a6 xl 4297118976 26849116736 ii jb 0x1394a33 8 [] Qs ds)))&&((((a6 lh ah0 vy jg 16 16 6 [] Qt Z)&&(a6 im ph ov ii jk 0xa463194a12 8 [] Qu Z))&&(a6 iy uw tc gx 16 16 10 [] Qx dy))&&(a6 rp aj9 aj2 gx 16 16 10 [] Qy dw)))&&((((a6 il lu lq ia 528 560 11 [] Qz dw)&&(a6 ry ag8 ad8 jp 528 528 10 [] Ra dt))&&(a6 il lu lq ia 16 16 11 [gu] Rb ed))&&(a6 il lu lq ia 528 561 11 [gr,gu] Rc dv)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a6 ry ag8 ad8 jp 528 528 10 [] Rd ds)&&(a6 il lu lq ia 16 16 11 [63,gr,gu] Re du))&&(a6 il lu lq ia 16 17 11 [63,ie,gr,gu] Rf eb))&&(a6 il lu lq ia 16 17 11 [63,ie,gr,gu,gm] Rg dt))&&((((a6 il lu lq ia 16 17 11 [63,ie,gr,gu,gy,gm] Rh ds)&&(a6 il lu lq ia 16 17 11 [63,ie,gr,gu,gv,gy,gm] Ri dy))&&(a6 il lu lq ia 16 17 11 [63,ie,gr,gu,gw,gv,gy,gm] Rj ea))&&(a6 ix ui ug ji lm 0x2948c6318c65294a52 8 [] Rk Z)))&&((((a6 tk 4294968597 26843546184 kg 16 16 4 [] Rl Z)&&(a6 ye 50857216 341049536 jg jb 0x1294a10 6 [] Rm Z))&&(a6 ik pb oa ij kc ai1 8 [] Rn ea))&&(a6 ik pb oa ij sn sl 8 [gp] Ro ds)))&&((((a6 ik pb oa ij sn sl 8 [gp,gv] Rp dt)&&(a6 ik pb oa ij lm 0x2338c65294a52a5294 8 [gp,gv,gy] Rq Z))&&(a6 jc uy mf ii kh 0x94a72 9 [] Rs ff))&&(a6 jc uy mf ii jn 0x2949ca72 9 [gr] Rt fa)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a6 jc uy mf ii 16 17 9 [63,gr] Ru ep)&&(a6 jc uy mf ii 16 17 9 [63,gr,gu] Rv ee))&&(a6 jc uy mf ii js 0x5294a5252 9 [63,gr,gu,gn] Rw ds))&&(a6 ic kl kf gz 16 17 10 [] Rz ei))&&((((a6 ic kl kf gz 16 17 10 [gn] Sa ez)&&(a6 ic kl kf gz 16 16 10 [gr,gn] Sb ej))&&(a6 ic kl kf gz 16 16 10 [ie,gr,gn] Sc fh))&&(a6 ic kl kf gz 16 16 10 [] Sd dw)))&&((((a6 jl wt vv gz 16 16 10 [] Sg dt)&&(a6 jl wt vv gz 16 16 10 [] Sh dy))&&(a6 jl wt vv gz 16 17 10 [gw,gy,gm] Si ee))&&(a6 nq 138240 St ly 16 17 5 [] Sj er)))&&((((a6 pm 16915456 53418721344 jg 16 17 7 [] Sk er)&&(a6 jl wt vv gz 16 16 10 [gw,gv,gy,gm] Sm el))&&(a6 mj ah4 ag2 jg 16 16 5 [] Sn Z))&&(a6 jo ym yk ij jb ak2 8 [] So en)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a6 jo ym yk ij jn 0x21194e53 8 [gy] Sp el)&&(a6 jo ym yk ij js 0x4a9194e53 8 [gp,gy] Sq ei))&&(a6 jo ym yk ij jb ak2 8 [gp,gw,gy] Sr dx))&&(a6 iy uw tc gx 16 16 10 [] Su ds))&&((((a6 iy uw tc gx 16 17 10 [gw,gv] Sv et)&&(a6 iy uw tc gx 16 16 10 [gw,gv,gm] Sw el))&&(a6 iy uw tc gx 16 17 10 [gp,gw,gv,gm] Sx er))&&(a6 iq oz nz ia 16 16 11 [] Sz dx)))&&((((a6 mz 6493308160 18594660544 ii js 0x4632a4252 8 [] Ta Z)&&(a6 py 4311764992 18594725888 ln 16 17 6 [] Tb ds))&&(a6 ng ag7 ah7 kg 528 528 6 [] Tc Z))&&(a6 mj ah4 ag2 jg sv 19025 6 [] Td ec)))&&((((a6 me ah5 ad6 ij js 0x4e348ca53 8 [] Te dt)&&(a6 ic kl kf gz js 0x4e748ca70 10 [gr] Tg ea))&&(a6 ic kl kf gz 16 16 10 [] Th ec))&&(a6 xm 4429235456 26105414144 kg jb 0x119ce73 8 [] Ti ep)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a6 ic kl kf gz 16 17 10 [4032] Tj fj)&&(a6 ic kl kf gz 16 16 10 [4032,ie] Tk ev))&&(a6 ic kl kf gz 16 17 10 [4032,ie,gr] Tl et))&&(a6 se ah2 ae5 ln 16 16 6 [] Tn ds))&&((((a6 mg 6443005184 18259181760 ij kh 0x84e51 8 [] To ds)&&(a6 ic kl kf gz 16 16 10 [gw] Tr eg))&&(a6 ic kl kf gz 16 17 10 [gw,gv,gm] Ts fe))&&(a6 ag3 6493335552 1142161408 ln 0 0 5 [] Tt du)))&&((((a6 ic kl kf gz 16 16 10 [ie,gr,gu,gn,gp,gw,gv,gm] Tw ec)&&(a6 io pa ny gx 528 528 10 [] Ty dt))&&(a6 se ah2 ae5 ln 16 16 8 [] Tz ex))&&(a6 io pa ny gx 16 17 10 [] Ua ex)))&&((((a6 io pa ny gx 16 17 10 [gu] Ub ew)&&(a6 io pa ny gx 16 16 10 [63,gu] Uc fs))&&(a6 io pa ny gx 16 17 10 [63,gr,gu] Ud fv))&&(a6 io pa ny gx 16 17 10 [63,4032,gr,gu] Ue el)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a6 io pa ny gx jt 0x13a4eb594a72 10 [63,4032,gr,gu,gn] Uf ea)&&(a6 io pa ny gx 16 18 10 [gp,gy] Ug ee))&&(a6 io pa ny gx 16 16 10 [gp,gv,gy] Ui et))&&(a6 jy yo xr gz 528 529 9 [] Uk dy))&&((((a6 jy yo xr gz 528 561 9 [gw] Ul dt)&&(a6 jy yo xr gz 16 15 9 [gw,gy] Um eb))&&(a6 jy yo xr gz sv 19025 9 [gp,gw,gy,gm] Un Z))&&(a6 jx ww vu gz 16 17 10 [] Uo el)))&&((((a6 ad0 4448112640 27184660480 ii 16 17 8 [] Up dx)&&(a6 jx ww vu gz 528 528 10 [] Ur dt))&&(a6 jx ww vu gz 16 18 10 [gp,gy,gm] Us ee))&&(a6 ad2 4429234196 26105413640 kg 528 528 6 [] Ut Z)))&&((((a6 ae3 4311765013 18589220864 jg 16 16 5 [] Uu Z)&&(a6 ab0 4297251109 44033114696 gx kh 0x84a52 10 [] Uw dt))&&(a6 je px pk ib 16 16 11 [] Ux dz))&&(a6 je px pk ib 16 17 11 [it] Uy el)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a6 je px pk ib 528 561 11 [] Uz eb)&&(a6 je px pk ib 16 18 11 [gp,gm,it] Va ei))&&(a6 je px pk ib 16 17 11 [gp,gw,gm,it] Vb en))&&(a6 zx aj8 62021500928 ji sv 19026 6 [] Vc dx))&&((((a6 zw 2150280242 60142191240 gx 16 16 10 [] Vf dv)&&(a6 xf 4297251072 44033114688 ij sv 19024 8 [] Vg du))&&(a6 aa6 4448246016 44637094464 gz jk 0x8c65294a52 10 [] Vh du))&&(a6 jd wp wl gx 16 16 10 [gu] Vi ey)))&&((((a6 jd wp wl gx 16 17 10 [63,gu] Vj ez)&&(a6 jd wp wl gx 16 17 10 [63,gr,gu] Vk ei))&&(a6 jd wp wl gx 16 17 10 [63,gr,gu,gn] Vl fh))&&(a6 wc 6443001088 17185177728 jg sv 17969 6 [] Vm ds)))&&((((a6 jq ag9 aa0 ii jb ak3 8 [] Vn ee)&&(a6 jq ag9 aa0 ii jb ak3 8 [gn] Vo eg))&&(a6 jq ag9 aa0 ii kh 0x8c673 8 [ie,gn] Vp ds))&&(a6 aa9 4446146597 44627394568 ji 16 16 8 [] Js ef)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a6 jv wv vk gx jk 0x8cad6a4692 10 [] Jt ef)&&(a6 jv wv vk gx 16 16 10 [it] Jv fe))&&(a6 s7 ak0 68420168 nf jn 0x2118c630 8 [] Jw du))&&(a6 s7 ak0 68420168 nf jb 0x118c630 8 [ie] Jx Z))&&((((a6 jv wv vk gx js 0x4252956b1 10 [] Jy dt)&&(a6 jv wv vk gx 16 17 10 [gp,gy,it] Jz eg))&&(a6 ac0 2265088 44032065536 ly 0 0 3 [] Ka du))&&(a6 ab7 aj8 vl kg 16 17 5 [] Kb du)))&&((((a6 iu oj mx iv 528 560 11 [] Ke ea)&&(a6 iu oj mx iv 528 561 11 [gp] Kf ds))&&(a6 iu oj mx iv 528 529 11 [gp,gv] Kh eb))&&(a6 iu oj mx iv 16 16 11 [gp,gv,gm] Ki dw)))&&((((a6 iu oj mx iv 16 17 11 [gu,gp,gv,gm] Kj ed)&&(a6 iu oj mx iv 16 16 11 [gr,gu,gp,gv,gm] Kk dx))&&(a6 iu oj mx iv 16 17 11 [gr,gu,gn,gp,gv,gm] Kl dv))&&(a6 iu oj mx iv 16 17 11 [63,gr,gu,gn,gp,gv,gm] Km du)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a6 iu oj mx iv 16 17 11 [63,ie,gr,gu,gn,gp,gv,gm] Kn ec)&&(a6 iu oj mx iv oo 0x10ad6b5ad6529ce73 11 [63,4032,ie,gr,gu,gn,gp,gv,gm] Ko dt))&&(a6 iq oz nz ia 528 561 11 [gn] Kq dv))&&(a6 iq oz nz ia 528 561 11 [63,gn] Kr ec))&&((((a6 s9 6610414902 61002023560 ia 528 561 11 [] Ks dv)&&(a6 iq oz nz ia 528 561 11 [63,4032,ie,gn] Kt dw))&&(a6 iq oz nz ia 16 17 11 [63,4032,ie,gu,gn] Ku ea))&&(a6 iq oz nz ia 16 17 11 [63,4032,ie,gu,gn,gp] Kv dy)))&&((((a6 iq oz nz ia 16 17 11 [63,4032,ie,gu,gn,gp,gw] Kw dt)&&(a6 iq oz nz ia 16 16 11 [63,4032,ie,gu,gn,gp,gw,gy] Kx eb))&&(a6 iq oz nz ia 16 17 11 [63,4032,ie,gu,gn,gp,gw,gy,gm] Ky ds))&&(a6 iw oy nx ib 528 561 11 [] La eb)))&&((((a6 iw oy nx ib 528 561 11 [gm] Lb ds)&&(a6 iw oy nx ib 528 561 11 [gv,gm] Lc dy))&&(a6 iw oy nx ib 16 16 11 [gw,gv,gm] Ld ea))&&(a6 iw oy nx ib 16 17 11 [gp,gw,gv,gm] Le ed)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t7:(((((a6 iw oy nx ib 16 16 11 [gr,gp,gw,gv,gm] Lf dx)&&((a6 iw oy nx ib 16 17 11 [gr,gn,gp,gw,gv,gm] Lg dv)&&(a6 iw oy nx ib nm sw 11 [63,gr,gn,gp,gw,gv,gm] Lh dw)))&&((((a6 iw oy nx ib nm sw 11 [63,gr,gu,gn,gp,gw,gv,gm] Li dt)&&(a6 ip oi my ir 16 16 11 [] Lk dx))&&(a6 ip oi my ir 528 561 11 [] Ll eb))&&(a6 ip oi my ir 528 561 11 [gr,gn] Lm dv)))&&((a6 ip oi my ir 528 561 11 [63,gr,gn] Ln ec)&&((a6 ip oi my ir 16 16 11 [63,4032,gr,gn] Lo du)&&(a6 ip oi my ir 16 16 11 [63,4032,ie,gr,gn] Lp ea))))&&((((a6 ip oi my ir 16 17 11 [63,4032,ie,gr,gn,gp] Lq dy)&&(a6 ip oi my ir 16 17 11 [63,4032,ie,gr,gn,gp,gw] Lr ds))&&(a6 ip oi my ir 16 17 11 [63,4032,ie,gr,gn,gp,gw,gv] Ls eb))&&(a6 ip oi my ir 16 17 11 [63,4032,ie,gr,gn,gp,gw,gv,gm] Lt dt)))=AB:=by decide +kernel
lemma s0:b8 mw 5:=n2 (O (F yE)) a5 (F (F q5))
lemma s1:b8 yw 5:=c9 (Y (O (F yF)) (a8 s0))
lemma h7:b8 ra 5:=c9 (Y (N (F yF)) (a8 s1))
lemma A6:b8 mq 5:=c9 (Y (O (I yF)) (a8 h7))
lemma Ho:b8 sf 5:=c9 (Y (N (I yF)) (a8 A6))
lemma Hp:b8 yh 5:=c9 (Y (O (H yF)) (a8 Ho))
lemma w9:b8 jz 5:=c9 (Y (N (H yF)) (a8 Hp))
lemma P6:b8 nr 5:=c9 (Y (O (E yF)) (a8 w9))
lemma P7:b8 lc 5:=c9 (Y (N (E yF)) (a8 P6))
lemma y3:b8 jf 5:=c9 (Y (O (F yG)) (a8 P7))
lemma cM:b8 ac5 5:=c9 (Y (N (F yG)) (a8 y3))
lemma cN:b8 ad4 5:=c9 (Y (O (I yG)) (a8 s0))
lemma O6:b8 tp 5:=c9 (Y (N (I yG)) (a8 cN))
lemma Gp:U af3 dv 4:=e0 (N (F yE)) a5 (I (F q5))
lemma Gq:U ak5 ec 4:=Y (O (H yG)) Gp
lemma O7:U nn ea 4:=Y (N (H yG)) Gq
lemma Ao:U yi ds 4:=Y (O (E yG)) O7
lemma cO:U ah1 dw 4:=Y (N (E yG)) Ao
lemma Ap:U wh dw 4:=Y (O (F yH)) cO
lemma Gr:U vm dw 4:=e0 (O (I yE)) a5 (H (F q5))
lemma cP:U lc dw 6:=e0 (N (I yE)) (G Ap (G Gr a5)) (E (F q5))
lemma cQ:U nr dw 6:=Y (N (F yH)) cP
lemma cR:U jz ed 6:=Y (O (I yH)) cQ
lemma D6:U ks dx 6:=Y (N (I yH)) cR
lemma H9:U jf ea 6:=Y (O (H yH)) D6
lemma I0:U kp dt 6:=Y (N (H yH)) H9
lemma Aq:U lj dt 6:=Y (O (E yH)) I0
lemma Gs:U rk dt 4:=e0 (O (H yE)) a5 (F (I q5))
lemma Ar:U rk dz 4:=Y (N (E yH)) Gs
lemma A0:U rf dz 4:=Y (O (F yI)) Ar
lemma D7:U pw dx 4:=Y (N (F yI)) A0
lemma O8:U oh dx 4:=Y (O (I yI)) D7
lemma D8:U rb dx 4:=Y (N (I yI)) O8
lemma cS:U lg dy 4:=Y (O (H yI)) Gr
lemma A3:U lg dz 4:=Y (N (H yI)) cS
lemma I1:U md ds 4:=Y (O (E yI)) A3
lemma Gt:U md dt 4:=Y (N (E yI)) I1
lemma Gu:U kk en 8:=e0 (N (H yE)) (G (a4 3551 O6) (G (a7 uC Aq) (G (a7 (N (F yJ)) D8) (G (a7 uC Gt) a5)))) (I (I q5))
lemma As:U mv er 8:=Y (O (I yJ)) Gu
lemma cT:U ac2 dx 4:=Y (N (I yJ)) D7
lemma cU:U uf ec 6:=Y (O (H yJ)) D6
lemma cV:U uf eb 6:=Y (N (H yJ)) cU
lemma At:U s5 eb 6:=Y (O (E yJ)) cV
lemma cW:U ai6 dz 6:=Y (N (E yJ)) At
lemma Gv:U sf ds 6:=Y (O (F wY)) cW
lemma Gw:U mq ds 6:=Y (N (F wY)) Gv
lemma O9:U tg dz 6:=Y (O (I wY)) Gw
lemma cX:U mu ek 7:=e0 (O (E yE)) (G (a7 qm (Y (N (I wY)) A3)) (G (a7 uA A3) a5)) (H (I q5))
lemma cY:U ru ek 7:=Y (O (E wY)) cX
lemma P0:U ks ee 7:=Y (N (E wY)) cY
lemma cZ:b8 mr 5:=n2 (N (E yE)) a5 (I (H q5))
lemma Au:b8 yd 5:=c9 (Y (N (F yK)) (a8 cZ))
lemma Gx:b8 uj 5:=c9 (Y (O (I yK)) (a8 Au))
lemma P1:b8 wi 5:=c9 (Y (N (I yK)) (a8 Gx))
lemma Gy:b8 uc 5:=c9 (Y (O (H yK)) (a8 P1))
lemma D9:b8 rm 5:=c9 (Y (N (H yK)) (a8 Gy))
lemma I2:b8 mm 5:=c9 (Y (O (E yK)) (a8 D9))
lemma Gz:b8 um 5:=c9 (Y (O (F yL)) (a8 Gx))
lemma I3:b8 ml 5:=c9 (Y (N (F yL)) (a8 Gz))
lemma Av:b8 nd 5:=c9 (Y (O (I yL)) (a8 I3))
lemma dB:b8 th 5:=c9 (Y (N (I yL)) (a8 Av))
lemma P2:b8 mu 5:=c9 (Y (N (H yL)) (a8 s0))
lemma dC:b8 xe 7:=n2 (O (F yM)) (G (c9 (Y (N (E yK)) (a8 I2))) (G dB (G (c9 (Y (O (H yL)) (a8 P7))) (G P2 a5)))) (H (H q5))
lemma dD:b8 aa4 7:=c9 (Y (O (E yL)) (a8 dC))
lemma Aw:b8 mv 7:=c9 (Y (N (E yL)) (a8 dD))
lemma A4:b8 ll 7:=c9 (Y (O (F yN)) (a8 Aw))
lemma w8:b8 lr 7:=c9 (Y (N (F yN)) (a8 A4))
lemma Ha:U pc dv 4:=e0 (N (F yM)) a5 (E (H q5))
lemma I4:U uh ds 4:=Y (O (I yN)) Ha
lemma Hb:U zm dz 4:=Y (N (I yN)) I4
lemma Hc:U ri ds 4:=Y (O (H yN)) Hb
lemma P3:b8 rg 3:=n2 (O (I yM)) a5 (F (E q5))
lemma Hd:b8 79040 3:=c9 (Y (N (H yN)) (a8 P3))
lemma He:b8 ak7 3:=c9 (Y (O (E yN)) (a8 Hd))
lemma C4:U mm ds 6:=e0 (N (I yM)) (G (a4 3839 He) a5) (I (E q5))
lemma I5:U ma ds 6:=Y (N (E yN)) C4
lemma v3:U ol ds 4:=Y (O (F wG)) Ar
lemma dE:U mb ds 7:=e0 (O (H yM)) (G v3 (G (Y (N (F wG)) A0) (G Gv a5))) (H (E q5))
lemma Hf:U pg ds 7:=Y (O (I wG)) dE
lemma Hg:U mo ds 9:=e0 (N (H yM)) (G (a4 3839 w8) (G I4 (G Hc (G Ao (G I5 (G Gv (G C4 (G Hf a5)))))))) (E (E q5))
lemma Ax:U pd eb 9:=Y (N (I wG)) Hg
lemma Hh:U im ec 9:=Y (O (H wG)) Ax
lemma P4:U sj ds 4:=Y (O (E wG)) v3
lemma Hi:U xj dz 4:=Y (N (E wG)) P4
lemma Hj:U po dz 4:=Y (O (F yO)) Hi
lemma dF:U 208000 ec 4:=Y (N (F yO)) D7
lemma Hk:U zp ec 4:=Y (O (I yO)) dF
lemma Hl:U zk dz 6:=Y (O (H yO)) I5
lemma Hm:U zj dz 6:=Y (N (H yO)) Hl
lemma Hn:U og dz 6:=Y (O (E yO)) Hm
lemma Ay:U va dy 6:=Y (N (E yO)) Hn
lemma U5:U xz ea 6:=Y (O (F yP)) Ay
lemma Vr:U s6 ea 6:=Y (N (F yP)) U5
lemma U6:U mr dt 6:=Y (O (I yP)) Vr
lemma U7:U mr dv 6:=Y (N (I yP)) U6
lemma Vs:U np ek 8:=e0 (O (E yM)) (G (a7 uA Hj) (G (a7 uA A3) (G (a7 qm (Y (N (I yO)) Hk)) (G (a7 qm (Y (O (H yP)) U7)) (G (a7 qm dF) a5))))) (F (F q6))
lemma U8:U ml dy 6:=Y (O (E yP)) Ay
lemma Di:U nj dt 6:=Y (N (E yP)) U8
lemma U9:U ky ds 4:=Y (N (F wH)) Ar
lemma Vt:U oe dt 4:=Y (O (I wH)) U9
lemma Dj:U oh ea 4:=Y (N (I wH)) I4
lemma L5:U vb dt 4:=Y (O (H wH)) Dj
lemma rC:a6 im ph ov ii jn 0x294a4a72 9 [4032,ie,gr,gn] Mo dt=AB:=by decide +kernel
lemma V0:U im dt 9:=j5 (c8 gr (O (H uK)) (c5 (b7 xJ (F (F uV))) (G (Y (O (F yK)) P0) a5) (E (I q5))) (c7 vU (c8 gn (O (I uK)) (c5 (b7 xJ (I (F uV))) (G Gu a5) (F (H q5))) (c7 (N (I uK)) (c8 4032 (O (F uK)) (k8 [gr,gn] (a7 qn Hh)) (c7 (N (F uK)) (c8 ie (O (E wH)) (c5 (b7 xJ (H (F uV))) (G (Y (N (H yP)) Vs) a5) (I (F q6))) (c7 (N (E wH)) (c5 (b7 xJ (E (F uV))) (G Di (G (a4 3583 O6) (G Aq (G (Y (O (F wH)) v3) (G Vt (G (Y (N (H wH)) L5) a5)))))) rC)))))))))
lemma Dk:U rx dt 9:=Y (O (E uK)) V0
lemma Vu:U aa3 dz 9:=Y (N (E uK)) Dk
lemma Vv:U zh ea 7:=e0 (N (E yM)) (G U5 a5) (H (F q6))
lemma Vw:U ob dt 7:=Y (O (F yQ)) Vv
set_option maxHeartbeats 0 in
lemma rD:a6 ms 2150280192 60142191232 ij kh 0x9ce71 9 [] Mq en=AB:=by decide +kernel
lemma Dl:U ms en 9:=e0 (O (F yR)) (G (a7 uC (Y (N (F yQ)) Vw)) (G (a4 3551 O6) (G (a4 3551 s0) (G (a4 3551 P2) a5)))) rD
lemma V1:U pf eb 4:=Y (N (I yQ)) Ao
lemma Dm:U zl dz 4:=Y (O (H yQ)) V1
lemma Vx:U ai9 dz 4:=Y (N (H yQ)) Dm
lemma Vy:U ai4 dz 4:=Y (O (E yQ)) Hb
lemma Vz:U aj0 dz 4:=Y (N (E yQ)) A0
lemma Dn:U nv dt 7:=Y (O (F qo)) Vw
lemma Do:U xi dz 7:=Y (N (F qo)) Dn
lemma Wa:U ac6 dz 7:=Y (O (I qo)) Hf
lemma Dp:U lf dz 9:=e0 (O (I yR)) (G Vx (G A3 (G Vy (G Hi (G Vz (G Dm (G Do (G Wa (G O9 (G Hm a5)))))))))) (F (I q6))
set_option maxHeartbeats 0 in
lemma rE:a6 iz rl rr gx kd 0x2358c696956b5 11 [] Mt er=AB:=by decide +kernel
lemma Dq:U iz er 11:=e0 (b7 xK (F (I uV))) (G (a4 2015 P7) (G (a4 2015 cM) (G (a4 2015 P6) (G As (G (a7 (N (I qo)) cT) (G (a7 vV O9) (G (a7 vV Vu) (G (Y (O (I yQ)) Dl) (G (a7 vV (e0 (N (F yR)) (G A3 a5) (E (F q6)))) (G (a7 vV Dp) a5)))))))))) rE
lemma Wb:U zq dt 4:=Y (O (E qo)) L5
lemma V2:U ag4 eb 4:=Y (N (E qo)) A0
lemma G2:U oq ea 4:=Y (O (F yS)) V2
lemma Wc:U aj7 ea 4:=Y (N (F yS)) G2
lemma G3:U pc dt 4:=Y (O (I yS)) Wc
lemma Wd:U vp dt 4:=Y (N (I yS)) G3
lemma We:U ai3 dz 4:=Y (O (H yS)) V1
lemma Wf:U 11012736 dz 4:=Y (N (H yS)) We
lemma Wg:U 3670912 ds 4:=Y (O (E yS)) Wf
lemma Wh:U 6553625 dt 4:=Y (N (E yS)) Wg
lemma Dr:U jz dt 6:=Y (O (F wZ)) I0
lemma Wi:U ah6 eu 7:=e0 (N (I yR)) (G (a7 qn Gq) (G (a7 (N (F wZ)) Gs) a5)) (I (I q6))
lemma V3:U nj eu 7:=Y (O (I wZ)) Wi
lemma Wj:U mr es 7:=Y (N (I wZ)) V3
lemma Wk:U nl es 7:=Y (O (H wZ)) V3
lemma V4:U ou ds 4:=Y (O (E wZ)) I1
lemma Wl:U ae0 dv 4:=Y (N (E wZ)) V4
lemma Wm:U ad7 dv 4:=Y (O (F vW)) Wl
set_option maxHeartbeats 0 in
lemma rF:a6 li ah3 ad5 ij jt 0x15aca539d6b5 10 [] Mv es=AB:=by decide +kernel
lemma Wn:U li es 10:=e0 (O (H yR)) (G (a7 xL Wb) (G (a7 xL Wd) (G (a7 xL Wh) (G (a7 xL I0) (G (a7 xL Dr) (G Wj (G Wk (G (a7 (O (I vW)) (Y (N (H wZ)) I1)) (G (a7 (O (I vW)) Wm) a5))))))))) rF
lemma Wo:U me fj 10:=Y (N (I vW)) Wn
lemma Wp:U lf fy 10:=Y (O (H vW)) Wo
lemma Wq:U 8915106 dz 4:=Y (O (E vW)) P4
lemma Wr:U yv eb 4:=Y (N (E vW)) A3
lemma Ws:U 10750528 dz 4:=Y (O (F yT)) Wr
lemma V5:U wr dt 6:=Y (O (I yT)) At
lemma Wt:U 7341824 dt 4:=Y (O (H yT)) O7
lemma L6:U ot dt 9:=e0 (N (H yR)) (G V5 (G (Y (N (I yT)) V5) (G I0 (G Aq (G Dr (G Wt a5)))))) (H (I q6))
lemma L7:U ot ed 9:=Y (N (H yT)) L6
lemma V6:U vr eb 9:=Y (O (E yT)) L7
lemma Wu:U ab5 dz 9:=Y (N (E yT)) V6
lemma Wv:U ru dz 6:=Y (O (F q1c)) O9
lemma z7:U og fc 7:=Y (N (I q1c)) V3
set_option maxHeartbeats 0 in
lemma rG:a6 td 6629624103 ab9 ib kd 0x2b4a4ab2adef7 12 [] Mx fc=AB:=by decide +kernel
lemma Ww:U xx ei 3:=e0 (O (F yU)) a5 (F (H q6))
lemma G4:U rt ef 3:=Y (N (F wI)) Ww
lemma Wx:U xh ef 8:=e0 (N (F yU)) (G (a7 qp Hj) (G (Y (O (I wI)) G4) (G (a7 qp Ar) (G (a7 qp (Y (N (I wI)) P4)) a5)))) (I (H q6))
lemma L8:U ti ef 8:=Y (N (H wI)) Wx
lemma V7:U rd ef 8:=Y (O (E wI)) L8
lemma V8:U we ea 4:=Y (O (F yV)) V4
lemma Wy:U ou dt 4:=Y (N (F yV)) V8
lemma V9:U jf ex 7:=Y (O (I yV)) cY
lemma Wz:U jr fb 7:=Y (N (I yV)) V9
lemma Xa:U rv dy 4:=Y (N (H yV)) cS
lemma Xb:U rv dz 4:=Y (O (E yV)) Xa
lemma Xc:U 2665 ek 3:=Y (N (E yV)) G4
lemma Xd:U rq ek 7:=e0 (N (I yU)) (G (a7 uA A3) (G (a7 uA Xb) (G Xc a5))) (E (H q6))
lemma Xe:U ai7 dw 4:=Y (N (F yW)) Dj
lemma Xf:U ky dx 4:=Y (O (I yW)) Ha
lemma W0:U vx dw 4:=Y (O (H yW)) Gr
set_option maxHeartbeats 0 in
lemma rH:a6 zu 4429368576 61002023424 ij kd 0x273ad6b594a55 10 [] Nd fb=AB:=by decide +kernel
lemma Xg:U lf ek 10:=Y (O (I ql)) (e0 (O (H yU)) (G (a7 (O uB) Wy) (G Wz (G (Y (O (H yV)) V9) (G (Y (O (F yW)) Xd) (G (a7 qq Xe) (G (a7 qq (Y (N (I yW)) Xf)) (G (a7 qq W0) (G (a7 (O uB) (Y (N (H yW)) O7)) (G (a7 (O uB) (Y (O (E yW)) U5)) (G (a7 (O uB) (Y (N (E yW)) Vr)) a5)))))))))) rH)
lemma Xh:U sd eb 5:=Y (O (E ql)) (e0 (N (H yU)) (G Hk a5) (F (E q6)))
lemma Ds:U uc du 6:=Y (O (F uW)) U5
lemma Xi:U uc eb 6:=Y (N (F uW)) Ds
lemma W1:U vb dv 4:=Y (N (I uW)) v3
set_option maxHeartbeats 0 in
lemma rI:a6 me ah5 ad6 ij jt 0x159ceb5ad231 10 [] Ng fg=AB:=by decide +kernel
lemma Xj:U me fg 10:=e0 (O (E yU)) (G (Y (O (H ql)) Vs) (G (Y (N (H ql)) L8) (G (a7 xM Xh) (G (a7 (N (H uW)) Wl) (G (a7 xM (Y (N (E ql)) V2)) (G (a7 xM V2) (G (a7 xM (Y (O (I uW)) Xi)) (G (a7 xM Xi) (G (a7 (N (H uW)) W1) a5))))))))) rI
lemma Xk:U lf fx 10:=Y (O (E uW)) Xj
abbrev qS:=l7 iz rl Nk dz
abbrev qU:=z5 iz rl rr gx kv
abbrev Df:=u7 gx kv zr 11 [63,4032,gu,gn] iz qS
abbrev U0:=Df.flatMap (fun s=>o4 iz gx kv 10 (AB,s))
abbrev T6:=F7 iz rl rr gx kv 10
set_option maxHeartbeats 0 in
lemma kA:(U0.take 15).all (T6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kB:((U0.drop 15).take 27).all (T6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kC:(U0.drop 42).all (T6)=AB:=by decide +kernel
lemma kY:U0.all (T6)=AB:=A5 kA (p0 kB kC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rJ:Df.all (qU 11)=AB:=Q4 iz rl rr gx kv 8 Df (by decide +kernel) kY
lemma L9:U iz dz 11:=j5 (c8 gu (N (E wJ)) (c5 (b7 xK (I (I uV))) (G Wp a5) (I (E q6))) (c7 xN (c8 gn (N (H wJ)) (k8 [gu] Dq) (c7 (O (E wJ)) (c8 63 (N (I wJ)) (c5 (b7 xK (H (I uV))) (G Xk a5) (H (E q6))) (c7 (O (H wJ)) (c8 4032 (N (F wJ)) (c5 (b7 xK (E (I uV))) (G Xg a5) (E (E q6))) (c7 (O (I wJ)) (c5 (b7 xK (F (H uV))) (G (a4 2047 (c9 (Y (O (F wJ)) (a8 dB)))) (G Dp (G Wa (G Do (G O9 (G Hm (G Wv (G Hl (G Dm (G Vx (G A3 (G Vy (G Hi (G Vz (G (a4 2047 cM) (G (a4 2047 P7) (G (a4 2047 P6) (G Vu (G A0 (G We (G Xb (G Hb a5)))))))))))))))))))))) rJ)))))))))
lemma Xl:U tj eb 11:=Y (O (I uM)) L9
lemma M0:U wj dw 4:=Y (O (E uM)) Wc
lemma M1:U jh dw 6:=Y (N (E uM)) cQ
lemma Dt:U jf dw 6:=Y (O (F qr)) M1
lemma W2:U jr dw 6:=Y (N (F qr)) M1
lemma Xm:U ae6 dw 5:=Y (O (I qr)) (e0 (N (E yU)) (G V8 a5) (F (F q7)))
set_option maxHeartbeats 0 in
lemma rK:a6 ik pb oa ij jk 0xa4e73ad655 10 [] Nm fm=AB:=by decide +kernel
lemma Du:U lx ds 6:=Y (N (E qr)) I5
lemma W3:U lx dw 6:=Y (O (F yX)) Du
lemma Dv:U jm dw 6:=Y (N (F yX)) W3
lemma Dw:U lp dw 6:=Y (O (I yX)) Dv
lemma Dx:U kr dw 6:=Y (N (I yX)) Dv
lemma Xn:U kr ep 7:=Y (O (H yX)) z7
lemma Xo:U oq ds 4:=Y (N (H yX)) A0
lemma Xp:U ae9 ds 4:=Y (O (E yX)) Ao
lemma Dy:U jm ep 7:=Y (N (E yX)) z7
lemma Xq:U ag6 ds 4:=Y (O (I q6l)) A0
lemma Dz:U yn dx 4:=Y (N (I q6l)) V8
lemma G5:U s2 ds 4:=Y (O (H q6l)) Xq
lemma Xr:U ng ee 8:=e0 (O (F yY)) (G (a7 tW Xq) (G (a7 q1b Dz) (G (a7 tW G5) (G (a7 tW (Y (N (H q6l)) I5)) (G (a7 q1b O8) a5))))) (E (F q7))
lemma Ea:U ni dw 4:=Y (O (H vX)) Dj
set_option maxHeartbeats 0 in
lemma rL:a6 ik pb oa ij kc ai0 10 [gp,gv,gy,gm] Nr dw=AB:=by decide +kernel
lemma G6:U ik dw 10:=j5 (c8 gm (O (F xA)) (c5 (b7 uN (I (H uV))) (G (a7 uG W0) (G (Y (N (H uM)) z7) (G (a7 uG M0) (G (a7 (O (H qr)) V1) (G (a7 uG M1) (G (a7 uG Dt) (G (a7 uG W2) (G (a7 uG Xm) a5)))))))) rK) (c7 (N (F xA)) (c8 gy (O (E xO)) (c5 (b7 uN (H (H uV))) (G Wz (G (a7 qq W0) (G (a7 (O uB) (Y (N (H qr)) O7)) (G (Y (O (E qr)) P0) (G (a7 qq Dw) (G (a7 qq Dx) a5)))))) (I (F q7))) (c7 (N (E xO)) (c8 gv (O (H xO)) (c5 (b7 uN (E (H uV))) (G Xn (G (a7 (O wK) Xo) (G (a7 (O wK) Xp) (G Dy (G (a7 (N wK) W2) (G (a7 (N wK) Dt) a5)))))) (H (F q7))) (c7 (N (H xO)) (c8 gp (O (I xO)) (c5 (b7 uN (F (E uV))) (G V9 (G (a7 xP Xm) (G (a7 (O (I vX)) G2) (G (a7 xP M0) (G (a7 (O (I vX)) O7) (G (a7 xP Dw) (G (a7 xP Dx) (G (Y (O (F vX)) Xr) a5)))))))) (F (I q7))) (c7 (N (I xO)) (c5 (b7 uN (I (E uV))) (G (Y (N (I vX)) V8) (G W0 (G W2 (G Dt (G Dx (G Dw (G M1 (G (Y (N (H vX)) Ea) (G Ap (G cO (G M0 (G (Y (O (E vX)) V1) (G (Y (N (E vX)) Ea) (G (Y (O (F xO)) M0) (G (Y (N (F xO)) Ap) (G Ea (G Dv a5))))))))))))))))) rL)))))))))
lemma Eb:U rm du 6:=Y (O (H xA)) Ds
lemma w7:b8 kz 7:=c9 (Y (N (H xA)) (a8 w8))
lemma G7:b8 ue 7:=c9 (Y (O (E xA)) (a8 w7))
lemma rM:a6 kt af8 af5 ii js 0x4a94a5272 9 [63,4032,ie,gr] Ny dt=AB:=by decide +kernel
lemma W4:U kt dt 9:=j5 (c8 gr (O (H uK)) (c5 (b7 (H tX) (H (E uV))) (G (Y (N (I xA)) cX) a5) (I (I q7))) (c7 vU (c8 63 (O (E yZ)) (c5 (b7 (H tX) (E (E uV))) (G Wj a5) (H (I q7))) (c7 (N (E yZ)) (c8 4032 (O (F uK)) (c5 (b7 (H tX) (F (F uX))) (G (a7 (N (F wZ)) V5) (G (a4 3581 Gy) (G (a4 3581 D9) (G (a7 qn cU) (G (a7 qn Gq) a5))))) (E (I q7))) (c7 (N (H yZ)) (c8 ie (O (E wH)) (c5 (b7 (H tX) (I (F uX))) (G (a7 (O uO) Eb) (G (a4 3579 G7) (G (a7 qs (e0 (N (F yY)) (G G3 a5) (F (H q7)))) (G (a7 qs (e0 (O (I yY)) (G U6 a5) (I (H q7)))) (G (a4 3579 (c9 (Y (N (E xA)) (a8 Ho)))) (G (a7 (O uO) Ds) (G (a7 qs G3) a5))))))) (H (H q7))) (c7 (O (H yZ)) (c5 (b7 (H tX) (H (F uX))) (G V5 (G (a4 3583 D9) (G (Y (O (I yZ)) L5) (G L5 (G (Y (N (I yZ)) Gt) (G G3 (G U6 a5))))))) rM)))))))))
lemma Ec:U rc eb 9:=Y (O (F zA)) W4
lemma Ed:b8 vj 3:=n2 (N (I yY)) a5 (E (H q7))
lemma G8:b8 rn 3:=c9 (Y (N (F zA)) (a8 Ed))
lemma Ee:b8 wz 3:=c9 (Y (O (I zA)) (a8 G8))
lemma Xs:b8 af0 3:=c9 (Y (N (I zA)) (a8 Ee))
lemma M2:b8 tx 3:=c9 (Y (O (H zA)) (a8 Xs))
lemma W5:b8 vw 3:=c9 (Y (N (H zA)) (a8 M2))
lemma G9:b8 pe 5:=c9 (Y (O (E zA)) (a8 D9))
lemma C1:b8 lp 5:=c9 (Y (N (E zA)) (a8 G9))
lemma z8:b8 jm 5:=c9 (Y (O (F zB)) (a8 C1))
lemma Ef:b8 sj 3:=n2 (O (H yY)) a5 (F (E q7))
lemma Eg:b8 af6 4:=n2 (N (H yY)) (G (c9 (Y (N (F zB)) (a8 Ef))) a5) (I (E q7))
lemma Xt:b8 zz 4:=c9 (Y (O (I zB)) (a8 Eg))
lemma W6:b8 ta 6:=n2 (O (E yY)) (G P1 (G G8 (G Xt a5))) (H (E q7))
lemma W7:b8 vf 6:=c9 (Y (N (I zB)) (a8 W6))
lemma M3:b8 ob 6:=c9 (Y (O (H zB)) (a8 W7))
lemma W8:b8 pu 6:=c9 (Y (N (H zB)) (a8 M3))
lemma D3:b8 pt 6:=c9 (Y (O (E zB)) (a8 W8))
lemma W9:U jh dt 6:=Y (N (E zB)) I0
lemma Xu:U jr dt 6:=Y (O (F zC)) H9
set_option maxHeartbeats 0 in
lemma rN:a6 ik pb oa ij jb 0x1294a75 9 [] Od en=AB:=by decide +kernel
lemma Xv:U ik en 9:=e0 (b7 uN (E (F uX))) (G (a4 3551 W5) (G (a4 3551 z8) (G (a4 3551 D3) (G (a7 uC W9) (G (a7 uC Xu) a5))))) rN
lemma Xw:U ko ev 9:=Y (N (F zC)) Xv
lemma X0:b8 ya 5:=c9 (Y (N (I zC)) (a8 P1))
lemma Eh:b8 nl 5:=c9 (Y (O (H zC)) (a8 X0))
lemma Ei:b8 nj 5:=c9 (Y (N (H zC)) (a8 Eh))
lemma X1:b8 yf 3:=c9 (Y (O (E zC)) (a8 G8))
lemma M4:U ko ec 10:=Y (N (H wL)) G6
lemma X2:U jd ed 11:=Y (N (H zD)) L9
lemma Ej:U la dt 11:=Y (O (F zE)) L9
lemma Xx:U nl dt 6:=Y (O (H zE)) U8
lemma Ek:U os ef 7:=e0 (N (F zF)) (G G4 (G (a7 qp Hj) a5)) (F (I q8))
lemma El:b8 99864 3:=c9 (Y (O (E zE)) (a8 P3))
lemma Xy:b8 233016 4:=n2 (O (I zF)) (G El a5) (H (I q8))
lemma Em:b8 ak4 6:=c9 (Y (N (F zG)) (a8 (c9 (Y (O (F zG)) (a8 (n2 (N (I zF)) (G P1 (G P3 (G Xy (G (c9 (Y (N (E zE)) (a8 P3))) (G Gx a5))))) (E (I q8))))))))
lemma M5:b8 sh 5:=c9 (Y (O (I zG)) (a8 I2))
lemma Xz:U 7340060 dt 4:=Y (N (I zG)) Wh
lemma rO:a6 ix ui ug ji jt 0x14a52929ce52 9 [63,4032,ie] On dt=AB:=by decide +kernel
lemma M6:U ix dt 9:=j5 (c8 63 (O (E yZ)) (c5 (b7 wC (I (I uX))) (G Wk a5) (H (F q8))) (c7 (O (E zG)) (c8 4032 (O (F uK)) (c5 (b7 wC (H (I uX))) (G V3 a5) (E (F q8))) (c7 (N (H zG)) (c8 ie (O (E wH)) (c5 (b7 wC (E (I uX))) (G (a7 qs Di) (G (a7 qs Xx) (G (a7 (O uO) Eb) (G (Y (N (H zE)) Ek) a5)))) (I (I q8))) (c7 (O (H zG)) (c5 (b7 wC (F (H uX))) (G Xx (G (a4 3583 Em) (G (a4 3583 M5) (G (a4 3583 I2) (G Di (G Wt (G Wd (G Xz (G Wb a5))))))))) rO)))))))
lemma X3:U jc dt 9:=e0 (b7 q1d (I (H uX))) (G I0 (G Xz (G (a4 3583 A4) (G Gt (G Wy (G (Y (N (E zG)) U6) (G W9 (G Dn a5)))))))) (F (H q8))
lemma En:U kq ds 10:=Y (N (H zH)) G6
lemma Ya:U lw ep 10:=e0 (O (H zF)) (G Dy (G (Y (N (E zH)) z7) (G Xn (G (Y (O (F xQ)) z7) a5)))) (I (H q8))
lemma Yb:U od eg 8:=Y (O (H xQ)) V7
lemma Yc:U ak8 dv 5:=e0 (N (H zF)) (G (a4 4094 Ef) a5) (H (H q8))
set_option maxHeartbeats 0 in
lemma rP:a6 uu 6443004160 1075052736 jg 16 17 7 [] Ot du=AB:=by decide +kernel
lemma X4:U uu du 7:=e0 (O (E zF)) (G (Y (N (E xQ)) Yc) a5) rP
lemma M7:U tm ds 5:=Y (O (F q1e)) Yc
lemma Yd:U ab2 du 5:=Y (N (F q1e)) M7
lemma Eo:U xg du 5:=Y (O (I q1e)) Yd
lemma X5:U wg du 5:=Y (N (I q1e)) Eo
lemma H0:U nt ds 7:=e0 (N (E zF)) (G C4 (G v3 a5)) (E (H q8))
lemma Ye:U sg ds 7:=Y (O (H q1e)) H0
lemma Yf:U xu eg 9:=e0 (O (F zI)) (G (a7 vY X4) (G (a7 q6j v3) (G (a7 vY X5) (G (a7 q6j Ye) a5)))) (F (E q8))
lemma X6:U wf ds 7:=Y (N (E q1e)) H0
lemma M8:U oe ds 4:=Y (O (F xB)) U9
lemma Yg:U ux ds 4:=Y (N (F xB)) A0
lemma Ep:U ut ds 4:=Y (O (I xB)) v3
lemma C2:U si ds 4:=Y (N (I xB)) v3
lemma Eq:U yl ds 7:=Y (N (E xB)) X6
lemma Er:U mt ef 6:=e0 (O (I zI)) a5 (E (E q8))
lemma X7:U nd ee 6:=Y (N (I zJ)) Er
lemma Yh:U nj eg 6:=Y (O (H zJ)) X7
lemma Es:U ml eg 6:=Y (N (H zJ)) X7
lemma Yi:U zq dv 4:=Y (O (I xR)) W1
lemma Yj:U nl dv 6:=Y (N (I xR)) U7
set_option maxHeartbeats 0 in
lemma rQ:a6 ix ui ug ji jb 0x14a5251 9 [63,4032,ie,gr] Pc ds=AB:=by decide +kernel
lemma X8:U ix ds 9:=j5 (c8 gr qt (c5 (b7 wC (E (H uX))) (G (Y (O (I zJ)) z7) a5) (H (E q8))) (c7 vU (c8 ie qu (c5 (b7 wC (F (E uX))) (G Yh (G Es (G (a7 q6j H0) (G (Y (O (E zJ)) Er) a5)))) (F (F q9))) (c7 (O (H vM)) (c8 4032 (N (F vM)) (c5 (b7 wC (I (E uX))) (G (a7 (N (F xR)) v3) (G (a7 (N (F xR)) C4) (G (Y (N (E zJ)) Ek) (G (a7 (O (E xB)) (Y (O (F xR)) U8)) a5)))) (I (F q9))) (c7 (O (I vM)) (c8 63 (N (E xR)) (c5 (b7 wC (H (E uX))) (G (a7 wD C4) (G (a4 3838 He) (G (a7 wD I4) (G (a7 wD P4) (G (a7 xI Yi) (G (a7 xI Yj) a5)))))) (H (F q9))) (c7 (O (F vM)) (c5 (b7 wC (E (E uX))) (G H0 (G C4 (G v3 (G P4 (G (Y (O (E xR)) v3) a5))))) rQ)))))))))
lemma X9:U ix dv 9:=Y (O (E vM)) X8
lemma M9:U ku dv 9:=Y (N (E vM)) X9
lemma Y0:U kn dv 9:=Y (O (F zK)) M9
lemma Yk:U ow ds 6:=Y (N (F zK)) C4
lemma N0:U kk ee 8:=e0 (N (I zI)) (G (a7 tW I1) (G (a7 q1b D8) (G (a7 tW Yk) (G X7 a5)))) (E (F q9))
lemma Yl:U kx ei 8:=Y (O (I zK)) N0
lemma Ym:U lr ew 8:=Y (N (I zK)) Yl
lemma Et:U kr ds 6:=Y (O (E zK)) Hl
lemma Y1:U jm ds 6:=Y (N (E zK)) I5
lemma Eu:U lw ds 9:=e0 (O (H zI)) (G I5 (G Du (G Xp (G Et (G Y1 (G Eq a5)))))) (F (I q9))
lemma H1:U ro dy 9:=Y (O (F wM)) Eu
lemma Ev:U jq dy 9:=Y (N (F wM)) H1
lemma N1:U lz dv 9:=Y (O (I wM)) Ev
lemma Yn:U rp ew 11:=e0 (N (H zI)) (G (a7 (N (I wM)) (Y (O (F zJ)) Eq)) (G (a7 (N (I wM)) (Y (N (F zJ)) V2)) (G (a7 (N (I wM)) G2) (G (a7 (O (H wM)) Y0) (G Ym (G (Y (O (H zK)) N0) (G (Y (N (H zK)) N0) (G (a7 (O (H wM)) N1) a5)))))))) (I (I q9))
lemma Yo:U ku ec 9:=Y (N (H wM)) M6
lemma Y2:U ku dw 9:=Y (O (E wM)) Yo
lemma Ew:U lk ei 8:=Y (N (E wM)) V7
lemma Y3:U vo em 8:=Y (O (F qv)) Ew
lemma Yp:U pe dw 6:=Y (N (F qv)) Eb
lemma Ex:U xt dy 6:=Y (N (I qv)) Du
lemma Yq:U aj5 dw 4:=Y (O (E qv)) I4
lemma Yr:b8 ae2 4:=c9 (Y (N (I vN)) (a8 Xy))
lemma N2:U lh ds 7:=e0 (O (F zL)) (G (a4 3839 Yr) (G M7 a5)) (F (E q9))
lemma C3:b8 jr 5:=c9 (Y (O (H vN)) (a8 P7))
lemma Y4:b8 lj 5:=c9 (Y (N (H vN)) (a8 C3))
set_option maxHeartbeats 0 in
lemma rR:a6 im ph ov ii jk 0xa52948ce72 9 [ie,gr,gn] Po ds=AB:=by decide +kernel
lemma N3:U im ds 9:=j5 (c8 gr qt (c5 (b7 xJ (H (F uY))) (G (Y (O (I vN)) z7) a5) (H (H q9))) (c7 vU (c8 gn qw (c5 (b7 xJ (E (F uY))) (G N0 a5) (E (H q9))) (c7 (N (I uK)) (c8 ie qu (c5 (b7 xJ (F (I uY))) (G Es (G Yh (G (a7 q6j Ye) (G (a7 q6j N2) a5)))) (I (E q9))) (c7 (O (E vN)) (c5 (b7 xJ (I (I uY))) (G Yk (G (a4 3839 Y4) (G (a4 3839 Av) (G N2 (G Wg (G v3 (G M8 (G C2 a5)))))))) rR)))))))
lemma Ys:U kt dv 9:=Y (O (F zM)) N3
lemma Y5:U pd dv 9:=Y (N (F zM)) Ys
lemma Y6:U mo dv 9:=Y (O (I zM)) Y5
lemma Y7:U kn ea 9:=Y (N (I zM)) Y0
lemma Ey:U ix dy 9:=Y (O (H zM)) Y7
lemma Ez:U xv ds 7:=Y (O (E zM)) H0
lemma Yt:U s8 ds 7:=Y (N (E zM)) X6
lemma Yu:U ul dv 10:=Y (N (F zN)) (e0 (N (F zL)) (G X6 (G Ep (G Eu (G Ez (G Yt (G (Y (O (F zN)) Eq) a5)))))) (H (E q9)))
lemma Y8:U ox du 7:=Y (O (I zN)) N2
lemma Y9:U ld du 7:=Y (N (I zN)) Y8
lemma Z0:U pn du 7:=Y (O (H zN)) Y9
lemma Yv:U ac3 du 7:=Y (N (H zN)) Z0
lemma Yw:U ab1 du 7:=Y (O (E zN)) Z0
lemma Z1:U tw em 4:=e0 (O (I zL)) a5 (E (E q9))
lemma Fa:U rh dv 6:=Y (O (F zO)) U7
lemma Yx:U kn ds 9:=Y (N (F zO)) X8
lemma Fb:U zo dv 4:=Y (N (I zO)) Gp
lemma Z2:b8 nt 6:=n2 (N (H zL)) (G I2 a5) (I (I r0))
lemma N4:b8 tb 6:=c9 (Y (O (F zP)) (a8 Z2))
lemma Yy:b8 os 6:=c9 (Y (N (F zP)) (a8 N4))
lemma Fc:b8 re 6:=c9 (Y (O (I zP)) (a8 Yy))
lemma H2:b8 ur 6:=c9 (Y (N (I zP)) (a8 Fc))
lemma Z3:b8 s4 6:=c9 (Y (O (H zP)) (a8 H2))
lemma Fd:b8 120669 6:=c9 (Y (N (H zP)) (a8 Z3))
lemma Z4:b8 yp 6:=c9 (Y (O (E zP)) (a8 Fd))
lemma Yz:U pv ds 7:=Y (O (F zQ)) N2
lemma Za:U aa5 dy 7:=Y (N (F zQ)) Yz
lemma Zb:U ai8 dv 7:=Y (O (I zQ)) Za
lemma Zc:U aj4 dv 7:=Y (N (I zQ)) Zb
lemma Zd:U vc dv 4:=Y (O (E zQ)) W1
lemma Ze:U pg dv 7:=Y (O (I zR)) Zc
set_option maxHeartbeats 0 in
lemma rS:a6 il lu lq ia zf ze 12 [gp,gw,gv,gy,gm] Px dv=AB:=by decide +kernel
lemma Fe:U il dv 12:=j5 (c8 gp (N (I vO)) (c5 (b7 uH (F (F uY))) (G Yn a5) (H (I q9))) (c7 xS (c8 gm (N (F vO)) (c5 (b7 uH (I (F uY))) (G (Y (N (F vN)) (e0 (N (E zI)) (G (a7 q6m Y2) (G Y3 (G (a7 q6m Yp) (G (a7 q6m (Y (O (I qv)) W3)) (G (a7 qx Ex) (G (a7 q6m (Y (O (H qv)) (e0 (O (E zI)) (G Hc a5) (E (I q9))))) (G (a7 q6m (Y (N (H qv)) W4)) (G (a7 q6m Yq) a5)))))))) (F (H q9)))) a5) (I (H q9))) (c7 (O (I vO)) (c8 gw (N (E zR)) (c5 (b7 uH (H (I uY))) (G (a7 uZ Y6) (G (a7 (O (E qy)) Ey) (G (a7 uZ M9) (G (Y (N (H zM)) Er) (G (a7 uZ Yu) (G (Y (O (H qy)) (e0 (O (H zL)) (G (a7 vY Yv) (G (a7 vY Yw) (G (a7 q6j Ez) (G (a7 q6j Yt) (G (a7 q6j U9) (G (Y (N (I qy)) (e0 (N (I zL)) (G (Y (N (E zN)) Z1) (G (Y (O (F qy)) Z1) (G (Y (N (F qy)) Z1) (G (Y (O (I qy)) Z1) a5)))) (F (F r0)))) a5)))))) (I (F r0)))) (G (a7 uZ Y5) a5))))))) (H (F r0))) (c7 (O (F vO)) (c8 gy (N (H zR)) (c5 (b7 uH (E (I uY))) (G (Y (N (E qy)) Ya) a5) (E (F r0))) (c7 (O (E zR)) (c8 gv (N (I zR)) (c5 (b7 uH (F (H uY))) (G (a7 wD Xo) (G (a7 xI Fa) (G (a7 wD Et) (G (a7 xI Yu) (G (a7 wD C4) (G (a7 wD X8) (G (a7 wD Yx) (G (Y (O (I zO)) L8) (G (a7 xI Fb) a5))))))))) (F (I r0))) (c7 (O (H zR)) (c5 (b7 uH (I (H uY))) (G (Y (O (H zO)) Wm) (G (Y (O (E zO)) (Y (N (H zO)) H0)) (G X9 (G Y5 (G Y6 (G Y0 (G N1 (G (a4 4094 w7) (G (Y (N (E zO)) W1) (G (a4 4094 (c9 (Y (N (E zP)) (a8 Z4)))) (G Zc (G (Y (O (H zQ)) Gp) (G Yi (G (Y (N (H zQ)) O8) (G (Y (N (E zQ)) Zd) (G Zd (G Fb (G (a4 4094 (c9 (Y (O (F zR)) (a8 Fd)))) (G (Y (N (F zR)) Ha) (G Yj (G U7 (G Fa (G Ze a5))))))))))))))))))))))) rS)))))))))))
lemma Zf:U tu ez 8:=Y (N (E vO)) Y3
lemma N5:U od du 7:=Y (N (F xT)) Y8
lemma Z5:U lk dy 7:=Y (O (I xT)) N5
lemma Z6:U wn dy 5:=Y (N (I xT)) X5
lemma Ff:U sc ds 7:=Y (O (H xT)) X4
lemma Fg:U xp dy 7:=Y (N (H xT)) Ff
set_option maxHeartbeats 0 in
lemma rT:a6 jw wq mf gx jb 0x1394a92 10 [63,gr,gu,gn] Qc dy=AB:=by decide +kernel
lemma Zg:U jw dy 10:=j5 (c8 gu (O (H vA)) (c5 (b7 xU (H (H uY))) (G Y3 a5) (H (I r0))) (c7 xN (c8 gn qz (c5 (b7 xU (E (H uY))) (G Ew a5) (E (I r0))) (c7 (O (E wJ)) (c8 gr q10 (c5 (b7 xU (F (E uY))) (G Zf a5) (F (H r0))) (c7 (O (I vA)) (c8 63 (N (E xT)) (c5 (b7 xU (I (E uY))) (G (Y (O (F xT)) Yf) a5) (I (H r0))) (c7 (O (F vA)) (c5 (b7 xU (H (E uY))) (G Z5 (G Z6 (G Fg (G (Y (O (E xT)) N2) (G (a4 3967 Z3) a5))))) rT)))))))))
lemma Z7:U np ei 8:=Y (O (E vA)) (e0 (O (E zL)) (G Xc (G (a7 uA Wq) (G (a7 uA (Y (N (H vA)) Wr)) (G (a7 uA Ws) (G (a7 uA Wf) (G (a7 uA Hn) a5)))))) (H (H r0)))
lemma Fh:U kq em 9:=e0 (N (E zL)) (G (a4 3951 A6) (G (a7 q6m W3) (G (a7 q6m (Y (N (F wN)) W3)) (G (a7 qx Z5) a5)))) (H (E r0))
lemma H3:b8 oc 5:=c9 (Y (N (I wN)) (a8 s0))
set_option maxHeartbeats 0 in
lemma rU:a6 ju wx vd gx jn 0x2759d694 10 [4032,ie,gr,gn] Qj dy=AB:=by decide +kernel
lemma Zh:U ju dy 10:=j5 (c8 gn qz (c5 (b7 (O wO) (E (E uY))) (G Z7 a5) (E (H r0))) (c7 xV (c8 gr q10 (c5 (b7 (O wO) (F (F vC))) (G (Y (N (E vA)) Z7) a5) (F (E r0))) (c7 (O (F vB)) (c8 4032 (N (E wN)) (c5 (b7 (O wO) (I (F vC))) (G (Y (O (F wN)) Wi) a5) (I (E r0))) (c7 (N (F uK)) (c8 ie (O (E wN)) (c5 (b7 (O wO) (H (F vC))) (G (Y (O (I wN)) Fh) a5) (E (E r0))) (c7 (N (E wH)) (c5 (b7 (O wO) (E (F vC))) (G (a4 3967 O6) (G (a4 3967 H3) (G (Y (O (H wN)) Gs) (G Ay (G Xa (G (Y (N (H wN)) Ay) a5)))))) rU)))))))))
lemma Fi:U xn ds 5:=Y (N (I vB)) M7
lemma v0:b8 jh 5:=c9 (Y (O (H vB)) (a8 P6))
lemma N6:b8 kp 5:=c9 (Y (N (H vB)) (a8 v0))
lemma Fj:U xw ds 4:=Y (O (E vB)) I1
lemma Fk:U xo ee 3:=Y (N (E vB)) G4
set_option maxHeartbeats 0 in
lemma rV:a6 li ah3 ad5 ij jt 0x11ad6b4a4e71 9 [] Ql ee=AB:=by decide +kernel
lemma Fl:U rc ec 9:=Y (O (H zS)) V0
lemma Zi:U ja ec 10:=e0 (b7 q1f (E (I vC))) (G Fl a5) (F (I r3))
lemma Zj:U 15179385 du 9:=Y (N (H zS)) N3
lemma Fm:U rc du 9:=Y (O (E zS)) Zj
lemma Zk:U ae4 ds 5:=Y (N (E zS)) M7
lemma Fn:U mh ds 6:=e0 (O (I zT)) (G Zk a5) (H (I r3))
lemma Zl:U xl ds 8:=e0 (N (I zT)) (G M8 (G Fn (G (a4 3839 Y4) (G M7 (G v3 a5))))) (E (I r3))
lemma D4:b8 kk 7:=c9 (Y (O (F xC)) (a8 dC))
lemma Z8:b8 lh 6:=n2 (O (H zT)) (G s0 a5) (F (H r3))
lemma Zm:b8 sg 6:=c9 (Y (N (F xC)) (a8 Z2))
lemma Zn:b8 7456540 6:=c9 (Y (O (I xC)) (a8 Em))
lemma Fo:b8 ak6 3:=c9 (Y (O (H xC)) (a8 El))
lemma Fp:b8 im 8:=n2 (b7 xJ (I (H vC))) (G s0 (G D4 (G I3 (G Ei (G Z8 (G Zm (G (c9 (Y (N (I xC)) (a8 Zn))) (G Fo a5)))))))) (I (H r3))
lemma Zo:b8 rc 8:=c9 (Y (N (H xC)) (a8 Fp))
set_option maxHeartbeats 0 in
lemma rW:a6 ja uz tq gz js 0x46958cab4 10 [63,4032,ie,gr,gn] Qv ds=AB:=by decide +kernel
lemma Zp:U ab4 dy 10:=Y (N (F zU)) (j5 (c8 gr qt (k8 [] (a7 (O (I vB)) (e0 (b7 q1f (F (I vC))) (G L7 a5) (F (F r3))))) (c7 vU (c8 gn qw (c5 (b7 q1f (I (I vC))) (G (e0 (O (F zT)) (G (a7 tW Ff) (G (a7 tW Fi) (G (a4 3807 N6) (G (a7 tW M8) (G (a7 tW Fj) (G (Y (O (F zS)) Fk) (G (Y (N (F zS)) Fk) (G Fk (G (Y (O (I zS)) Xd) a5))))))))) rV) a5) (I (F r3))) (c7 (N (I uK)) (c8 63 (N (E xR)) (c5 (b7 q1f (H (I vC))) (G (Y (N (I zS)) (e0 (N (F zT)) (G (a7 qx Fg) (G (a4 3951 h7) (G (a4 3951 cN) (G (a7 q6m Yp) (G (a7 q6m Yq) a5))))) (H (F r3)))) a5) (E (F r3))) (c7 (O (F zU)) (c8 4032 (N (F vM)) (k8 [63,gr,gn] (a7 (O (E xB)) Zi)) (c7 (N (E xC)) (c8 ie qu (k8 [63,4032,gr,gn] (a7 vY (e0 (b7 q1f (F (H vC))) (G Fm a5) (I (I r3))))) (c7 (O (E xC)) (c5 (b7 q1f (H (H vC))) (G Fi (G M8 (G Ff (G Zl (G Fj (G Zk (G (a4 3839 Zo) a5))))))) rW))))))))))))
abbrev Mi:=l7 d5 ke Qw ei
abbrev qV:=z5 d5 ke km gq kh
abbrev sU:List i5:=[⟨0,Nat.sub 0x9ce74 (g1 Mi),Mi⟩]
lemma rX:sU.all (qV 14)=AB:=by decide +kernel
lemma Zq:U iy dy 10:=e0 (b7 wP (F (E vC))) (G H1 a5) (H (H r3))
lemma Fq:U jd dw 10:=Y (N (I zU)) Zq
lemma Fr:U kn dw 9:=Y (O (H zU)) Y2
lemma Zr:U rp dw 10:=e0 (N (H zT)) (G Fr a5) (E (H r3))
lemma Zs:U yr du 10:=Y (O (E zU)) (e0 (N (E zT)) (G N3 (G X8 a5)) (F (F r4)))
lemma H4:b8 kr 5:=c9 (Y (N (E zU)) (a8 C1))
lemma Zt:b8 7987230 6:=c9 (Y (O (F zV)) (a8 Z3))
lemma N7:b8 ix 8:=n2 (b7 wC (H (I vD))) (G Ei (G Eh (G M5 (G I3 (G I2 (G D9 (G Zt (G (c9 (Y (N (F zV)) (a8 Em))) (G Zn (G (c9 (Y (O (I zV)) (a8 Z3))) (G Z2 (G Z4 (G Fo (G He a5)))))))))))))) (E (I r4))
lemma Z9:b8 ku 8:=c9 (Y (N (I zV)) (a8 N7))
lemma Fs:b8 kn 8:=c9 (Y (O (H zV)) (a8 Z9))
lemma Zu:b8 aj1 3:=c9 (Y (N (H zV)) (a8 El))
lemma Aa:b8 yc 3:=c9 (Y (O (E zV)) (a8 Zu))
lemma Ab:b8 yj 3:=c9 (Y (N (E zV)) (a8 Hd))
lemma N8:b8 nn 3:=c9 (Y (O (F zW)) (a8 Hd))
lemma Ac:b8 pf 3:=c9 (Y (N (F zW)) (a8 P3))
lemma Ft:b8 pv 6:=c9 (Y (O (I zW)) (a8 Z8))
lemma Ad:b8 wd 6:=c9 (Y (N (I zW)) (a8 Ft))
lemma Ae:b8 tk 4:=n2 (O (F zX)) (G W5 a5) (F (H r4))
lemma H5:b8 uq 5:=c9 (Y (O (H zW)) (a8 h7))
lemma Zv:b8 5768576 3:=c9 (Y (N (H zW)) (a8 Fo))
lemma Fu:b8 ye 6:=n2 (N (F zX)) (G H5 (G A6 (G Zu (G N8 (G Zv a5))))) (I (H r4))
lemma Zw:b8 zv 6:=c9 (Y (O (E zW)) (a8 Fu))
lemma Af:b8 vq 6:=c9 (Y (N (E zW)) (a8 Zw))
lemma Zx:U ni ea 4:=Y (O (F q6n)) G2
lemma y5:b8 ik 8:=c9 (j5 (c8 gp uU (c5 (b7 uN (E (I vD))) (G (a4 4031 Aa) (G (a4 4031 Ab) (G (a4 4031 N8) (G (a4 4031 Ac) (G (a4 4031 y3) (G (a4 4031 C3) (G (a4 4031 v0) (G (a4 4031 H4) (G (a4 4031 C1) (G (a4 4031 z8) (G (a4 4031 Ad) (G (a4 4031 D3) (G (a4 4031 Ae) (G (a4 4031 Af) (G H9 (G G2 (G Zx a5))))))))))))))))) (H (H r4))) (c7 xS (c8 gv vR (c5 (b7 uN (F (H vD))) (G (a4 3839 Aa) (G (a4 3839 Ab) (G (a4 3839 N8) (G (a4 3839 Ac) (G (a4 3839 y3) (G (a4 3839 C3) (G (a4 3839 v0) (G (a4 3839 H4) (G (a4 3839 C1) (G (a4 3839 z8) (G (a4 3839 Ad) (G (a4 3839 D3) (G (a4 3839 Ae) (G (a4 3839 Af) (G Y1 (G Et a5)))))))))))))))) (E (H r4))) (c7 (O (H q6n)) (c8 gy vS (c5 (b7 uN (I (H vD))) (G (a4 3583 Aa) (G (a4 3583 Ab) (G (a4 3583 N8) (G (a4 3583 Ac) (G (a4 3583 y3) (G (a4 3583 C3) (G (a4 3583 v0) (G (a4 3583 H4) (G (a4 3583 C1) (G (a4 3583 z8) (G (a4 3583 Ad) (G (a4 3583 D3) (G (a4 3583 Ae) (G (a4 3583 Af) (G W9 (G Xu a5)))))))))))))))) (F (E r4))) (c7 (O (I q6n)) (c5 (b7 uN (H (H vD))) (G (a8 Aa) (G (a8 Ab) (G (a8 N8) (G (a8 Ac) (G (a8 y3) (G (a8 C3) (G (a8 v0) (G (a8 H4) (G (a8 C1) (G (a8 z8) (G (a8 Ad) (G (a8 D3) (G (a8 Ae) (G (a8 Af) a5)))))))))))))) (I (E r4))))))))))
lemma N9:b8 kq 8:=c9 (Y (O (E q6n)) (a8 y5))
lemma Fv:b8 zg 8:=c9 (Y (N (E q6n)) (a8 N9))
lemma Fw:b8 uk 8:=c9 (Y (O (F q17)) (a8 Fv))
lemma H6:b8 ko 8:=c9 (Y (N (F q17)) (a8 Fw))
lemma Ag:b8 s3 8:=c9 (Y (O (I q17)) (a8 H6))
set_option maxHeartbeats 0 in
lemma rY:a6 il lu lq ia oo 0x1794ab29ca729d6b5 11 [63,ie,gr,gu,gp,gw,gv,gy,gm] Rr Z=AB:=by decide +kernel
lemma Zy:b8 il 11:=c9 (j5 (c8 gu vZ (c5 (b7 uH (I (E vC))) (G Zr (G Y2 a5)) (F (E r3))) (c7 xN (c8 gr xD (c5 (b7 uH (H (E vC))) (G (Y (N (H zU)) (e0 (O (E zT)) (G M6 (G V0 a5)) (I (E r3)))) a5) (H (E r3))) (c7 (N (E q6q)) (c8 63 xE (c5 (b7 uH (E (E vC))) (G Y6 (G N1 a5)) (E (E r3))) (c7 (N (H q6q)) (c8 ie wE (c5 (b7 uH (F (F vD))) (G Zs a5) (I (F r4))) (c7 (N (I q6q)) (c8 gm vT (c5 (b7 uH (I (F vD))) (G Ax a5) (H (F r4))) (c7 (N (F q6q)) (c8 gy vS (c5 (b7 uH (H (F vD))) (G M6 a5) (E (F r4))) (c7 (N (E q17)) (c8 gv vR (c5 (b7 uH (E (F vD))) (G Hg a5) (F (I r4))) (c7 (O (E q17)) (c8 gw vE (c5 (b7 uH (F (I vD))) (G Ey a5) (I (I r4))) (c7 (N (H q17)) (c8 gp uU (c5 (b7 uH (I (I vD))) (G Y7 a5) (H (I r4))) (c7 (N (I q17)) (c5 (b7 uH (E (H vD))) (G (a8 X0) (G (a8 G9) (G (a8 H4) (G (a8 w8) (G (a8 Fs) (G (a8 G7) (G (a8 H6) (G (a8 w7) (G (a8 Ag) (G (a8 Hp) (G (a8 N7) (G (a8 Z9) (G (a8 X1) a5))))))))))))) rY))))))))))))))))))))
lemma Fx:b8 yq 11:=c9 (Y (N (F zY)) (a8 Zy))
lemma Zz:U ks ds 6:=Y (O (I zY)) Gw
lemma aA:U ni ds 4:=Y (N (H zY)) A0
lemma aB:U jc ds 9:=j5 (c8 gr qt (c5 (b7 q1d (F (E vD))) (G (a7 (N (I xQ)) Zz) (G (a4 3831 (c9 (Y (N (I zY)) (a8 Au)))) (G (a7 (O (I vB)) (Y (O (H zY)) M1)) (G (a7 (O (I vB)) cR) a5)))) (H (E r4))) (c7 vU (c8 63 (N (E xR)) (c5 (b7 q1d (I (E vD))) (G (a7 wD Y1) (G (a4 3838 w9) (G (a7 xI Fa) (G (a4 3838 N6) (G (a7 wD aA) (G (a7 xI Fb) a5)))))) (E (E r4))) (c7 (N (E yZ)) (c8 gu (N (E zY)) (c5 (b7 q1d (H (E vD))) (G Dy a5) (F (F r5))) (c7 (O (F zZ)) (c8 gn qw (c5 (b7 q1d (E (E vD))) (G P0 a5) (I (F r5))) (c7 (O (E zY)) (c5 (b7 q1d (F (F vF))) (G Y1 (G Zz (G Fj (G I1 (G V4 (G Hc (G aA a5))))))) (H (F r5)))))))))))
lemma aC:U mz dw 9:=Y (N (F zZ)) aB
abbrev Mj:=l7 d5 ke Rx em
abbrev qW:=z5 d5 ke km gq jb
abbrev sV:List i5:=[⟨0,Nat.sub 0x14a5653 (g1 Mj),Mj⟩]
lemma rZ:sV.all (qW 14)=AB:=by decide +kernel
lemma aD:U ko ej 9:=Y (O (H zZ)) Fh
lemma aE:U aa2 dy 10:=Y (O (E zZ)) Zg
lemma sA:a6 L0 6493469952 53499723968 ib jb 0x1194a52 12 [] Ry ej=AB:=by decide +kernel
lemma Ah:U lv ec 9:=Y (N (E wQ)) Hh
lemma Fy:U ic dw 10:=e0 (b7 q6k (H (I vF))) (G aC a5) (E (I r5))
lemma sB:a6 ic kl kf gz jb 0x13a4e94 10 [4032,ie,gr,gu,gn] Se dy=AB:=by decide +kernel
lemma Fz:U ic dy 10:=j5 (c8 gn qz (c5 (b7 q6k (H (F vF))) (G Yl a5) (E (F r5))) (c7 xV (c8 gr q10 (c5 (b7 q6k (E (F vF))) (G (Y (O (E wQ)) Z7) a5) (F (I r5))) (c7 (O (F vB)) (c8 ie (O (E wN)) (c5 (b7 q6k (F (I vF))) (G aD a5) (I (I r5))) (c7 (O (E vN)) (c8 4032 (N (E wN)) (c5 (b7 q6k (I (I vF))) (G (a7 (O (H wQ)) Ah) a5) (H (I r5))) (c7 (N (F wR)) (c8 gu (O (H vA)) (k8 [4032,ie,gr,gn] (a7 q6m Fy)) (c7 (O (F wR)) (c5 (b7 q6k (E (I vF))) (G (a4 3967 H5) (G (a4 3967 A6) (G Ex (G Z6 (G U8 a5))))) sB)))))))))))
lemma Ai:U pp dy 9:=Y (O (I wR)) Fm
lemma Ga:U xk dy 9:=Y (N (I wR)) Ai
abbrev Mk:=l7 d5 ke Sf dy
abbrev qX:=z5 d5 ke km gq oo
abbrev sW:List i5:=[⟨0,Nat.sub 0x189ce74a5af49daf2 (g1 Mk),Mk⟩]
set_option maxHeartbeats 0 in
lemma sC:sW.all (qX 14)=AB:=by decide +kernel
lemma Gb:U iy ea 11:=Y (N (H wR)) L9
lemma aG:U pm er 7:=e0 (O (H zX)) (G (e0 (N (I zX)) (G (a4 2015 (c9 (Y (O (I qa)) (a8 Ef)))) a5) (E (H r5))) a5) (F (E r5))
lemma aH:U mi el 7:=Y (N (I qa)) aG
set_option maxHeartbeats 0 in
lemma sD:a6 ac8 wu 26849051328 nf 528 561 9 [] Sl el=AB:=by decide +kernel
lemma aI:b8 ad3 4:=c9 (Y (N (H qa)) (a8 Xt))
lemma aJ:b8 sd 4:=c9 (Y (O (E qa)) (a8 aI))
lemma O0:b8 uv 4:=c9 (Y (N (E qa)) (a8 aJ))
lemma O1:b8 mj 5:=n2 (O (E zX)) (G Eg a5) (H (E r5))
lemma D5:b8 mi 6:=c9 (Y (O (F uS)) (a8 W8))
lemma aK:U af1 dy 5:=Y (O (I uS)) Fi
lemma aL:U jo dx 8:=j5 (c8 gy xW (c5 (b7 q11 (I (E vF))) (G (a7 (N (F yJ)) D8) (G (a4 3551 w9) (G (a4 3551 O0) (G (a4 3551 O1) (G (a7 uC Dr) a5))))) (E (E r5))) (c7 (N (F uL)) (c8 gp wS (c5 (b7 q11 (H (E vF))) (G (a7 (N (F uS)) D8) (G (a4 3999 w9) (G (a4 3999 O0) (G (a4 3999 O1) (G (a4 3999 D5) (G aH a5)))))) (F (F r6))) (c7 (N (E uS)) (c8 gw q12 (c5 (b7 q11 (E (E vF))) (G (a7 (N (I uS)) D8) (G (a4 3935 w9) (G (a4 3935 O0) (G (a4 3935 O1) (G (a4 3935 D5) (G Ww (G (a7 uQ aK) a5))))))) (I (F r6))) (c7 (N (H uS)) (c5 (b7 q11 (F (F vG))) (G D8 (G (a4 4063 w9) (G (a4 4063 O0) (G (a4 4063 O1) (G (a4 4063 D5) a5))))) (H (F r6)))))))))
set_option maxHeartbeats 0 in
lemma sE:a6 jl wt vv gz js 0x5294ad632 10 [gp,gw,gv,gy,gm] Ss dx=AB:=by decide +kernel
lemma Gc:U jl dx 10:=j5 (c8 gm xX (k8 [] (a7 xY (Y (N (F qa)) Zi))) (c7 (N (F xA)) (c8 gy xW (k8 [gm] (a7 uC (e0 (b7 (F tL) (I (H vF))) (G L6 a5) (F (H r5))))) (c7 (N (E xO)) (c8 gw q12 (k8 [gy,gm] (a7 uQ (e0 (b7 (F tL) (H (H vF))) (G Ai a5) (I (H r5))))) (c7 (N (H uL)) (c8 gv q13 (c5 (b7 (F tL) (E (H vF))) (G N0 a5) (H (H r5))) (c7 (O (H uL)) (c8 gp wS (c5 (b7 (F tL) (F (E vF))) (G (e0 (N (H zX)) (G aH (G (Y (O (H qa)) aG) a5)) sD) a5) (I (E r5))) (c7 (O (I uL)) (c5 (b7 (F tL) (I (F vG))) (G (a4 4063 D4) (G aL (G D7 (G D8 (G (a4 4063 N6) (G (a4 4063 Y4) (G (a4 4063 O6) a5))))))) sE)))))))))))
lemma aM:U ja ea 10:=Y (N (E uL)) Gc
lemma aO:U ac7 dx 10:=Y (O (F xZ)) aM
lemma Aj:U lv ds 9:=Y (N (F xZ)) N3
lemma aP:U kx et 8:=Y (O (I xZ)) As
lemma Gd:U lv ea 9:=Y (N (I xZ)) Dk
lemma z9:b8 kx 7:=c9 (Y (O (H xZ)) (a8 Aw))
lemma Ak:b8 pl 8:=c9 (Y (N (H xZ)) (a8 Fw))
set_option maxHeartbeats 0 in
lemma sF:a6 iy uw tc gx jk 0x8d255aca94 10 [gp,gw,gv,gm,it] Sy dx=AB:=by decide +kernel
lemma aQ:U iy dx 10:=j5 (c8 gv q13 (k8 [] (a7 tW (e0 (b7 wP (H (F vG))) (G Aj a5) (E (F r6))))) (c7 (N (I wT)) (c8 gw q12 (k8 [gv] (a7 uQ Zq)) (c7 (O (I wT)) (c8 gm xX (c5 (b7 wP (E (F vG))) (G aP a5) (F (I r6))) (c7 (N (F wT)) (c8 gp wS (c5 (b7 wP (F (I vG))) (G (a7 (N (E wR)) Gd) a5) (I (I r6))) (c7 (O (F wT)) (c8 it (O (E xZ)) (c5 (b7 wP (I (I vG))) (G As a5) (H (I r6))) (c7 (N (E xZ)) (c5 (b7 wP (H (I vG))) (G (a4 4063 h7) (G (a4 4063 y3) (G (a4 4063 Aw) (G O8 (G cT (G (a4 4063 z9) (G (a4 4063 H3) (G (a4 4063 Ak) a5)))))))) sF)))))))))))
lemma aR:U iz dx 10:=Y (O (H wT)) aQ
lemma aS:U iq dx 11:=e0 (b7 uR (E (I vG))) (G (Y (N (H wT)) aR) a5) (E (I r6))
lemma aT:U uo ea 7:=Y (O (E wT)) Vv
lemma O2:b8 mz 8:=n2 (N (E zX)) (G H5 (G Av (G z9 (G Zv (G A6 (G (c9 (Y (N (E wT)) (a8 D5))) (G Fu a5))))))) (F (H r6))
lemma aU:U py ds 6:=e0 (O (F qb)) (G Yg a5) (I (H r6))
lemma aV:U py ea 6:=Y (O (F wF)) aU
lemma aW:b8 nh 5:=c9 (Y (N (F wF)) (a8 G9))
lemma aX:b8 ng 6:=n2 (N (F qb)) (G aW (G A6 a5)) (H (H r6))
lemma aY:U mj ec 6:=e0 (O (I qb)) (G (a4 4093 Eg) (G (a4 4093 Xs) (G (a4 4093 M2) a5))) (E (H r6))
lemma Ge:U mg ed 8:=Y (N (I wF)) (e0 (N (I qb)) (G L5 (G (a4 3583 s0) (G (a4 3583 D9) (G (a4 3583 W8) (G (a4 3583 M2) (G (Y (O (I wF)) aY) (G (a4 3583 aJ) a5))))))) (F (E r6)))
lemma aZ:U mh ed 6:=Y (O (H wF)) aY
set_option maxHeartbeats 0 in
lemma sG:a6 ic kl kf gz kd 0x271a4e748ca70 10 [] Tf fs=AB:=by decide +kernel
lemma bA:U xm ep 8:=e0 (O (H qb)) (G (a7 (O wK) V4) (G (a7 (O wK) Ep) (G (a7 (N wK) (Y (N (E wF)) I4)) (G (a7 (N wK) Ap) (G (a7 (N wK) W2) a5))))) (E (E r6))
lemma Gf:b8 zn 5:=c9 (Y (N (F qc)) (a8 Gz))
lemma Gg:b8 s6 5:=c9 (Y (O (I qc)) (a8 P1))
set_option maxHeartbeats 0 in
lemma sH:a6 ic kl kf gz jb 0x13a5232 10 [4032,ie,gr,gu,gn] Tm eb=AB:=by decide +kernel
lemma bB:U ic eb 10:=j5 (c8 4032 (N (I qd)) (k8 [] (a7 (N (E wL)) (e0 (b7 q6k (H (H vG))) (G Ah a5) (H (E r6))))) (c7 (O (H qd)) (c8 ie (N (F qd)) (c5 (b7 q6k (E (H vG))) (G (Y (O (F qc)) bA) a5) (F (F q0))) (c7 (O (I qd)) (c8 gr (N (E qc)) (c5 (b7 q6k (F (E vG))) (G Xw a5) (I (F q0))) (c7 (O (F qd)) (c8 gn (N (H qc)) (c5 (b7 q6k (I (E vG))) (G aP a5) (H (F q0))) (c7 (O (E qc)) (c8 gu (O (H qc)) (k8 [4032,ie,gr,gn] (a7 uG Fy)) (c7 (O (F wR)) (c5 (b7 q6k (H (E vG))) (G (a4 3071 z9) (G (a4 3071 H6) (G (a4 3071 Gf) (G (a4 3071 Gg) (G (Y (N (I qc)) O9) a5))))) sH)))))))))))
lemma bC:b8 zy 6:=c9 (Y (N (H qd)) (a8 W6))
lemma bD:b8 pm 6:=c9 (Y (O (E qd)) (a8 bC))
lemma bE:b8 uo 6:=c9 (Y (N (E qd)) (a8 bD))
lemma bF:U mg ds 8:=e0 (O (E qb)) (G Fn (G (a4 3839 Av) (G C2 (G Yz a5)))) (F (I q0))
set_option maxHeartbeats 0 in
lemma sI:a6 ic kl kf gz jt 0x138c273ad673 10 [gp,gw,gm] Tp ds=AB:=by decide +kernel
lemma bG:U po dx 4:=Y (O (F qe)) Xe
set_option maxHeartbeats 0 in
lemma sJ:a6 ic kl kf gz kd 0x271ac694a4ed1 10 [gu,gp,gw,gv,gm] Tq ed=AB:=by decide +kernel
lemma bH:b8 lv 8:=c9 (Y (N (H qe)) (a8 Fp))
lemma bI:U wk du 7:=Y (O (F wU)) Ze
set_option maxHeartbeats 0 in
lemma sK:a6 ic kl kf gz jk 0x95255ac693 10 [gp,gw,gv,gm] Tu du=AB:=by decide +kernel
lemma bJ:U ic du 10:=j5 (c8 gw (N (H wU)) (k8 [] (a7 (O (F wQ)) Fz)) (c7 (O (E wU)) (c8 gv (N (I wU)) (c5 (b7 q6k (I (F vH))) (G (a7 q6j Aj) a5) (I (I q0))) (c7 (O (H wU)) (c8 gm (O (I wU)) (k8 [gw,gv] (a7 (O (I qe)) bB)) (c7 (N (F wT)) (c8 gp (N (F wU)) (c5 (b7 q6k (H (F vH))) (G (Y (N (I qe)) Xr) a5) (H (I q0))) (c7 (O (F wT)) (c5 (b7 q6k (E (F vH))) (G (a4 4091 (c9 (Y (O (H qe)) (a8 Zm)))) (G (a4 4091 s1) (G (a4 4091 bH) (G (Y (O (E qe)) D7) (G (Y (N (E qe)) D7) (G bI (G (e0 (N (E qb)) a5 (E (I q0))) (G X4 a5)))))))) sK)))))))))
set_option maxHeartbeats 0 in
lemma sL:a6 ic kl kf gz js 0x46b5a5231 10 [ie,gr,gu,gp,gw,gv,gm] Tv dx=AB:=by decide +kernel
lemma O3:b8 ts 4:=c9 (Y (O (F vQ)) (a8 aI))
set_option maxHeartbeats 0 in
lemma sM:a6 ic kl kf gz kd 0x2b4a52b195294 10 [4032,ie,gr,gu,gn,gp,gw,gv,gm] Tx Z=AB:=by decide +kernel
lemma bK:b8 ic 10:=c9 (j5 (c8 gp uU (c8 gr (O (E wF)) (c5 (b7 q6k (F (H vG))) (G (a7 q14 Gd) (G (a7 q14 H9) (G (a7 q14 aT) (G (a4 4023 O2) (G (a4 4023 s1) (G (a7 q14 aV) (G (a4 4023 aX) (G (a4 4023 A6) (G (a7 q15 Ge) (G (a7 q15 aZ) a5)))))))))) sG) (c7 vU (c5 (b7 q6k (I (H vG))) (G Gd (G H9 (G aT (G (a4 4031 O2) (G (a4 4031 s1) (G aV (G (a4 4031 aX) a5))))))) (I (E r6))))) (c7 xS (c8 gm vT (k8 [gp] bB) (c7 (O (I vO)) (c8 gw vE (k8 [gp,gm] Fz) (c7 (O (F vO)) (c8 gv vR (c5 (b7 q6k (E (E vG))) (G (a4 3839 bE) (G aU (G C2 (G G5 (G Gw (G (e0 (N (H qb)) (G (a4 3839 y3) a5) (E (F q0))) (G Aj (G bF (G Fn a5))))))))) sI) (c7 (O (F qf)) (c8 gu vZ (k8 [gp,gw,gv,gm] Fy) (c7 (N (E vQ)) (c8 gr xD (c5 (b7 q6k (F (F vH))) (G (a4 4087 O2) (G (a4 4087 X1) (G (a4 4087 bE) (G (a4 4087 A6) (G (a4 4087 s1) (G (a4 4087 I3) (G (a4 4087 H6) (G (Y (N (F qe)) bG) (G Ge (G aZ a5)))))))))) sJ) (c7 (O (E vQ)) (c8 ie wE (k8 [gr,gu,gp,gw,gv,gm] bJ) (c7 (N (H vQ)) (c8 gn yA (c5 (b7 q6k (F (I vH))) (G (a4 4063 bH) (G (a4 4063 O2) (G (a4 4063 h7) (G (a4 4063 y3) (G D7 (G O8 (G (Y (N (E wU)) aL) a5))))))) sL) (c7 (O (H vQ)) (c8 4032 q16 (c5 (b7 q6k (I (I vH))) (G Ah a5) (F (H q0))) (c7 (O (I vQ)) (c5 (b7 q6k (H (I vH))) (G (a8 I3) (G (a8 A6) (G (a8 Gf) (G (a8 z9) (G (a8 H6) (G (a8 O0) (G (a8 y3) (G (a8 H3) (G (a8 aW) (G (a8 O3) a5)))))))))) sM))))))))))))))))))))
lemma Gh:U io dt 10:=e0 (b7 xF (E (I vH))) (G L6 (G X3 a5)) (I (H q0))
lemma bM:U ll el 8:=Y (O (I qf)) As
lemma Al:U io ea 10:=j5 (c8 gu (O (H wV)) (c5 (b7 xF (F (H vH))) (G (e0 (O (F qg)) (G V9 a5) (H (H q0))) a5) (E (H q0))) (c7 xN (c8 63 (O (I wV)) (c5 (b7 xF (I (H vH))) (G Ym a5) (F (E q0))) (c7 (N (I wV)) (c8 gr (O (E wF)) (c5 (b7 xF (H (H vH))) (G (a7 q15 L7) a5) (I (E q0))) (c7 (N (F wV)) (c8 4032 (N (E qf)) (c5 (b7 xF (E (H vH))) (G (Y (N (F qf)) Gu) a5) (H (E q0))) (c7 (O (F wV)) (c8 gn (N (H qf)) (c5 (b7 xF (F (E vH))) (G bM a5) (E (E q0))) (c7 (O (E qf)) (c5 (b7 xF (I (E vH))) (G (a4 4031 A4) (G (a4 4031 D3) (G (a4 4031 w7) (G (a4 4031 w8) (G G2 (G Zx (G H9 (G (a4 4031 (c9 (Y (N (I qf)) (a8 Ho)))) (G (a4 4031 (c9 (Y (O (H qf)) (a8 Fu)))) a5))))))))) (F (F q1)))))))))))))
set_option maxHeartbeats 0 in
lemma sN:a6 ad1 4448060672 27184595520 ji jb 0x139ce52 9 [] Uh et=AB:=by decide +kernel
lemma bN:b8 jc 8:=c9 (Y (O (E wV)) (a8 O2))
lemma bO:b8 ab8 6:=c9 (Y (N (E wV)) (a8 M3))
lemma Am:b8 nv 6:=c9 (Y (O (F qh)) (a8 bO))
set_option maxHeartbeats 0 in
lemma sO:a6 io pa ny gx jt 0x138d2b4a4676 10 [gp,gv,gy,gm] Uj dx=AB:=by decide +kernel
lemma bP:U io dx 10:=j5 (c8 gy xW (k8 [] (a7 uC Gh)) (c7 (N (F uL)) (c8 gp wS (k8 [gy] (a7 (N (E wR)) Al)) (c7 (N (E uS)) (c8 gv q13 (c5 (b7 xF (H (E vH))) (G P0 a5) (I (F q1))) (c7 (O (I qh)) (c8 gm xX (c5 (b7 xF (E (E vH))) (G (e0 (N (F qg)) (G (a7 (N (H wV)) D6) (G (a7 xY At) (G (a4 3039 C3) (G (a4 3039 Y4) (G (a4 3039 y3) a5))))) sN) a5) (H (F q1))) (c7 (N (F qh)) (c5 (b7 xF (F (F vI))) (G (a4 4063 W5) (G D6 (G (a4 4063 y5) (G (a4 4063 z8) (G (a4 4063 v0) (G Dz (G (a4 4063 w9) (G (a4 4063 bN) (G (a4 4063 Am) a5))))))))) sO)))))))))
lemma bQ:b8 jy 9:=c9 (j5 (c8 gw vE (c5 (b7 (O yB) (I (F vI))) (G Fg (G (Y (O (E qh)) (Y (N (H qh)) Zl)) a5)) (E (F q1))) (c7 (O (E wU)) (c8 gy vS (c5 (b7 (O yB) (H (F vI))) (G (a4 3583 w7) (G Dn a5)) (F (I q1))) (c7 (O (I qi)) (c8 gm vT (c5 (b7 (O yB) (E (F vI))) (G Ax a5) (I (I q1))) (c7 (N (F qi)) (c8 gp uU (k8 [gw,gy,gm] (q6s (by decide) ((Y (N (E qh)) Gc)))) (c7 (O (F qi)) (c5 (b7 (O yB) (F (I vI))) (G (a8 w7) (G (a8 D3) (G (a8 Am) a5))) (H (I q1))))))))))))
set_option maxHeartbeats 0 in
lemma sP:a6 jx ww vu gz jb 0x118ce91 10 [gp] Uq et=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma sQ:a6 jx ww vu gz jk 0x9d2b4a4e73 10 [gp,gv,gy,gm] Uv dx=AB:=by decide +kernel
lemma bS:U ox dt 7:=Y (N (F qj)) dE
lemma An:U ld dt 7:=Y (O (I qj)) bS
lemma Gi:U xq eb 9:=Y (O (F qk)) V6
lemma Gj:b8 wy 8:=c9 (Y (N (F qk)) (a8 Ak))
abbrev qT:=l7 je px Vd dx
abbrev qY:=z5 je px pk ib kc
abbrev Dg:=u7 ib kc ah9 11 [gp,gw,gy,gm,it] je qT
abbrev De:=Dg.flatMap (fun s=>o4 je ib kc 10 (AB,s))
abbrev Da:=F7 je px pk ib kc 10
set_option maxHeartbeats 0 in
lemma kD:(De.take 29).all (Da)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kE:(De.drop 29).all (Da)=AB:=by decide +kernel
lemma kZ:De.all (Da)=AB:=A5 kD kE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sR:Dg.all (qY 11)=AB:=Q4 je px pk ib kc 8 Dg (by decide +kernel) kZ
abbrev Ml:=l7 d5 ke Ve dx
abbrev qZ:=z5 d5 ke km gq jj
abbrev Dh:List i5:=[⟨0,Nat.sub yz (g1 Ml),Ml⟩]
abbrev G1:=Dh.flatMap (fun s=>o4 d5 gq jj 13 (AB,s))
abbrev T7:=F7 d5 ke km gq jj 13
abbrev Cs:=F7 d5 ke km gq jj 12
abbrev Cn:=(G1.take 1).flatMap (o4 d5 gq jj 12)
set_option maxHeartbeats 0 in
lemma hU:(Cn.take 10).all (Cs)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hV:(Cn.drop 10).all (Cs)=AB:=by decide +kernel
lemma iI:Cn.all (Cs)=AB:=A5 hU hV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kF:(G1.take 1).all (T7)=AB:=E2 d5 ke km gq jj 10 (G1.take 1) (by decide +kernel) iI
set_option maxHeartbeats 0 in
lemma kG:((G1.drop 1).take 12).all (T7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kH:(G1.drop 13).all (T7)=AB:=by decide +kernel
lemma lA:G1.all (T7)=AB:=A5 kF (p0 kG kH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sS:Dh.all (qZ 14)=AB:=Q4 d5 ke km gq jj 11 Dh (by decide +kernel) lA
lemma Gk:U mb du 7:=Y (O (I q1g)) N5
lemma Gl:U rd du 7:=Y (N (I q1g)) Gk
lemma bT:U xf du 8:=e0 (O (F y0)) (G Z0 (G (Y (H q1g) X5) (G X5 a5))) (I (I q2))
lemma bU:U aa7 du 8:=Y (O (E q1g)) bT
lemma Gm:b8 xd 8:=c9 (Y (O (I q1h)) (a8 Zo))
lemma bV:b8 mo 8:=c9 (Y (N (I q1h)) (a8 Gm))
lemma Gn:U wc ds 6:=e0 (O (I y0)) (G G5 (G C2 (G (a4 3839 Yr) a5))) (E (H q2))
lemma bW:U jq ds 8:=j5 (c8 gn qw (c5 (b7 (N (I tB)) (I (I vJ))) (G (a7 tW C2) (G (a7 tW G5) (G (a7 tW Gn) (G (a4 3807 N4) (G X7 a5))))) (F (E q2))) (c7 xV (c8 ie qu (c5 (b7 (N (I tB)) (H (I vJ))) (G (a7 q6j C2) (G (a7 q6j G5) (G (a7 q6j Gn) (G (a4 3835 N4) (G Es a5))))) (I (E q2))) (c7 (H q1h) (c5 (b7 (N (I tB)) (E (I vJ))) (G C2 (G G5 (G Gn (G (a4 3839 N4) a5)))) (H (E q2)))))))
set_option maxHeartbeats 0 in
lemma sT:a6 jd wp wl gx jn 0x231a4654 10 [63,4032,gr,gu,gn] Vq dy=AB:=by decide +kernel
lemma Lw:U la du 10:=Y (F q1i) (j5 (c8 gu (O (H vA)) (k8 [] (a7 q6m Fq)) (c7 xN (c8 63 (N (E xT)) (c5 (b7 yC (I (F vJ))) (G (a7 uZ Y6) a5) (E (I q2))) (c7 (N (I wV)) (c8 gr q10 (c5 (b7 yC (H (F vJ))) (G Zf a5) (F (H q2))) (c7 (N (F wV)) (c8 gn qz (c5 (b7 yC (E (F vJ))) (G Ew a5) (I (H q2))) (c7 (O (E zY)) (c8 4032 (N (E wN)) (c5 (b7 yC (F (I vJ))) (G (Y (N (E q1g)) bA) a5) (H (H q2))) (c7 (N (E q1h)) (c5 (b7 yC (F (H vJ))) (G Z6 (G Z5 (G (Y (F q1h) bF) (G aK (G (a4 3967 bV) (G (Y (O (E q1h)) bW) a5)))))) sT))))))))))))
lemma Lx:U ac4 du 5:=Y (N (I q1i)) Eo
lemma Ly:U te du 7:=Y (N (E q1i)) Y9
lemma Lz:U xy du 7:=Y (H wW) Y8
set_option maxHeartbeats 0 in
lemma kP:a6 ai5 153262113 545522248 nf kh 0x8d291 9 [] Ju fe=AB:=by decide +kernel
lemma L2:b8 yx 6:=c9 (Y (F q1j) (a8 Z8))
lemma Ma:b8 mb 6:=c9 (Y (O (I q1j)) (a8 L2))
lemma Dc:b8 s8 6:=c9 (Y (N (I q1j)) (a8 H2))
lemma Mb:b8 tv 8:=c9 (Y (O (E q1j)) (a8 (c9 (j5 (c8 ie wE (c5 (O (H y0)) (G (a4 4091 w8) (G (a4 4091 Ma) (G (a4 4091 H2) (G (a4 4091 Dc) (G (a4 4091 L2) (G Gk a5)))))) (H (F q3))) (c7 (H q1j) (c5 (O (N (H y0))) (G (a8 w8) (G (a8 Ma) (G (a8 H2) (G (a8 Dc) (G (a8 L2) a5))))) (E (F q3)))))))))
set_option maxHeartbeats 0 in
lemma kQ:a6 jv wv vk gx jk 0x9d29295272 10 [gp,gv,gy,it] Kc du=AB:=by decide +kernel
lemma Mc:U jq du 8:=Y (N (I q1k)) bW
lemma Dd:b8 zi 6:=c9 (Y (N (E q1k)) (a8 Z2))
abbrev Jr:=l7 d5 ke Kd du
abbrev kM:=z5 d5 ke km gq jj
abbrev lB:List i5:=[⟨0,Nat.sub zd (g1 Jr),Jr⟩]
set_option maxHeartbeats 0 in
lemma kR:lB.all (kM 14)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kS:a6 rz 4446016789 27179156040 gx jn 0x2508d294 10 [] Kg eb=AB:=by decide +kernel
lemma Md:U rz eb 10:=e0 (O (N (E y0))) (G (a4 3071 y3) (G (a4 3071 v0) (G (a4 3071 C3) (G (a4 3071 y5) (G (Y (O (H q18)) Fr) (G (Y (N (H q18)) Do) a5)))))) kS
set_option maxHeartbeats 0 in
lemma kT:a6 iu oj mx iv 0x842108421084210 0xb4a55ad6739d6b3 11 [63,4032,ie,gr,gu,gn,gp,gv,gy,gm] Kp Z=AB:=by decide +kernel
lemma T8:b8 ma 5:=c9 (Y (N (I q1l)) (a8 I2))
lemma T9:b8 vn 7:=c9 (Y (H q1l) (a8 D4))
set_option maxHeartbeats 0 in
lemma kU:a6 iq oz nz ia nm ak9 11 [63,4032,ie,gu,gn,gp,gw,gv,gy,gm] Kz Z=AB:=by decide +kernel
lemma Me:b8 iq 11:=c9 (j5 (c8 gn yA (k8 [] aS) (c7 xV (c8 63 xE (c5 (b7 uR (H (H vK))) (G M9 (G Y0 a5)) (H (F q4))) (c7 (F q19) (c8 4032 q16 (c5 (b7 uR (E (H vK))) (G Ah (G Yo a5)) (E (F q4))) (c7 (N (E q1m)) (c8 ie wE (k8 [63,4032,gn] (Y (O (I q1l)) (e0 (N (N (E y0))) (G M9 (G (Y (F q1l) M9) a5)) (F (I q4))))) (c7 (O (E q1m)) (c8 gu vZ (c5 (b7 uR (F (E vK))) (G Y2 (G Fr a5)) (I (I q4))) (c7 (H q1m) (c8 gp uU (c5 (b7 uR (I (E vK))) (G Y7 a5) (H (I q4))) (c7 (N (I q1m)) (c8 gw vE (c5 (b7 uR (H (E vK))) (G Ga a5) (E (I q4))) (c7 (O (I q1m)) (c8 gy vS (c5 (b7 uR (E (E vK))) (G Dk a5) (F (H q4))) (c7 (F q1m) (c8 gm vT (c5 (b7 uR (F (F vL))) (G Md a5) (I (H q4))) (c7 (N (E q1l)) (c8 gv vR (c5 (b7 uR (I (F vL))) (G Aj a5) (H (H q4))) (c7 (O (E q1l)) (c5 (b7 uR (H (F vL))) (G (a8 v0) (G (a8 Gf) (G (a8 T8) (G (a8 T9) (G (a8 Ft) (G (a8 Z4) (G (a8 y5) (G (a8 Z9) (G (a8 Gy) (G (a8 Fs) (G (a8 z9) (G (a8 z8) (G (a8 Fd) (G (a8 O3) (G (a8 M2) a5))))))))))))))) kU))))))))))))))))))))))
lemma Mf:b8 zt 11:=c9 (Y (O (I q19)) (a8 Me))
set_option maxHeartbeats 0 in
lemma kV:a6 iw oy nx ib lm 0x255ace739ca74aceb5 11 [63,gr,gu,gn,gp,gw,gv,gy,gm] Lj Z=AB:=by decide +kernel
lemma Mg:b8 iw 11:=c9 (j5 (c8 gm vT (c5 (b7 xG (E (F vL))) (G Ax (G V6 a5)) (E (H q4))) (c7 (N (F xA)) (c8 gv vR (c5 (b7 xG (F (I vL))) (G Hg (G Eu a5)) (F (E q4))) (c7 (N (I q1n)) (c8 gw vE (c5 (b7 xG (I (I vL))) (G Ga (G Ai a5)) (I (E q4))) (c7 (O (I q1n)) (c8 gp uU (c5 (b7 xG (H (I vL))) (G Al a5) (H (E q4))) (c7 (O (F wT)) (c8 gr xD (c5 (b7 xG (E (I vL))) (G L7 a5) (E (E q4))) (c7 (F q1n) (c8 gn yA (c5 (b7 xG (F (H vL))) (G (Y (N (I q19)) Al) a5) (O (F t7))) (c7 (N (E q19)) (c8 63 xE (c5 (b7 xG (I (H vL))) (G Y5 a5) (O (N (F t7)))) (c7 (O (E q19)) (c8 gu vZ (c5 (b7 xG (H (H vL))) (G (a4 4079 T8) (G (a4 4079 v0) (G (a4 4079 A4) (G (a4 4079 G9) (G (a4 4079 D5) (G (a4 4079 z9) (G (a4 4079 y5) (G (a4 4079 D4) (G (a4 4079 w8) (G (a4 4079 w7) (G (a4 4079 T9) (G (a4 4079 H5) (G (a4 4079 M5) (G (a4 4079 N9) (G Fq a5))))))))))))))) (N (N (F t7)))) (c7 (N (H q19)) (c8 gy vS (c5 (b7 xG (E (H vL))) (G (a4 3583 T8) (G (a4 3583 v0) (G (a4 3583 A4) (G (a4 3583 G9) (G (a4 3583 D5) (G (a4 3583 z9) (G (a4 3583 y5) (G (a4 3583 D4) (G (a4 3583 w8) (G (a4 3583 w7) (G (a4 3583 T9) (G (a4 3583 H5) (G (a4 3583 M5) (G (a4 3583 N9) (G Gh a5))))))))))))))) (F (I t7))) (c7 (O (H q19)) (c5 (b7 xG (F (E vL))) (G (a8 T8) (G (a8 v0) (G (a8 A4) (G (a8 G9) (G (a8 D5) (G (a8 z9) (G (a8 y5) (G (a8 D4) (G (a8 w8) (G (a8 w7) (G (a8 T9) (G (a8 H5) (G (a8 M5) (G (a8 N9) a5)))))))))))))) kV))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma kW:a6 ip oi my ir lm 0x294bde95ad6b594a53 11 [63,4032,ie,gr,gn,gp,gw,gv,gy,gm] Lu Z=AB:=by decide +kernel
lemma qF:b8 ip 11:=c9 (j5 (c8 gn yA (c5 (b7 wX (I (E vL))) (G aO a5) (I (I t7))) (c7 xV (c8 gr xD (k8 [gn] (Y (N (E q1n)) (e0 (b7 wX (H (E vL))) (G Ec (G Gi a5)) (H (I t7))))) (c7 (O (F vB)) (c8 63 xE (c5 (b7 wX (E (E vL))) (G X9 (G Ys a5)) (E (I t7))) (c7 (O (F zU)) (c8 4032 q16 (c5 (b7 wX (O (F z6))) (G Fl (G Hh a5)) (O (H t7))) (c7 (N (E xC)) (c8 ie wE (c5 (b7 wX (N (F z6))) (G Zs a5) (O (N (H t7)))) (c7 (O (E xC)) (c8 gp uU (c5 (b7 wX (O (I z6))) (G aM a5) (N (N (H t7)))) (c7 (O (I q1o)) (c8 gw vE (c5 (b7 wX (N (I z6))) (G Ai a5) (F (E t7))) (c7 (F q1o) (c8 gv vR (c5 (b7 wX (O (H z6))) (G N3 a5) (I (E t7))) (c7 (N (E q1p)) (c8 gm vT (c5 (b7 wX (N (H z6))) (G Gi a5) (H (E t7))) (c7 (O (E q1p)) (c8 gy vS (c5 (b7 wX (O (E z6))) (G W4 a5) (E (E t7))) (c7 (H q1p) (c5 (b7 wX (O (N (E z6)))) (G (a8 G7) (G (a8 Fp) (G (a8 (c9 (Y (F q1p) (a8 Gm)))) (G (a8 N7) (G (a8 N6) (G (a8 H3) (G (a8 w9) (G (a8 I3) (G (a8 Hp) (G (a8 (c9 (Y (O (I q1p)) (a8 Z8)))) (G (a8 M2) (G (a8 (c9 (Y (N (I q1p)) (a8 X1)))) (G (a8 Ft) (G (a8 Z4) a5)))))))))))))) kW))))))))))))))))))))))
lemma Mh:b8 lk 6:=c9 (Y (N (H q1a)) (a8 L2))
def Cz:List J:=[⟨63,0x3fffffffffffffff0000000000000000003ffff,0x400800002008000080080000040010010040200400000000000000000008000400200000004251,0x3fffffffffffffff0000000000000000003bdae,0x4008000020080000800800000400100100402007fffffffffffffff0000800040020000003bdae,0x400800002008000080080000040010010040200400000000000000000008000400200000000000,ua,0,ua,0x84210002108001080000042108420004210800108021084200042108420⟩,⟨4032,0xfffffffc00000000000000000000000000000ffffc0000,0x380300600c0300c0300700180380060060000000001c03801c003003002108208204111c39c0022,0xfffffffc00000000000000000000000000000e3c600000,0x380300600c0300c030070018038006006fffffffc01c03801c00300300210820820411e3c600022,0x380300600c0300c0300700180380060060000000001c03801c00300300210820820411000000022,sr,0,sr,0x200842108421004210802100420084010842108401084010842108421⟩,⟨0x3f000,0x7fffffffffffffff000000000000000000000000000000001ffff000000000,0x4004008010040100400000000000000000080000802000002000400400000000002862004000400,0x7fffffffffffffff000000000000000000000000000000001d79d000000000,0x400400801004010047fffffffffffffff008000080200000200040040000000001d79d004000400,0x4004008010040100400000000000000000080000802000002000400400000000000000004000400,su,0,su,0x80000842108000080210842108021004210042100421000000042100421⟩,⟨0xfc0000,0x7ffff8000000000000000000000000000000000000000000001ffe0000000000000,0x380780f01e0380000003801e01c00780380701c0701c01c01c00780380400004f3c4084208208884,0x7ffff80000000000000000000000000000000000000000000010c20000000000000,0x380780f01e0387ffff83801e01c00780380701c0701c01c01c007803804000050c24084208208884,0x380780f01e0380000003801e01c00780380701c0701c01c01c007803804000040004084208208884,sx,0,sx,0x84000842008421080200040008000080010842108021084200042008421⟩,⟨0x3f000000,0x7fffffff80000000000000000000000000000000000000000000001fffe0000000000000000,0xc0380000000000e0380c00e006003801c0180601806006006003801c0080e7380008100410411100,0x7fffffff8000000000000000000000000000000000000000000000118c60000000000000000,0xc03807fffffff8e0380c00e006003801c0180601806006006003801c008118c60008100410411100,0xc0380000000000e0380c00e006003801c0180601806006006003801c008000000008100410411100,sp,0,sp,0x10800100021004210042100421000200842000420084210842108021⟩,⟨0xfc0000000,0xfffff8000000000000000000000000000000000000000000000000000ffe00000000000000000000,0x701e01c0703c07007007803c00e00e0381e03803807803c00e00f3d00410011008820022008,0xfffff80000000000000000000000000000000000000000000000000000c200000000000000000000,0xffffff01e01c0703c07007007803c00e00e0381e03803807803c00e000c300410011008820022008,0x701e01c0703c07007007803c00e00e0381e03803807803c00e0000100410011008820022008,ub,0,ub,0x84210040000420084010800000421080210800008420000210800108421⟩,⟨0x41041041,0x1ff800000000000000000fff00000000000000000000fff000007e000000f00000000f,0x88091122240010441109102884840a000210842108448488444090001040046104000d04084000e,0x1ff800000000000000000fff00000000000000000000fff00000380000002000000001,0x8809112225ff90441109102884840afff21084210844848844409fff10400381040002040840001,0x88091122240010441109102884840a0002108421084484884440900010400001040000040840000,sq,0,sq,0x200800008021004200040000401000010842000421084210042108021⟩,⟨0x82082082,0x3ff801ffe00003ff8000000003fff00000000000000000003fff00003e078003e0030000000030,0x1000004000010080000200100100000020000000000801000800000100200800020010081080020,0x3ff801ffe00003ff8000000003fff00000000000000000003fff00003c070003c0020000000010,0x13ff805ffe0100bff8020010013fff0020000000000801000bfff00103c070003c0020081080010,0x1000004000010080000200100100000020000000000801000800000100000000000000081080000,ss,0,ss,0x4200842108421004010802108020084010840108400000010842108401⟩,⟨0x104104104,0xffc0000000000000000000007ffc00000000001ffc000007ffc000000fc0000000001c00007c01c0,0x90020040080200805002400000900480a0280002802800000900480c021082080180000600180,0xffc0000000000000000000007ffc00000000001ffc000007ffc000000f00000000000400001c0040,0xffc9002004008020080500247ffc0900480a029ffc280287ffc090048f00210820800400001c0040,0x90020040080200805002400000900480a02800028028000009004800021082080000000000000,sy,0,sy,0x84010042000420004200842000421000010840008020080210840108421⟩,⟨0x208208208,0x7fe000007fc000007ff800000000000000000000000000000000001f801fc01e00000000000,0x240280040a4280082a0480010248052054050240501102101080220220918010c01600102104251,0x7fe000007fc000007ff800000000000000000000000000000000000e000f000800000000000,0x2402ffe40a42ffc82a04fff902480520540502405011021010802202208e000f000800102104251,0x240280040a4280082a0480010248052054050240501102101080220220800000000000102104251,tz,0,tz,0x84210002000421080210042108420084210802108021084200842108420⟩,⟨0x410410410,0x3fe000003ff80000000000000000000000003f803e00,0x5412424889094251144a02482281120490948008aa5200022a11244944104210410286203c003c00,0x3fe000003ff800000000000000000000000003800200,0x5412424889094251144a0248228112049094bfe8aa523ffa2a112449441042104102862003800200,0x5412424889094251144a02482281120490948008aa5200022a112449441042104102862000000000,so,0,so,0x802108401084210802008421004210842100401004000042100421⟩,⟨0x820820820,0x7ff8000000000000ffc00003ffc0000000000000000000001e000fc003c000,0xa024048110120482200004904502240920002511400025045022409208208420821c000e00038000,0x7ff8000000000000ffc00003ffc000000000000000000000020001c0004000,0xa024048110120482207ffc904502240920ffe51143ffe504502240920820842082020001c0004000,0xa0240481101204822000049045022409200025114000250450224092082084208200000000000000,ud,0,ud,0x84210840100000080010800108020080200002108400000010802008400⟩]
set_option maxHeartbeats 0 in
lemma jY:Cz=l7 d5 ke Lv (B 4095):=by decide +kernel
abbrev kN:=z5 d5 ke km gq ig
abbrev Db:List i5:=[⟨0,Nat.sub sk (g1 Cz),Cz⟩]
abbrev m3:=Db.flatMap (fun s=>o4 d5 gq ig 13 (AB,s))
abbrev o9:=F7 d5 ke km gq ig 13
abbrev u6:=F7 d5 ke km gq ig 12
abbrev Ch:=(m3.take 1).flatMap (o4 d5 gq ig 12)
set_option maxHeartbeats 0 in
lemma gL:(Ch.take 31).all (u6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gM:(Ch.drop 31).all (u6)=AB:=by decide +kernel
lemma hH:Ch.all (u6)=AB:=A5 gL gM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:(m3.take 1).all (o9)=AB:=E2 d5 ke km gq ig 10 (m3.take 1) (by decide +kernel) hH
set_option maxHeartbeats 0 in
lemma jM:((m3.drop 1).take 1).all (o9)=AB:=by decide +kernel
abbrev T0:=((m3.drop 2).take 1).flatMap (o4 d5 gq ig 12)
set_option maxHeartbeats 0 in
lemma gO:(T0.take 11).all (u6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gP:((T0.drop 11).take 15).all (u6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gQ:(T0.drop 26).all (u6)=AB:=by decide +kernel
lemma hJ:T0.all (u6)=AB:=A5 gO (p0 gP gQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:((m3.drop 2).take 1).all (o9)=AB:=E2 d5 ke km gq ig 10 ((m3.drop 2).take 1) (by decide +kernel) hJ
set_option maxHeartbeats 0 in
lemma jO:((m3.drop 3).take 5).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jP:((m3.drop 8).take 5).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jQ:((m3.drop 13).take 1).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jR:((m3.drop 14).take 2).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jS:((m3.drop 16).take 2).all (o9)=AB:=by decide +kernel
abbrev Ci:=((m3.drop 18).take 1).flatMap (o4 d5 gq ig 12)
set_option maxHeartbeats 0 in
lemma gR:(Ci.take 11).all (u6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:(Ci.drop 11).all (u6)=AB:=by decide +kernel
lemma hQ:Ci.all (u6)=AB:=A5 gR gS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jT:((m3.drop 18).take 1).all (o9)=AB:=E2 d5 ke km gq ig 10 ((m3.drop 18).take 1) (by decide +kernel) hQ
set_option maxHeartbeats 0 in
lemma jU:((m3.drop 19).take 5).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iX:((m3.drop 24).take 1).all (o9)=AB:=by decide +kernel
abbrev Ce:=((m3.drop 25).take 1).flatMap (o4 d5 gq ig 12)
set_option maxHeartbeats 0 in
lemma gG:(Ce.take 24).all (u6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gH:(Ce.drop 24).all (u6)=AB:=by decide +kernel
lemma gN:Ce.all (u6)=AB:=A5 gG gH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:((m3.drop 25).take 1).all (o9)=AB:=E2 d5 ke km gq ig 10 ((m3.drop 25).take 1) (by decide +kernel) gN
set_option maxHeartbeats 0 in
lemma iZ:((m3.drop 26).take 5).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jA:((m3.drop 31).take 5).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jB:((m3.drop 36).take 2).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jC:((m3.drop 38).take 1).all (o9)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jD:(m3.drop 39).all (o9)=AB:=by decide +kernel
lemma kJ:m3.all (o9)=AB:=A5 jL (p0 jM (p0 jN (p0 jO (p0 jP (p0 jQ (p0 jR (p0 jS (p0 jT (p0 jU (p0 iX (p0 iY (p0 iZ (p0 jA (p0 jB (p0 jC jD)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kX:Db.all (kN 14)=AB:=Q4 d5 ke km gq ig 11 Db (by decide +kernel) kJ
lemma qL:a3 d5 (B 4095) 14 (B 4095):=dN jY (b7 wB (N (N (E z6)))) (G (a4 4095 bK) (G (a4 4095 (c9 (j5 (c8 gp uU (c5 (b7 uJ (E (E vJ))) (G Al (G Y7 a5)) (F (H q3))) (c7 xS (c8 gv vR (c5 (b7 uJ (F (F vK))) (G Yx (G aB a5)) (I (H q3))) (c7 (O (H q6n)) (c8 gm vT (c5 (b7 uJ (I (F vK))) (G Ec (G Md a5)) (H (H q3))) (c7 (N (E q1q)) (c8 gu vZ (c5 (b7 uJ (H (F vK))) (G Zr a5) (E (H q3))) (c7 (O (E q1q)) (c8 gr xD (c5 (b7 uJ (E (F vK))) (G L7 a5) (F (E q3))) (c7 (H q1q) (c8 gn yA (c5 (b7 uJ (F (I vK))) (G bP a5) (I (E q3))) (c7 (N (I q1q)) (c8 63 xE (c5 (b7 uJ (I (I vK))) (G N1 a5) (H (E q3))) (c7 (O (I q1q)) (c8 ie wE (c5 (b7 uJ (H (I vK))) (G Fm a5) (E (E q3))) (c7 (F q1q) (c8 4032 q16 (c5 (b7 uJ (E (I vK))) (G Fl a5) (F (F q4))) (c7 (N (E q18)) (c8 gy vS (c5 (b7 uJ (F (H vK))) (G (a4 3583 A4) (G (a4 3583 w7) (G (a4 3583 w8) (G (a4 3583 G7) (G (a4 3583 y5) (G (a4 3583 Ag) (G (a4 3583 N6) (G (a4 3583 w9) (G (a4 3583 Gz) (G (a4 3583 C1) (G (a4 3583 Gg) (G (a4 3583 H4) (G Gh a5))))))))))))) (I (F q4))) (c7 (O (E q18)) (c5 (b7 uJ (I (H vK))) (G (a8 A4) (G (a8 Gg) (G (a8 w9) (G (a8 w8) (G (a8 G7) (G (a8 w7) (G (a8 X0) (G (a8 C1) (G (a8 z8) (G (a8 Fs) (G (a8 Ag) (G (a8 O3) a5)))))))))))) kT)))))))))))))))))))))))) (G (a4 4095 Mf) (G (a4 4095 (c9 (Y (H q1n) (a8 Mg)))) (G (a4 4095 Me) (G (a4 4095 Fx) (G (a4 4095 Zy) (G (a4 4095 dD) (G (a4 4095 Aw) (G (a4 4095 A4) (G (a4 4095 w7) (G (a4 4095 w8) (G (a4 4095 G7) (G (a4 4095 Mb) (G (a4 4095 Ak) (G (a4 4095 Gm) (G (a4 4095 (c9 (Y (O (E q1n)) (a8 N7)))) (G (a4 4095 Fv) (G (a4 4095 H6) (G (a4 4095 Mg) (G (a4 4095 qF) (G (a4 4095 W6) (G (a4 4095 D9) (G (a4 4095 P2) (G (a4 4095 O3) (G (a4 4095 (c9 (Y (N (I q1o)) (a8 Mf)))) (G (a4 4095 y5) (G (a4 4095 (c9 (Y (H q1o) (a8 Zt)))) (G (a4 4095 Dd) (G (a4 4095 Z9) (G (a4 4095 H2) (G (a4 4095 N4) (G (a4 4095 Gj) (G (a4 4095 Ag) (G (a4 4095 z9) (G (a4 4095 W7) (G (a4 4095 (c9 (Y (O (E q1o)) (a8 bV)))) (G (a4 4095 N9) (G (a4 4095 D4) (G (a4 4095 (c9 (Y (N (E q1o)) (a8 L2)))) (G (a4 4095 (c9 (Y (F q1a) (a8 Dd)))) (G (a4 4095 N7) (G (a4 4095 Yy) (G (a4 4095 Fw) (G (a4 4095 P6) (G (a4 4095 (c9 (Y (O (H q1a)) (a8 (c9 (Y (N (I q1a)) (a8 (c9 (Y (O (I q1a)) (a8 O1)))))))))) (G (a4 4095 (c9 (Y (O (E q1a)) (a8 Mh)))) (G (a4 4095 (c9 (Y (N (E q1a)) (a8 Mh)))) a5)))))))))))))))))))))))))))))))))))))))))))))))) kX
abbrev iO:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:d9 d5 g8 km gq 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:(u7 gq 0 0 14 [] d5 (l7 d5 g8 [] Z)).all (fun s=>iO.any (fun m=>s.ws.map J.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:b8 d5 14:=gK iS i0 gI (G (i3 i0 i4 (N (H qo)) Dq) (G (i3 i0 i4 (N (H vW)) Wp) (G (i3 i0 i4 (O (F wI)) (e0 (N (E yR)) (G (e0 (O (E yR)) (G (a7 (O uT) Wq) (G (a7 (O uT) Ws) (G (a7 (N uT) (Y (N (F yT)) G3)) (G (a7 (O uT) cW) (G (a7 (O uT) Wu) (G (a7 (O uT) (Y (N (F q1c)) Wv)) (G (a7 (N uT) (Y (O (I q1c)) Wu)) (G z7 (G (a7 (N uT) (Y (O (H q1c)) Hf)) (G (a7 (N uT) (Y (N (H q1c)) cP)) a5)))))))))) rG) a5) (E (I q6)))) (G (i3 i0 i4 (N (E wI)) (e0 (O (I yU)) (G L8 (G V7 (G Wx a5))) (H (H q6)))) (G (i3 i0 i4 (N (I ql)) Xg) (G (i3 i0 i4 (N (E uW)) Xk) (G (i3 i0 i4 (N (F uM)) L9) (G (i3 i0 i4 (N (I uM)) (a7 xY Xl)) (G (i3 i0 i4 (O (I xA)) (a7 uG G6)) (G (i3 i0 i4 (N (I wL)) (e0 (b7 uH (F (I uX))) (G (a4 3063 Au) (G (a4 3063 cZ) (G (a7 (N (F wL)) cV) (G (a7 (N (F wL)) Ec) (G Xw (G (a7 (N (F wL)) At) (G (Y (O (I zC)) z7) (G (a4 3063 Ei) (G (e0 (O (F zF)) (G (e0 (N (E yY)) (G (a4 3063 X1) (G (a4 3063 Eh) (G (a4 3063 Au) a5))) (E (E q7))) a5) (F (F q8))) (G (Y (N (E zC)) Xv) (G (a7 (O (I wL)) (Y (O (F wL)) M0)) a5))))))))))) (I (F q8)))) (G (i3 i0 i4 (O (H wL)) Wo) (G (i3 i0 i4 (O (E wL)) (a7 (N (E wL)) M4)) (G (i3 i0 i4 (O (F zD)) Xj) (G (i3 i0 i4 (N (F zD)) Xl) (G (i3 i0 i4 (N (I zD)) (Y (O (I zD)) Dq)) (G (i3 i0 i4 (O (H zD)) (a7 qq G6)) (G (i3 i0 i4 (O (E zD)) (a7 (N (E zD)) X2)) (G (i3 i0 i4 (N (F zE)) (a7 qs Ej)) (G (i3 i0 i4 (O (I zE)) (a7 (N (F wZ)) Ej)) (G (i3 i0 i4 (N (I zE)) Wn) (G (dT (b7 wB (H (H uX))) (G M6 (G L6 (G V0 (G X3 (G W9 (G Aq (G (Y (O (F zH)) W4) (G (Y (N (F zH)) M6) (G (Y (O (H zH)) (Y (N (I zH)) (Y (O (I zH)) Dp))) (G Ej a5)))))))))) q6h) (G (i3 i0 i4 (O (E zH)) (a7 tW En)) (G (i3 i0 i4 (N (F xQ)) Ya) (G (i3 i0 i4 (O (I xQ)) (a7 (N (I xQ)) En)) (G (i3 i0 i4 (O (H xB)) (e0 (N (F zI)) (G Yb (G (Y (N (H xQ)) V7) (G (Y (O (E xQ)) L8) (G Yf (G (a7 q6j X6) (G (a7 q6j M8) (G (a7 q6j Yg) (G (a7 q6j Ep) (G (a7 q6j C2) a5))))))))) (I (E q8)))) (G (i3 i0 i4 (N (H xB)) (a7 (O (E xB)) M4)) (G (i3 i0 i4 (N (H vO)) (a7 xI Fe)) (G (i3 i0 i4 (O (E vO)) En) (G (E1 (b7 wB (E (H vC))) (G (a7 uQ H1) (G (a7 uQ Zg) (G (a7 uQ Zh) (G (a7 uQ Zp) a5)))) rX) (G (E1 (b7 wB (I (F vF))) (G (a7 q6m Fq) (G (a4 3951 Fx) (G Y3 (G (a7 q6m aC) (G (a7 qx H1) a5))))) rZ) (G (i3 i0 i4 (O (I zZ)) (a7 (N (I zZ)) X2)) (G (i3 i0 i4 (O (I wQ)) (e0 (O (I zX)) (G (a7 (O (F wQ)) H1) (G (a7 (O (F wQ)) Ev) (G aD (G (Y (N (H zZ)) Fh) (G (a7 (N (F wQ)) (Y (N (E zZ)) aE)) a5))))) sA)) (G (i3 i0 i4 (N (I wQ)) (a7 (O (H wQ)) M4)) (G (i3 i0 i4 (N (H wQ)) (a7 uZ Fe)) (G (E1 (b7 wB (F (H vF))) (G (a4 3967 Fx) (G Ex (G Z5 (G Fz (G Ga (G (Y (O (H wR)) Hn) (G Za (G H1 (G Ev (G aE (G Zp (G Zh (G Z6 a5))))))))))))) sC) (G (i3 i0 i4 (O (E wR)) (a7 (N (E wR)) Gb)) (G (i3 i0 i4 (O (F wA)) (a7 xP G6)) (G (i3 i0 i4 (N (F wA)) (a7 q15 X2)) (G (i3 i0 i4 (N (I wA)) (a7 (O (H wA)) Gb)) (G (i3 i0 i4 (N (H wA)) (a7 (O (E wA)) M4)) (G (i3 i0 i4 (N (E wA)) Yn) (G (i3 i0 i4 (O (F qa)) Gb) (G (E1 (b7 wB (F (F vJ))) (G aO (G aS (G D6 (G (a4 4063 bK) (G bP (G aR (G (Y (N (I qh)) aQ) (G (Y (O (H qh)) Gc) (G (a4 4063 bQ) (G (j5 (c8 gp wS (c5 (b7 (N yB) (I (I vI))) (G bM a5) (E (I q1))) (c7 xS (c8 gm xX (c5 (b7 (N yB) (H (I vI))) (G (a4 3039 bN) (G (a4 3039 v0) (G (a4 3039 Am) (G (a7 (N (H wV)) (e0 (O (I qg)) (G D6 a5) (F (H q1)))) (G (a7 xY (Y (N (I qi)) Ge)) a5))))) sP) (c7 (O (I vO)) (c8 gy xW (k8 [gp,gm] (a7 uC (e0 (b7 (N yB) (E (I vI))) (G X3 (G (Y (O (H qi)) N1) a5)) (I (H q1))))) (c7 (O (F qj)) (c8 gv q13 (c5 (b7 (N yB) (F (H vI))) (G P0 a5) (H (H q1))) (c7 (N (E qi)) (c5 (b7 (N yB) (I (H vI))) (G D6 (G (a4 4063 M3) (G (a4 4063 (n2 (N (I qg)) (G v0 (G X0 a5)) (E (H q1)))) (G (a4 4063 w9) (G (a4 4063 z8) (G (Y (N (H qi)) Xf) (G (a4 4063 (c9 (Y (O (E qi)) (a8 (n2 (O (H qg)) (G O3 a5) (F (E q1))))))) (G (a4 4063 Am) a5)))))))) sQ)))))))))) (G (j5 (c8 it (O (E xZ)) (k8 [] (a7 vV (e0 (b7 q1r (H (H vI))) (G (Y (O (E qj)) (e0 (N (H qg)) (G bS (G (Y (N (I qj)) An) (G (Y (O (H qj)) An) (G (Y (N (H qj)) L6) a5)))) (I (E q1)))) a5) (H (E q1))))) (c7 (O (I xH)) (c8 gp wS (c5 (b7 q1r (E (H vI))) (G (Y (N (E qj)) Dl) a5) (E (E q1))) (c7 (N (F xH)) (c8 gm xX (k8 [gp,it] (a7 xY (e0 (b7 q1r (F (E vI))) (G Gi (G V6 a5)) (F (F q2))))) (c7 (O (F xH)) (c8 gw q12 (c5 (b7 q1r (I (E vI))) (G Z7 a5) (I (F q2))) (c7 (N (E qk)) (c8 gy xW (c5 (b7 q1r (H (E vI))) (G Dl a5) (H (F q2))) (c7 (O (E qk)) (c5 (b7 q1r (E (E vI))) (G (a4 4063 H3) (G (a4 4063 h7) (G (a4 4063 P2) (G bG (G (e0 (O (E qg)) (G (a4 4063 Ee) (G (a4 4063 G8) (G (a4 4063 Ed) a5))) (E (F q2))) (G (a4 4063 bD) (G (a4 4063 Gj) (G (a4 4063 Ak) (G (a4 4063 (c9 (Y (O (I qk)) (a8 Gj)))) (G (a4 4063 (c9 (Y (N (I qk)) (a8 W7)))) (G (a4 4063 Ee) (G (a4 4063 G8) (G (a4 4063 Ed) (G (a4 4063 (c9 (Y (O (H qk)) (a8 W5)))) (G (a4 4063 Zw) (G (a4 4063 bC) (G (a4 4063 (c9 (Y (N (H qk)) (a8 G8)))) a5))))))))))))))))) sR)))))))))))) (G (a4 4063 (c9 (Y (N (I xH)) (a8 bQ)))) (G (a4 4063 y5) (G (a4 4063 bO) (G (a4 4063 M3) (G (a4 4063 Fv) (G (a4 4063 W8) (G (a4 4063 W6) (G (a4 4063 W7) (G (a4 4063 P2) (G (a4 4063 w9) (G (a4 4063 h7) (G (a4 4063 C3) (G Dz a5)))))))))))))))))))))))) sS) (G (i3 i0 i4 (O (H xH)) G6) (G (i3 i0 i4 (N (H xH)) X2) (G (E1 (b7 wB (H (E vJ))) (G Zj (G (Y (O (E xH)) Ey) (G (Y (F q1g) (e0 (N (E qg)) (G (Y (N (E xH)) X9) a5) (F (I q2)))) (G bJ (G (e0 (N (F y0)) (G Yv (G Gk (G N5 (G Z0 (G Gl (G Yw (G bU (G bT a5)))))))) (H (I q2))) (G Lw (G (Y (O (I q1i)) Lw) (G (j5 (c8 it (F q1k) (c5 (b7 yD (I (H vJ))) (G (a7 (F wW) Y9) (G (a7 (F wW) Eo) (G (a7 (F wW) bU) (G (a7 (F wW) Lx) (G G4 (G (Y (H q1i) G4) (G (Y (O (E q1i)) Ek) (G (e0 (O (N (I y0))) (G (a7 (F wW) Ly) a5) (E (E q2))) a5)))))))) (F (F q3))) (c7 (O (I xH)) (c8 gp (N (F wU)) (c5 (b7 yD (H (H vJ))) (G (Y (N (E wW)) (e0 (N (N (I y0))) (G (a7 (O (E wW)) Gl) (G (a7 (O (H wA)) (Y (O (I wW)) G3)) (G (a7 (O (H wA)) (Y (N (I wW)) Hk)) (G (a7 (O (E wW)) Lz) a5)))) kP)) a5) (I (F q3))) (c7 (N (F xH)) (c8 gy (O (E q1s)) (k8 [gp,it] (a7 qs (e0 (b7 yD (E (H vJ))) (G (a4 3583 Mb) (G Vt (G (Y (N (E q1j)) U9) (G (Y (F q1s) Ez) (G (Y (O (I q1s)) An) (G An (G (Y (N (I q1s)) X3) a5))))))) (F (I q3))))) (c7 (N (E q1s)) (c8 gv (N (I wU)) (c5 (b7 yD (F (E vJ))) (G Yb a5) (I (I q3))) (c7 (H q1s) (c5 (b7 yD (I (E vJ))) (G Y9 (G (a4 4091 H2) (G Lx (G Ly (G N5 (G Yd (G (e0 (O (E y0)) (G (e0 (N (N (H y0))) a5 (H (I q3))) a5) (E (I q3))) (G (a4 4091 Fc) a5)))))))) kQ)))))))))) (G bI (G N5 (G (Y (O (I q1k)) Zb) (G Y8 (G (a4 4091 Dc) (G (a4 4091 M3) (G (a4 4091 Fc) (G (a4 4091 H3) (G Gl (G (Y (H q1k) Mc) (G (Y (O (E q1k)) X4) (G Lz (G Mc (G (a4 4091 Dd) (G (a4 4091 s0) (G (Y (F q18) Xh) a5)))))))))))))))))))))))) kR) (G (i3 i0 i4 (O (I q18)) M4) (G (i3 i0 i4 (N (I q18)) Fe) (G qL a5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ct g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6629817655:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k5 d5 (Go d5) (g9 z4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp iU i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g9 z4 i=0
      . exact Or.inl hx0
      . by_cases hx1:g9 z4 i=d5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (gY Jn (Nat.le_of_not_lt h))
 have hfin:g9 (K7 C.gates z4) C.output=g8:=by
  rw [← iT,g9,hY,List.map_map]
  congr 1;unfold z4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J7 (nu2:=1) (hZ C.gates hF J0.1 J0.2.1 12 z4 (Go d5) Jn jZ hinv C.output hfin) hs (by rw [dM];exact hN)
 rw [← J0.2.2] at hb
 exact gU hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem kO (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6629817655:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124809__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cv:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,1]⟩,⟨.or,[5,10]⟩,⟨.or,[7,12]⟩,⟨.or,[6,7]⟩,⟨.or,[12,13]⟩,⟨.and,[8,16]⟩,⟨.or,[1,4]⟩,⟨.and,[15,18]⟩,⟨.or,[2,9]⟩,⟨.or,[19,20]⟩,⟨.or,[17,21]⟩,⟨.or,[14,22]⟩,⟨.and,[16,21]⟩,⟨.not,[24]⟩,⟨.and,[23,25]⟩],26⟩
theorem kL:PEqualNP.MetaComplexity.FanInTwo Cv:=by
 intro g hg
 simp only [Cv,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124809__k15_aux
open PEqualNP.Outside.V_meta_124809__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124809__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6629817655 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6629817655 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cv, kL, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => kO C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
