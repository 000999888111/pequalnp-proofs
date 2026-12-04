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
namespace PEqualNP.Outside.V_meta_124977__k15_aux
open Bool renaming rec → AA, true → AB, false → AC, and_left_comm → BA, and_assoc → BC, and_self → BJ, toNat_true → BK, or_true → BW
open Nat renaming rec → AD, zero_lt_succ → AF, testBit_mod_two_pow → AM, testBit_div_two_pow → AN, succ_lt_succ → AU, testBit_shiftRight → BB, le_succ_of_le → BP, pow_mul → BQ, zero_or → BR, sub → BT, xor_assoc → BU, mul → BV, pred → BX, pow → BY
open List renaming rec → AE, toFinset_cons → AG, range → AH, eq_nil_of_length_eq_zero → AI, any_map → AP, any_eq_false → AQ, getD_cons_zero → AV, getD_cons_succ → AW, map_append → AY, append_of_mem → AZ, getElem?_eq_none → BD, mem_append_right → BE, mem_flatMap → BF, filter_cons → BG, perm_middle → BH, mem_singleton → BO, getElem?_map → BS
open Finset renaming insert_eq_of_mem → AJ, disjoint_empty_right → AK, union_subset_union_right → AL, mem_image_of_mem → AO, filter_insert → AR, singleton_injective → AS, mem_union → AT, empty_subset → AX, insert_erase → BL, notMem_empty → BM, insert_comm → BN
open Nat renaming beq_eq → BZ, ble_eq → CA
open Nat renaming lor → CB, land → CC, beq → CD, ble → CE, add → CF, succ → CG, shiftRight → CH
open Bool renaming false_eq_true → CI, or_eq_true → CJ, and_eq_true → CK, and_eq_true_iff → CL
open List renaming mem_map → CM, mem_cons → CN, mem_append → CO, mem_reverse → CP, any_append → CQ, any_nil → CR, all_cons → CS, all_append → CT, all_reverse → CU, length_append → CV, length_cons → CW, length_nil → CX
abbrev CY := Bool
abbrev CZ := List
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=CZ
abbrev ac:=CY
abbrev ad:=Finset
lemma ae:(AC=AB)=False:=Bool.false_eq_true
lemma af(a b:CY):((a||b)=AB)=(a=AB\/b=AB):=Bool.or_eq_true a b
lemma ag{a b:CY}:((a&&b)=AB)↔(a=AB/\b=AB):=Bool.and_eq_true_iff
lemma ah(a b:CY):((a&&b)=AB)=(a=AB/\b=AB):=Bool.and_eq_true a b
lemma ai:(!AB)=AC:=rfl
lemma aj:(!AC)=AB:=rfl
lemma ak(b:CY):(AB&&b)=b:=Bool.true_and b
lemma al(b:CY):(AC&&b)=AC:=Bool.false_and b
lemma an(b:CY):(AB||b)=AB:=Bool.true_or b
lemma ao(b:CY):(AC||b)=b:=Bool.false_or b
lemma ap(b:CY):(b&&AB)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:CZ α}{p:α->CY}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:CZ α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:CZ α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:CZ α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->CY}:[].any p=AC:=rfl
lemma bd{α:Type*}(s t u:CZ α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:CZ α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:CZ α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:CZ α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:CZ α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:CY):(b||false)=b:=Bool.or_false b
lemma br(b:CY):(b&&AC)=AC:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:CZ α}{p:α->CY}:(l.all p=AB)↔∀x∈l,p x=AB:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:CZ α}:l.contains a=AB↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:CZ α}{p:α->CY}:l.any p=AB↔∃x∈l,p x=AB:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:CZ α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:CZ α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->CY}{l:CZ α}{a:α}:a∈l.filter p↔a∈l/\p a=AB:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:CZ α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:CZ α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:CZ α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:CZ α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:CY):((!b)=AB)=(b=AC):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=AC:=Nat.zero_testBit i
lemma cq{α:Type*}(l:CZ α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:CZ α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:CZ α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:CZ ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:CY}:b=AC↔b≠AB:=Bool.eq_false_iff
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
def n1:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n1 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n1 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n1 u (un - 1) (insert z d) av)
def Hq (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q6 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Hq bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j1:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q6 bop uop AC s z s'/\j1 nu zs s') \/
   (0 < nu/\q6 bop uop AB s z s'/\j1 (nu - 1) zs s')
variable {bop uop goal}
lemma B8 {k d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av) (f:d<=nu2) :
  k8 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma J2 {k n d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k8 bop uop goal n nu2 av:=by
 have h1:k8 bop uop goal k nu2 av:=B8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D8 {k nu:ℕ} {av1 av2:ad α} (h:k8 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Y9 {u un:ℕ} {d av1 av2:ad α}
  (h:n1 bop uop u un d av1) (f:av2 ⊆ av1):n1 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Gq {u un m mn:ℕ} {d av:ad α}
  (hr:n1 bop uop u un d av) (hb:k8 bop uop goal m mn av) :
  k8 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B8 (D8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Gc {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av) :
 n1 bop uop (u+1) un d av:=inl h
lemma Ge {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n1 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Gf {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n1 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Fz {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n1 bop uop u un h s) (hs:q6 bop uop isU s z s') :
  n1 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Y9 (Ge hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Y9 (Gf hr ha hz) (ce z e)
lemma Ga {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j1 bop uop goal d zs s) (g:d<=nu2) :
  j1 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Go {k nu:ℕ} {av:ad α} (h:k8 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j1 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BP e,t,sub,Ga i (by omega)⟩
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
lemma Fv {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) :
  k8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D8 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D8 hb f⟩)
lemma o6 {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma cG (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma cH (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,DN,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma Z5 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o6 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o6 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def I8 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Hq bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n7:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (I8 bop uop AC ls s z s'/\n7 nu z zs s') \/
   (0 < nu/\I8 bop uop AB ls s z s'/\n7 (nu - 1) z zs s')
variable {bop uop goal}
lemma o3 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n7 bop uop goal nu ls zs s) :
  j1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma cN {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n7 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n7 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o6 (o3 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o6 (o3 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma dR {k j:ac} {s0 s1 i1:ad ℕ} {z1 z2:ℕ}
  (h1:q6 bop uop k s0 z1 s1) (h2:q6 bop uop j s1 z2 i1)
  (v:¬ I8 bop uop j z1 s1 z2 i1) :
  (∃ s' ⊆ s0,q6 bop uop k s' z1 i1) \/
  (z2 < z1/\∃ sm,q6 bop uop j s0 z2 sm/\q6 bop uop k sm z1 i1):=by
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
def E6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E6 xs ys)
 | _,_=>False
lemma cM (d:W ℕ) {xs ys:W ℕ} (h:E6 xs ys) :
  E6 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma eD:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E6 ys xs:=by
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
def r5 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q6 bop uop AC s0 z sm/\r5 bop uop un zs sm s) \/
   (0 < un/\q6 bop uop AB s0 z sm/\r5 bop uop (un - 1) zs sm s)
lemma cZ {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i1:ad ℕ}
  (h1:r5 bop uop u1 p s0 s1) (h2:r5 bop uop u2 q s1 i1) :
  r5 bop uop (u1+u2) (p++q) s0 i1:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma dS {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i1:ad ℕ} {z:ℕ}
  (h1:r5 bop uop un p s0 s1) (h2:q6 bop uop isU s1 z i1) :
  r5 bop uop (un+isU.toNat) (p++[z]) s0 i1:=by
 apply cZ h1
 cases isU with
 | false=>exact ⟨i1,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i1,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma bZ {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r5 bop uop u1 p s0 s1) (h2:j1 bop uop goal u2 q s1) :
  j1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma cJ {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r5 bop uop un p s0 s) :
  n1 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i1:ad ℕ),
   n1 bop uop u un0 e s1->r5 bop uop un1 p s1 i1 ->
   n1 bop uop (u+p.length) (un0+un1) e i1:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i1 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i1 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Fz hr i;have d:=ih (u+1) un0 un1 sm i1 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Fz hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i1 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma cC:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r5 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r5 bop uop d L f e/\q6 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma cX {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j1 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j1 bop uop goal m ys s')->¬ E6 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r5 bop uop h l s0 s ->
   j1 bop uop goal f k s ->
   n7 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q6 bop uop n s z2 d ->
    j1 bop uop goal i k d ->
    I8 bop uop n (l.getLastD 0) s z2 d /\
    n7 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:I8 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      cC prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases dR zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n1 bop uop prev_rev.reverse.length zf ze s' :=
        Y9 (cJ hs0 u) hs'sub
       have w:j1 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:k8 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Fv w
       have zi:k8 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B8 (Gq zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Go zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[CV,bg,CX] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j1 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j1 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:j1 bop uop goal m ys s0 :=
        Ga (bZ u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,CV,bg,CX] at v ⊢;omega
       have zy:E6 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact cM prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r5 bop uop (h+n.toNat) (l++[z2]) s0 d:=dS x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma dV {k nu:ℕ} {g:ad ℕ} (h:k8 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n7 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Go h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j1 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j1 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  eD t (fun xs=>∃ s ⊆ g,j1 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=cX hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma fN {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,CT,h1,h2];rfl
lemma fY {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),CT,h1,h2'];rfl
lemma bX {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 fN L f c h1 h2
lemma x9 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 fY L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma fQ {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma P1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Hk {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i0 (a b:ℕ):CC a b=a&&&b:=rfl
lemma i8 (a b:ℕ):CB a b=a|||b:=rfl
lemma r6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g4 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def c9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma R0 (x l:ℕ):c9 x l=(x/64^l) % 64:=by
 unfold c9;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p3 (x:ℕ):c9 x 0=x % 64:=by rw[R0];simp
lemma p0 (x l:ℕ):c9 x (l+1)=c9 (x/64) l:=by
 rw[R0,R0,Nat.div_div_eq_div_mul,cn,co]
lemma u6 (x y l:ℕ):c9 (x&&&y) l=c9 x l&&&c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p4 (x y l:ℕ):c9 (x|||y) l=c9 x l|||c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Z2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 x l+c9 y l < 64) ->
  x+y < 64^L/\∀ l < L,c9 (x+y) l=c9 x l+c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p3] using d 0 (AF L)
  have e:∀ l < L,c9 (x/64) l+c9 (y/64) l < 64:=fun l hl=>by
   simpa[p0] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p3,p3,p3,g]
    | succ l=>rw[p0,p0,p0,h];exact f l (dc hl)
lemma m1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 y l<=c9 x l) ->
  x - y < 64^L/\∀ l < L,c9 (x - y) l=c9 x l - c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p3] using g 0 (AF L)
  have d:∀ l < L,c9 (y/64) l<=c9 (x/64) l:=fun l hl=>by
   simpa[p0] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c9 b l<=c9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p3] using h 0 (AF k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p0] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p3,p3,p3,f]
  | succ l=>rw[p0,p0,p0,i];exact e l (dc hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def l6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::DN=>(32+K - lb)+64*l6 K DN
lemma u4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=c9 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f9]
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
  rw[e];unfold f9;have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p3];exact h0
    | succ l=>rw[p0];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p3] using h 0 (AF L),
     fun l hl=>by simpa[p0] using h (l+1) (AU hl)⟩
lemma P3 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l6 K d < 64^d.length /\
  ∀ l < d.length,c9 (l6 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l6;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p3];simp only[AV];omega
    | succ l =>
     rw[p0];have g:((32+K - p.2)+64*l6 K e)/64=l6 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma u0 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ax {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma R4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma eJ {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dH {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma dU {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma eK {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eP {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n8 n
lemma Ac (L:ℕ):n8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n8;rw[cn,co];omega
lemma I1 (L l:ℕ) (hl:l < L):c9 (n8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n8
  cases l with
  | zero=>rw[p3];omega
  | succ l =>
   rw[p0];have d:(1+64*n8 L)/64=n8 L:=by omega
   rw[d];exact ih l (dc hl)
lemma cB (L:ℕ):f9 L=32*n8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 n8;rw[ih];omega
lemma dL (L:ℕ):CH (f9 L) 5=n8 L:=by
 change (f9 L)>>>5=n8 L;rw[Nat.shiftRight_eq_div_pow,cB];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma J5 (x y l:ℕ):c9 (x^^^y) l=c9 x l^^^c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Gx {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Gk:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 x l=c9 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p3] using d 0 (AF L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p0] using d (l+1) (AU hl))
  omega
lemma eQ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma eX {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Af (a b:ℕ):a<=a|||b:=by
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
lemma Ab (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Af (a&&&b) a
lemma Gl (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Ab b a
end BitPacked
section MaskOps
def e9 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k4 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Hh (M a b:ℕ):e9 M a b=e9 M b a:=by
 simp[e9,bo,bl,Finset.pair_comm]
lemma r4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t1 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma I9 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Gg {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k4 M' av (a&&&M')) (hb:k4 M' av (b&&&M'))
  (hz:z ∈ e9 M a b) :
  k4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e9 M' a' b'):=by
 simp only[e9,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r4];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t1] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,z5 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z5 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Gh {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k4 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  k4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[I9 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u5 (M' w:ℕ):g2 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Ft {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j1 (e9 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,k4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AB)).card<=zs.length /\
    k8 (e9 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AC:=by
   cases h:g2 M' f
   . rfl
   . rcases (u5 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g2 M' w=AB)=∅:=by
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
    have e:∀ w ∈ d,k4 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g2 M' w=AB)).card <=
      (d.filter (fun w=>g2 M' w=AB)).card +
      (if g2 M' a=AB then 1 else 0)+(if g2 M' b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g2 M' w=AB))
      (d.filter (fun w=>g2 M' w=AB))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g2 M' w=AB)).card <=
       (if g2 M' a=AB then 1 else 0)+(if g2 M' b=AB then 1 else 0):=by
      rw[AR,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g2 M' w=AB)).card =
      (d.filter (fun w=>g2 M' w=AB)).card+(if g2 M' z=AB then 1 else 0):=by
     rw[AR];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g2 M' a=AB->g2 M' b=AB->g2 M' z=AB:=by
     intro j l;rw[u5] at j l ⊢;simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t1];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AB\/g2 M' b=AB\/g2 M' z=AB
    . have i:k4 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u5 M' a).mp j with h0 | h1
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r4,h0];left;simp
           . rw[t1,h0,BR];exact p
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r4,h1,bo,bn,cm];exact p
           . rw[t1,h1,bl,z5 (by rw[bn,cm])];right;left;rfl
       . rcases (u5 M' b).mp l with h0 | h1
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r4,h0];left;simp
           . rw[t1,h0,cs];exact k
         . simp only[e9,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r4,h1,bn,cm];exact k
           . rw[t1,h1,z5 (by rw[bn,cm])];right;left;rfl
       . rcases (u5 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k4 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AC:=df.mpr j;have hfb':g2 M' b=AC:=df.mpr l;have hfz':g2 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Gg av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k4 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k4 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k4 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,u5,u5,I9 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BU] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BU] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g2 M' w=AB)).card <=
      (d.filter (fun w=>g2 M' w=AB)).card+(if g2 M' a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g2 M' a=AB then {a} else ∅)
      (d.filter (fun w=>g2 M' w=AB))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g2 M' w=AB)).card =
      (d.filter (fun w=>g2 M' w=AB)).card+(if g2 M' a=AB then 1 else 0):=by
     rw[AR,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g2 M' a=AB
    . have i:k4 M' av (z&&&M'):=by
       rcases (u5 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k4 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B8 hb' (by omega)⟩
    . rcases Gh z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k4 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k4 M' (insert (z&&&M') av) (w&&&M'):=by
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
def x3:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x3 l
lemma Aq (l:W ac) (i:ℕ):(x3 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[x3]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x3,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[x3];cases b
   . simp
   . simp;omega
lemma S0 (w p:ℕ):CD (CC w (BY 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (CF 1 (BV 2 ih)) (BV 2 ih) (CD (CC w (BY 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (CF 1 (BV 2 ih)) (BV 2 ih) (CD (CC w (BY 2 pq.2)) 0)) d
lemma kZ (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=x3 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (CF 1 (BV 2 (r0 tl w))) (BV 2 (r0 tl w)) (CD (CC w (BY 2 pq.1)) 0)=_;rw[S0,ih,bL,x3];cases w.testBit pq.1<;>simp
lemma kY (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=x3 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (CF 1 (BV 2 (q9 tl w))) (BV 2 (q9 tl w)) (CD (CC w (BY 2 pq.2)) 0)=_;rw[S0,ih,bL,x3];cases w.testBit pq.2<;>simp
lemma Gv {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma t0 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[kZ,Aq,Gv]
lemma r9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[kY,Aq,Gv]
lemma gI (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t0,t0,t0];split_ifs<;>simp
lemma gZ (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t0,t0,t0];split_ifs<;>simp
lemma gE (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,r9,r9,r9];split_ifs<;>simp
lemma gO (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,r9,r9,r9];split_ifs<;>simp
lemma gJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t0,t0]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma gF {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,r9,r9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def J7 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def At (pq:ℕ×ℕ):ac:=CD (pq.1/6) (pq.2/6)||CD (pq.1 % 6) (pq.2 % 6)
def t6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>At (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!At (p,q)).map fun q=>(p,q))
lemma Aa (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t6 M d cells<->pq ∈ J7 M d cells:=by
 simp only[t6,J7,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:At (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Al (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t6 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[Aa] at e;simp only[J7,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g8 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive o2 where
 | nil:o2
 | cons:J->ℕ->o2->o2
inductive e7 where
 | nil:e7
 | cons:J->ℕ->ℕ->e7->e7
inductive d6 where
 | nil:d6
 | cons:J->ac->ℕ->d6->d6
section FastEval
def h7 (n:ℕ) (f:ℕ->ac):ac:=f n
def O3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f4 (n:ℕ) (f:ℕ->ac):h7 n f=f n:=rfl
lemma Bh {α:Type} (n:ℕ) (f:ℕ->α):O3 n f=f n:=rfl
lemma f0 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma A5 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma g0 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g1 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i4 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (CE s ls)) AB (CD b ls)) AB (CD a ls)) AB (CD ls 0)
def A7 (ls a s:ℕ):ac:=AA (AA (AA AB AC (CE s ls)) AB (CD a ls)) AB (CD ls 0)
lemma gK (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=AB:=by
 unfold i4;simp only[g4];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[BZ]
 . subst h;simp[BZ]
 . have hble:CE s ls=AC:=by
    cases hb:CE s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma fT (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A7 ls a s=AB:=by
 unfold A7;simp only[g4];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[BZ]
 . have hble:CE s ls=AC:=by
    cases hb:CE s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o7 (ls a b s:ℕ):i4 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i4;simp only[g4]
 by_cases h0:CD ls 0=AB
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:CD a ls=AB
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:CD b ls=AB
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:CE s ls
       . have e:ls < s:=by
          by_contra hge;have:CE s ls=AB:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e8 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CB (e8 d w) ih) ws
lemma A0 (d:ac):d4 d []=0:=rfl
lemma o4 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e8 d w)|||d4 d ws:=rfl
lemma z6 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[A0]
 | cons x xs ih=>simp[o4,ih,bk]
lemma Ai (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z6,ih,o4,o4,A0,cs,bl]
lemma m2 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e8 d w).testBit r):=by
 induction ws with
 | nil=>simp[A0]
 | cons w ws ih=>simp[o4,ih]
def b4 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CB w.s0 ih) ws
def c7 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CB w.s1 ih) ws
def E8 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i1::_=>CB (e8 d w2) i1::e
  | _,[]=>[0]
lemma fC (d:ac):∀ ws:W J,
  E8 d ws=match ws with | []=>[] | _::tl=>d4 d tl::E8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E8
   simp only[ih];rfl
lemma m5 (ws:W J):b4 ws=d4 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change CB w.s0 (b4 ws)=CB w.s0 (d4 AC ws);rw[ih]
lemma j9 (ws:W J):c7 ws=d4 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change CB w.s1 (c7 ws)=CB w.s1 (d4 AB ws);rw[ih]
def q8:W J->o2
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q8 tl)
def f5:W J->e7
 | []=>.nil
 | w::tl=>.cons w (c7 tl) (b4 tl) (f5 tl)
def E5 (l:o2):W J:=o2.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def m0 (l:e7):W J:=e7.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Z9 (ws:W J):E5 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E5 (q8 tl)=w::tl;rw[ih]
lemma j6 (ws:W J):m0 (f5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m0 (f5 tl)=w::tl;rw[ih]
def Bg (ws:W J) (k:ℕ->e7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=CB w.s0 d;let f:=CB w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma R6 (ws:W J) (k:ℕ->e7->ac) :
  Bg ws k=k (b4 ws) (f5 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=CB w.s0 d;
      let f:=CB w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c7 l) (f5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f6 (ck:J->ac):W J->d6
 | []=>.nil
 | w::tl=>.cons w (ck w) (c7 tl) (f6 ck tl)
def l5 (l:d6):W J:=d6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m6 (ck:J->ac) (ws:W J):l5 (f6 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l5 (f6 ck tl)=w::tl;rw[ih]
def Bd (pz h:ℕ) (ws:W J) (k:ℕ->d6->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=CB w.s0 e;let f:=CB w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (CD (CC (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma R1 (pz d:ℕ) (ws:W J) (k:ℕ->d6->ac) :
  Bd pz d ws k=k (b4 ws) (f6 (fun w=>CD (CC (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d6->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=CB w.s0 f;
      let g:=CB w.s1 e;
       AA
        (k h g (.cons w AC e tl))
        (k h g (.cons w AB e tl))
        (CD (CC (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c7 l) (f6 (fun w=>CD (CC (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f6]
   cases CD (CC (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def As (ws:W J) (k:ℕ->d6->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (CB w.s0 d) (CB w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Gy (ws:W J) (k:ℕ->d6->ac) :
  As ws k=k (b4 ws) (f6 (fun _=>AC) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d6->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (CB w.s0 d) (CB w.s1 e) (.cons w AC e tl))
    l k2=k2 (b4 l) (c7 l) (f6 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def R9 (ws:W J) (k:ℕ->o2->ac):ac :=
 AE (motive:=fun _=>(ℕ->o2->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=CB w.s0 d;k ns (.cons w d tl))
  ws k
lemma R5 (ws:W J):∀ k,R9 ws k=k (b4 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change R9 tl _=_;rw[ih];rfl
def f7:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f7 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f7 tl)|||e4 tl
lemma J4 (l1 l2:W J):f7 (l1++l2)=f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih,bk]
lemma Q7 (l1 l2:W J):e4 (l1++l2)=(f7 l1&&&f7 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f7,e4]
 | cons w tl ih =>
  simp only[ci,e4,f7,J4,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f7 tl).testBit r<;>cases (f7 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma Q3 (l:W J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,J4,ih];simp[f7,bl]
lemma An (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,Q7,Q3,ih];simp only[f7,e4,cs,Nat.and_zero];rw[bo,bl]
lemma Ao (ws:W J) (r:ℕ) :
  (f7 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih]
lemma I2 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f7 tl).testBit r=AB:=by
     rw[Ao,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f7 tl).testBit r=AB:=by
     rw[Ao,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t4 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (CB s w.s1) (CB d (CC s w.s1))) ws s d
lemma u7 (ws:W J):∀ s d k,
  t4 ws s d k=k (s|||f7 ws) (d|||(s&&&f7 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t4,f7,e4]
 | cons w tl ih =>
  intro s d k;change t4 tl (CB s w.s1) (CB d (CC s w.s1)) k=_;rw[ih];congr 1
  . simp only[f7,i8,bk]
  . simp only[f7,e4,i8,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f7 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Hi (ws:e7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (CB s w.s1) (CB d (CC s w.s1))) ws s d
lemma eS (ws:e7):∀ s d k,Hi ws s d k=t4 (m0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m7 (d:ℕ) (w:J):ac:=CD (CC d w.s0) 0||CD (CC d w.a0) 0
def x4 (d:ℕ) (w:J):ℕ:=if CD (CC d w.s0) 0 then (if CD (CC d w.a0) 0 then w.s1 else w.a0) else w.s0
def n9 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>x4 d w|||n9 d tl
lemma Q0 (d:ℕ) (l1 l2:W J) :
  n9 d (l1++l2)=n9 d l1|||n9 d l2:=by
 induction l1 with
 | nil=>simp[n9]
 | cons w tl ih=>simp[n9,ih,bk]
lemma Z8 (d:ℕ) (l:W J):n9 d l.reverse=n9 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q0,ih];simp[n9,bl]
lemma dY (d:ℕ) (ws:W J) (r:ℕ) :
  (n9 d ws).testBit r=ws.any (fun w=>(x4 d w).testBit r):=by
 induction ws with
 | nil=>simp[n9]
 | cons w tl ih=>simp[n9,ih]
def o5 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (CB e w.s0)) (CD (CC d w.a0) 0)) (AA (ih (CB e w.a0)) (ih (CB e w.s1)) (CD (CC d w.a0) 0)) (CD (CC d w.s0) 0)) ws e
lemma Q6 (d:ℕ) (ws:W J):∀ e k,
  o5 d ws e k=(ws.all (m7 d)&&k (e|||n9 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o5,n9]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (o5 d tl (CB e w.s0) k) (CD (CC d w.a0) 0))
   (AA (o5 d tl (CB e w.a0) k) (o5 d tl (CB e w.s1) k) (CD (CC d w.a0) 0))
   (CD (CC d w.s0) 0)=_
  simp only[g4,ih,CS,m7,x4,n9,i8,bk]
  cases CD (CC d w.s0) 0<;>cases CD (CC d w.a0) 0<;>simp
def K0 (d:ℕ) (ws:e7) (e:ℕ) (k:ℕ->ac):ac:=e7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (CB e w.s0)) (CD (CC d w.a0) 0)) (AA (ih (CB e w.a0)) (ih (CB e w.s1)) (CD (CC d w.a0) 0)) (CD (CC d w.s0) 0)) ws e
lemma eR (d:ℕ) (ws:e7):∀ e k,K0 d ws e k=o5 d (m0 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (K0 d tl (CB e w.s0) k) (CD (CC d w.a0) 0))
   (AA (K0 d tl (CB e w.a0) k) (K0 d tl (CB e w.s1) k) (CD (CC d w.a0) 0))
   (CD (CC d w.s0) 0)=_
  simp only[ih];rfl
def l7 (f:ℕ) (ws:W J):ac:=t4 ws 0 0 fun _ d=>let e:=xor f d;o5 e ws 0 fun g=>CD g f
lemma J3 (d:ℕ) (ws:W J) :
  l7 d ws=(ws.all (m7 (d^^^e4 ws))&&CD (n9 (d^^^e4 ws) ws) d):=by
 unfold l7;rw[u7,Q6];simp
def Ad (k h g f:ℕ) (i j:W J) (e:e7):ac :=
 t4 i g 0 fun s1 d1 =>
 t4 j s1 d1 fun i1 d2 =>
 Hi e i1 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o5 d i l fun c1 =>
    o5 d j c1 fun c2 =>
    K0 d e c2 fun c3=>CD c3 k
   AA
    (AA AC (go h) (CD (CC d f) 0))
    (AA (go f) (go g) (CD (CC d f) 0))
    (CD (CC d h) 0)
def A8 (e d f g ks0 ka0:ℕ):ac:=let o0:=CB d f;AA (AA (let o1:=CB d g;AA (CD (CB o1 ka0) e) AB (CD (CB o1 ks0) e)) AB (CD (CB o0 ka0) e)) AB (CD (CB o0 ks0) e)
def e6 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma P2 (g:ℕ) (nw:J) (e f:W J) (d:e7) :
  Ad g nw.s0 nw.s1 nw.a0 e f d =
   l7 g (nw::e6 e f (m0 d)):=by
 unfold Ad;rw[u7,u7,eS,u7,J3]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (m0 d))|||e4 (m0 d))) =
   e4 (nw::e6 e f (m0 d)):=by
  simp only[e6,e4,Q7,J4,An,Q3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (m0 d)).testBit r<;>cases (e4 (m0 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e6 e f (m0 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e6 e f (m0 d))
 simp only[g4,eR,Q6,e6,CS,CT,CU,
  m7,x4,n9,Q0,Z8,bk,BC]
 cases CD (CC h nw.s0) 0<;>cases CD (CC h nw.a0) 0 <;>
 simp
def Ar (ws:d6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (CB s w.s1) (CB d (CC s w.s1))) ws s d
lemma Gu (ws:d6):∀ s d k,Ar ws s d k=t4 (l5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z9 (d:ℕ) (ws:d6) (e:ℕ) (k:ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (CB e w.s0)) (CD (CC d w.a0) 0)) (AA (ih (CB e w.a0)) (ih (CB e w.s1)) (CD (CC d w.a0) 0)) (CD (CC d w.s0) 0)) ws e
lemma Gt (d:ℕ) (ws:d6):∀ e k,z9 d ws e k=o5 d (l5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (z9 d tl (CB e w.s0) k) (CD (CC d w.a0) 0))
   (AA (z9 d tl (CB e w.a0) k) (z9 d tl (CB e w.s1) k) (CD (CC d w.a0) 0))
   (CD (CC d w.s0) 0)=_
  simp only[ih];rfl
def O8 (j m k l:ℕ) (e:J) (h i:W J) (f:d6):ac :=
 t4 h (CB k e.s1) (CC k e.s1) fun s1 d1 =>
 t4 i s1 d1 fun i1 d2 =>
 Ar f i1 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (o5 d h (CB g e.s0) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>CD c3 j)
     (CD (CC d e.a0) 0))
    (AA
     (o5 d h (CB g e.a0) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>CD c3 j)
     (o5 d h (CB g e.s1) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>CD c3 j)
     (CD (CC d e.a0) 0))
    (CD (CC d e.s0) 0)
  AA
   (AA AC (go m) (CD (CC d l) 0))
   (AA (go l) (go k) (CD (CC d l) 0))
   (CD (CC d m) 0)
lemma z3 (i:ℕ) (nw d:J) (f g:W J) (e:d6) :
  O8 i nw.s0 nw.s1 nw.a0 d f g e =
   l7 i (nw::d::e6 f g (l5 e)):=by
 unfold O8;rw[u7,u7,Gu,u7,J3]
 have j :
   ((((CC nw.s1 d.s1|||(CB nw.s1 d.s1&&&f7 f)|||e4 f) |||
    ((CB nw.s1 d.s1|||f7 f)&&&f7 g)|||e4 g) |||
    (((CB nw.s1 d.s1|||f7 f)|||f7 g)&&&f7 (l5 e))|||e4 (l5 e))) =
   e4 (nw::d::e6 f g (l5 e)):=by
  simp only[e6,e4,f7,Q7,J4,An,Q3,i0,i8];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f7 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f7 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f7 (l5 e)).testBit r<;>cases (e4 (l5 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e6 f g (l5 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e6 f g (l5 e))
 simp only[g4,Gt,Q6,e6,CS,CT,CU,
  m7,x4,n9,Q0,Z8,i8,bk,BC]
 cases CD (CC h nw.s0) 0<;>cases CD (CC h nw.a0) 0 <;>
 cases CD (CC h d.s0) 0<;>cases CD (CC h d.a0) 0 <;>
 simp
def O7 (k h g f:ℕ) (i j:W J) (e:d6):ac :=
 t4 i g 0 fun s1 d1 =>
 t4 j s1 d1 fun i1 d2 =>
 Ar e i1 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o5 d i l fun c1 =>
   o5 d j c1 fun c2 =>
   z9 d e c2 fun c3=>CD c3 k
  AA
   (AA AC (go h) (CD (CC d f) 0))
   (AA (go f) (go g) (CD (CC d f) 0))
   (CD (CC d h) 0)
lemma O5 (g:ℕ) (nw:J) (e f:W J) (d:d6) :
  O7 g nw.s0 nw.s1 nw.a0 e f d =
   l7 g (nw::e6 e f (l5 d)):=by
 unfold O7;rw[u7,u7,Gu,u7,J3]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (l5 d))|||e4 (l5 d))) =
   e4 (nw::e6 e f (l5 d)):=by
  simp only[e6,e4,Q7,J4,An,Q3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (l5 d)).testBit r<;>cases (e4 (l5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e6 e f (l5 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e6 e f (l5 d))
 simp only[g4,Gt,Q6,e6,CS,CT,CU,
  m7,x4,n9,Q0,Z8,bk,BC]
 cases CD (CC h nw.s0) 0<;>cases CD (CC h nw.a0) 0<;>simp
def Ay (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AE (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (BX v1) (BX v2)) (k1 (BX v1)) (CD v2 0)) k0 (CD v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (CG w.tt)) (CD v2 0))
      (ih (CG w.tt) 0) (CD v1 0))
     (ih v1 v2) (CD (CC d w.a0) 0))
    (ih v1 v2) (CD (CC d w.s0) 0))
  ws 0 0
lemma Gz (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ay d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m7 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=CG u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=CG u1.tt/\v2=CG u2.tt)) ->
   AE (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (BX v1) (BX v2)) (k1 (BX v1)) (CD v2 0)) k0 (CD v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (CG w.tt)) (CD v2 0)) (ih (CG w.tt) 0) (CD v1 0)) (ih v1 v2) (CD (CC d w.a0) 0)) (ih v1 v2) (CD (CC d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m7 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BG];have g:(!m7 d w)=!((CD (CC d w.s0) 0)||(CD (CC d w.a0) 0)):=rfl;rw[g]
   cases hs:CD (CC d w.s0) 0
   . cases ha:CD (CC d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (CG w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (CG u1.tt) (CG w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g4,↓reduceIte] using this
       . simp only[ci,Nat.beq,g4];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ay;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C2 (z:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (CD z x.tt)) ws
lemma hE (z:ℕ) (ws:W J):C2 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (C2 z xs) AB (CD z x.tt)=_;rw[g4,ih,bL,List.contains_cons];have hq:CD z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t5 (d z:ℕ) (ws:W J):ac:=AA (AA (AA AB AC (C2 z ws)) AC (CD z d)) AC (CD z 0)
def n5 (z:ℕ) (ws:W J):ac:=AA (AA AB AC (C2 z ws)) AC (CD z 0)
def n6 (d z:ℕ) (ws:W J):ac:=AA (AA AB AC (C2 z ws)) AC (CD z d)
lemma Gw {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t5 d z ws=AB:=by
 unfold t5;simp only[g4,hE]
 have b0:CD z 0=AC:=by
  cases h:CD z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:CD z d=AC:=by
  cases h:CD z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=AC:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma cK {d z:ℕ} {ws:W J} (h:t5 d z ws=AB) :
  n5 z ws=AB:=by
 unfold t5 at h;unfold n5;simp only[g4] at h ⊢
 cases h0:CD z 0<;>cases h1:CD z d<;>cases hm:C2 z ws<;>simp_all
lemma cT {d z:ℕ} {ws:W J} (h:t5 d z ws=AB) :
  n6 d z ws=AB:=by
 unfold t5 at h;unfold n6;simp only[g4] at h ⊢
 cases h0:CD z 0<;>cases h1:CD z d<;>cases hm:C2 z ws<;>simp_all
def i7 (xs d:W J) (k:W J->ac):ac:=AE (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k7 (xs:W J):∀ d k,i7 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i7 xs (x::d) k=_;rw[ih];simp
def v0 (d:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (CD a.tt d) (fun _ _ _=>AC) t) ws
lemma Hf (d:ℕ) (ws:W J):v0 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v0];rfl
  | cons _ _=>simp[v0]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (CD a.tt e) nb) AB (CD a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (CD (CB a.tt b.tt) d) AB (CD (CC a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def y7 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (CD a.tt e) nb) AB (CD a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=CC a.tt b.tt;let aob:=CB a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (CD (CB a.tt nbw) d) AB (CD (CC a.tt nbw) d)) AB (CD (CB na b.tt) d)) AB (CD (CC na b.tt) d)) AB (CD aob e)) AB (CD ab e)) nb) AB (CD aob d)) AB (CD ab d)) AB (CD b.tt d)) AB (CD a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=CC a.tt b.tt;let aob:=CB a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (CD (CC (CB b.tt c.tt) a.tt) d) AB (CD (CB (CC b.tt c.tt) a.tt) d)) AB (CD (CC (CB a.tt c.tt) b.tt) d)) AB (CD (CB (CC a.tt c.tt) b.tt) d)) AB (CD (CC aob c.tt) d)) AB (CD (CB ab c.tt) d)) AB (CD (CB aob c.tt) d)) AB (CD (CC ab c.tt) d)) AB (CD c.tt d)) AB (CD b.tt d)) AB (CD a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def g7 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>CG ih) ws
lemma w8 (ws:W J):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def j4 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (CF (xor d zc) 1)) (CF (CB x y) 1)) (CF (CC a.b b.b) 1)) (CF (CB a.a b.a) 1)) (CF i 1)) (CF e 1)) (CF f 1)) (CF h 1)) (CF g 1)) (CF tt 1)
def j5 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (CF (xor d zc) 1)) (CF (CB x y) 1)) (CF (CB a.b b.b) 1)) (CF (CC a.a b.a) 1)) (CF i 1)) (CF e 1)) (CF f 1)) (CF h 1)) (CF g 1)) (CF tt 1)
def Az (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=CB (CB (b4 l) (b4 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       i7 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA AC
          (let h:=sub f a.c;
           AA AC
            (AA AC
             (AD (motive:=fun _=>ac) AC (fun h _=>g tt h (nw::a::r)) (CF h 1))
             (CD (CB baseZ0 a.s0) i))
            (CD (CC h d) d))
          e) AB
         (AA AC
          (AD (motive:=fun _=>ac) AC (fun f _=>g tt f (nw::r)) (CF f 1))
          (CD baseZ0 i)))
       (CF (xor i a.hi) 1)) (CF (xor i a.lo) 1)) (CF tt 1))
     (t5 k tt ws))
    (CD (CC f d) d))
  (A7 ls a.tt tt)
def C1 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AE (motive:=fun _=>W J->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (Az k j h ls pz d g ws a f i) (CD (CB e a.s1) j))) l f
def I7 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o2) (tt:ℕ):ac:=let i:=CC a.lo b.lo;let j:=CC a.hi b.hi;let g:=xor i j;let h:=CC i g;AA AC (let f:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));AA AC (AA AC (let o:=xor g h;j4 d tt i j h g o a b fun nw=>i7 s (E5 l) fun m=>i7 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (CF f 1)) (n5 tt ws)) (CD (CC f e) e)) (CD (CB (CB q k) h) t)
def J0 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o2) (tt:ℕ):ac:=let i:=CB a.lo b.lo;let j:=CB a.hi b.hi;let g:=xor i j;let h:=CC i g;AA AC (let f:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));AA AC (AA AC (let p:=xor g h;j5 d tt i j h g p a b fun nw=>i7 t (E5 l) fun m=>i7 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (CF f 1)) (n6 o tt ws)) (CD (CC f e) e)) (CD (CB (CB s k) h) u)
def J1 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o2) (f:W J) (e:ℕ):ac :=
 o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (CB e a.s0)) AB (o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (CB k b.s0)) AB (let tt:=CB a.tt b.tt;AA AC (J0 o n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt))) AB (let tt:=CC a.tt b.tt;AA AC (I7 n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E3 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o2) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=CC o l;
 let f:=CB (CB z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j4 e tt o v n l x a b fun nw =>
       i7 z0 (E5 t) fun m=>i7 z m fun r=>k nw r)
      (j5 e tt o v n l x a b fun nw =>
       i7 z0 (E5 t) fun m=>i7 z m fun r=>k nw r)
      u)
    (AA (n5 tt ws) (n6 z1 tt ws) u)
  AA (AA (AA (AA AC
    (let g:=sub (sub i a.c) b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun g _=>h nw.tt g (nw::a::b::r)) (CF g 1)) (CD (CC g d) d))
    (CE (CG sz) j)) AB (AA AC
    (let p:=sub i b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun p _=>h nw.tt p (nw::b::r)) (CF p 1)) (CD (CC p d) d))
    (CD (CB f b.s0) w))) AB (AA AC
    (let q:=sub i a.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun q _=>h nw.tt q (nw::a::r)) (CF q 1)) (CD (CC q d) d))
    (CD (CB f a.s0) w))) AB (AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun i _=>h nw.tt i (nw::r)) (CF i 1)) (CD f w))
def Q8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o2) (i:W J) (g:ℕ):ac:=o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (CB g a.s0)) AB (o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (CB p b.s0)) AB (let tt:=CB a.tt b.tt;AA AC (let h:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));AA AC (let n:=CB a.lo b.lo;let o:=CB a.hi b.hi;E3 m s d e f sz pz l ws AB a b p j i q k tt h n o) (CD (CC h d) d)) (i4 ls a.tt b.tt tt))) AB (let tt:=CC a.tt b.tt;AA AC (let h:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));AA AC (let n:=CC a.lo b.lo;let o:=CC a.hi b.hi;E3 m s d e f sz pz l ws AC a b p j i q k tt h n o) (CD (CC h d) d)) (i4 ls a.tt b.tt tt))) r [] g)) t i g
def A3 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (l2:e7):ac :=
 let q (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CB j b.s1) (CB k b.s0)) AB (o a b j g k h f l i (CB a.tt b.tt))) AB (n a b j g k h f l i (CC a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (CB j b.s1) (CB k b.s0)) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (CE tt ls))
      (AA (o a b j g k h f l i (CB a.tt b.tt)) AB (n a b j g k h f l i (CC a.tt b.tt)))
      (CD b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CB j b.s1) (CB k b.s0)) AB (o a b j g k h f l i (CB a.tt b.tt))) AB (AA
      (AA
       (let tt:=CC a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (CE tt ls))
       AC (CE b.tt ls))
      (n a b j g k h f l i (CC a.tt b.tt))
      (CD b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (CB j b.s1) (CB k b.s0)) AB (let tt:=CB a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (CE tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e7) (d e:ℕ):ac :=
  e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CB j b.s1) (CB k b.s0)) AB (o a b j g k h f l i (CB a.tt b.tt))) AB (AA
      (let tt:=CC a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (CE tt ls))
      AC (CE b.tt ls)))
   p [] d e
 AA
  (e7.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (CB d a.s1) (CB e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (CE a.tt ls))
         (q a f m d e)
         (CD a.tt ls)))
      l2 [] 0 0)
     (AA (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (CB d a2.s1) (CB e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (CE a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (CD a.tt ls))
   l2)
  (e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (CB d a.s1) (CB e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (CD ls 0)
def w6 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d6->ℕ->ac)
  (l1:d6):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (l a ka b kb h f e i g (CB a.tt b.tt))) AB (k a ka b kb h f e i g (CC a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (CB h b.s1)) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (CE tt ls))
      (AA (l a ka b kb h f e i g (CB a.tt b.tt)) AB (k a ka b kb h f e i g (CC a.tt b.tt)))
      (CD b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (l a ka b kb h f e i g (CB a.tt b.tt))) AB (AA
      (AA
       (let tt:=CC a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (CE tt ls))
       AC (CE b.tt ls))
      (k a ka b kb h f e i g (CC a.tt b.tt))
      (CD b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (CB h b.s1)) AB (let tt:=CB a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (CE tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (l a ka b kb h f e i g (CB a.tt b.tt))) AB (AA
      (let tt:=CC a.tt b.tt;
       AA (k a ka b kb h f e i g tt) AC (CE tt ls))
      AC (CE b.tt ls)))
   m [] d
 AA
  (d6.rec (motive:=fun _=>ac) AC
   (fun a ka _ j _ =>
    AA
     (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (CB d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (CE a.tt ls))
         (n a ka e j d)
         (CD a.tt ls)))
      l1 [] 0)
     (AA (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (CB d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (CE a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (CD a.tt ls))
   l1)
  (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (CB d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (CD ls 0)
def J6 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d6) (tt g:ℕ):ac:=AA AC (let f:=CC a.lo b.lo;let i:=CC a.hi b.hi;let e:=xor f i;let h:=CC f e;let l:=xor e h;j4 d tt f i h e l a b fun nw=>i7 o (l5 j) fun m=>i7 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (CF g 1)) (n5 tt ws)
def J9 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d6) (tt g:ℕ):ac:=AA AC (let f:=CB a.lo b.lo;let i:=CB a.hi b.hi;let e:=xor f i;let h:=CC f e;let n:=xor e h;j5 d tt f i h e n a b fun nw=>i7 p (l5 j) fun m=>i7 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (CF g 1)) (n6 l tt ws)
def B9 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d6) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=CC n g;let l:=xor g h;AA AC (AA AC (AA AC (j4 e tt n t h g l a b fun nw=>i7 q (l5 k) fun m=>i7 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (CF i 1)) (n5 tt ws)) (O8 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (CD (CC i f) f)
def C0 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d6) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=CC n g;let l:=xor g h;AA AC (AA AC (AA AC (j5 e tt n u h g l a b fun nw=>i7 q (l5 k) fun m=>i7 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (CF i 1)) (n6 t tt ws)) (O8 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (CD (CC i f) f)
def Am (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d6) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=CC i g;AA AC (AA AC (let o:=xor g h;j4 e tt i n h g o a b fun nw=>i7 s (l5 j) fun m=>i7 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (CF d 1)) (n5 tt ws)) (CD (CB l h) l)) (CD (CC d f) f)
def Ap (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d6) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=CC i g;AA AC (AA AC (let p:=xor g h;j5 e tt i o h g p a b fun nw=>i7 t (l5 j) fun m=>i7 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (CF d 1)) (n6 n tt ws)) (CD (CB l h) l)) (CD (CC d f) f)
def D4 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d6) (tt:ℕ):ac:=AA AC (let g:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));AA AC (J6 d i ws a b j l h tt g) (CD (CC g e) e)) (CD (CB (CB k f) (xor (CC a.lo b.lo) (CC a.hi b.hi))) m)
def D7 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d6) (tt:ℕ):ac:=AA AC (let g:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));AA AC (J9 j d i ws a b k m h tt g) (CD (CC g e) e)) (CD (CB (CB l f) (xor (CB a.lo b.lo) (CB a.hi b.hi))) n)
def P7 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d6) (tt:ℕ):ac:=let k:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));AA AC (let n:=CC a.lo b.lo;let o:=CC a.hi b.hi;let m:=xor n o;let f:=CB s p;let h:=CB f m;AA (AA AC (B9 l e d j ws a b g f q r i tt k n o m) (CD (CB h g.s1) l)) AB (AA AC (J6 d j ws a b q r i tt k) (CD h l))) (CD (CC k e) e)
def P8 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d6) (tt:ℕ):ac:=let l:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));AA AC (let o:=CB a.lo b.lo;let p:=CB a.hi b.hi;let n:=xor o p;let f:=CB t q;let h:=CB f n;AA (AA AC (C0 k m e d j ws a b g f r s i tt l o p n) (CD (CB h g.s1) m)) AB (AA AC (J9 k d j ws a b r s i tt l) (CD h m))) (CD (CC l e) e)
def o8 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d6) (tt:ℕ):ac:=let l:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));AA AC (let n:=CC a.lo b.lo;let o:=CC a.hi b.hi;let m:=xor n o;let f:=CB s r;let g:=CB f m;AA (AA (AA (AA AC (Am j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (B9 j e d i ws a b b f p q h tt l n o m) (CD (CB g b.s1) j)) kb)) AB (AA AC (AA AC (B9 j e d i ws a b a f p q h tt l n o m) (CD (CB g a.s1) j)) ka)) AB (AA AC (J6 d i ws a b p q h tt l) (CD g j))) (CD (CC l e) e)
def o9 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d6) (tt:ℕ):ac:=let m:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));AA AC (let o:=CB a.lo b.lo;let p:=CB a.hi b.hi;let n:=xor o p;let f:=CB t s;let g:=CB f n;AA (AA (AA (AA AC (Ap j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (C0 j k e d i ws a b b f q r h tt m o p n) (CD (CB g b.s1) k)) kb)) AB (AA AC (AA AC (C0 j k e d i ws a b a f q r h tt m o p n) (CD (CB g a.s1) k)) ka)) AB (AA AC (J9 j d i ws a b q r h tt m) (CD g k))) (CD (CC m e) e)
def Bb (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d6) (tt:ℕ):ac :=
 AA
  (AA (D4 l e d pz h ws a b j f i k g tt)
       (P7 l e d pz h ws a b b j f i k g tt) kb)
  (AA (P7 l e d pz h ws a b a j f i k g tt)
       (o8 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Bf (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d6) (tt:ℕ):ac :=
 AA
  (AA (D7 i m e d pz h ws a b k f j l g tt)
       (P8 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (P8 i m e d pz h ws a b a k f j l g tt)
       (o9 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def Ag (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d6):ac :=
 let dA:=D4 s o k pz r ws
 let dO:=D7 v s o k pz r ws
 let m (a:J) (e:W J) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (dO a b h f e i g (CB a.tt b.tt))) AB (dA a b h f e i g (CC a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (CB h b.s1)) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (dO a b h f e i g tt) AC (CE tt ls))
      (AA (dO a b h f e i g (CB a.tt b.tt)) AB (dA a b h f e i g (CC a.tt b.tt)))
      (CD b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (dO a b h f e i g (CB a.tt b.tt))) AB (AA
      (AA
       (let tt:=CC a.tt b.tt;
        AA (dA a b h f e i g tt) AC (CE tt ls))
       AC (CE b.tt ls))
      (dA a b h f e i g (CC a.tt b.tt))
      (CD b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (CB h b.s1)) AB (let tt:=CB a.tt b.tt;
      AA (dO a b h f e i g tt) AC (CE tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CB h b.s1)) AB (dO a b h f e i g (CB a.tt b.tt))) AB (AA
      (let tt:=CC a.tt b.tt;
       AA (dA a b h f e i g tt) AC (CE tt ls))
      AC (CE b.tt ls)))
   l [] d
 AA
  (d6.rec (motive:=fun _=>ac) AC
   (fun a _ _ j _ =>
    AA
     (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (CB d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (CE a.tt ls))
         (m a e j d)
         (CD a.tt ls)))
      l1 [] 0)
     (AA (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (CB d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (CE a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (CD a.tt ls))
   l1)
  (d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (CB d a.s1)) AB (m a e j d))
   l1 [] 0)
  (CD ls 0)
def E9 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d6):ac :=
 AA
  (let ck (w:J):=CD (CC (sub pz w.c) h) h
   let drA:=D4 m h e pz l ws
   let drO:=D7 n m h e pz l ws
   let doA:=Bb m h e pz l ws
   let doO:=Bf n m h e pz l ws
   t4 ws 0 0 fun _ d =>
   Ay (xor m d) ws
    (Bd pz h ws fun _ p=>w6 ls doA doO p)
    (fun v1 =>
     w6 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (CD b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (CD a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (CD b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (CD a.tt v1))
      l1d)
    (fun v1 v2 =>
     w6 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (CD b.tt v2))
        (CD a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (CD b.tt v2))
        (CD a.tt v1))
      l1d)
    (Ag n m h e ls pz l ws l1d))
  (Bd pz h ws fun _ p =>
   w6 ls (o8 m h e pz AB l ws) (o9 n m h e pz AB l ws) p)
  (CD o m)
def I4 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d6) (tt:ℕ):ac :=
 let l:=CC a.lo b.lo
 let o:=CC a.hi b.hi
 let f:=xor l o
 let d:=CB u p
 AA AC
  (let i:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc))
   AA AC
    (let h:=CC l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j4 e tt l o h f n a b fun nw =>
        i7 t (l5 k) fun m=>i7 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (CF i 1))
       (n5 tt ws))
      (O7 j h f n q t k))
     (AA (CD (CB d n) j) AB (CD (CB d h) j)))
    (CD (CC i g) g))
  (CD (CB d f) j)
def I6 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d6) (tt:ℕ):ac :=
 let l:=CB a.lo b.lo
 let o:=CB a.hi b.hi
 let f:=xor l o
 let d:=CB v p
 AA AC
  (let i:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc))
   AA AC
    (let h:=CC l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j5 e tt l o h f n a b fun nw =>
        i7 t (l5 k) fun m=>i7 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (CF i 1))
       (n6 u tt ws))
      (O7 j h f n q t k))
     (AA (CD (CB d n) j) AB (CD (CB d h) j)))
    (CD (CC i g) g))
  (CD (CB d f) j)
def Aw (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e7):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=CC x i
  let w:=CB (CB u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA AC
    (AA
     (j4 g tt x z1 j i q a b fun nw=>i7 p (m0 f) fun m=>i7 o m fun r=>k nw r)
     (j5 g tt x z1 j i q a b fun nw=>i7 p (m0 f) fun m=>i7 o m fun r=>k nw r)
     z0)
    (AA (n5 tt ws) (n6 zc tt ws) z0)
  AA
   (AA
    (AA AC
     (let y:=sub e b.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun y _=>v nw.tt y (nw::b::r)) (CF y 1)) (CD (CC y d) d))
     (CD (CB w b.s0) s))
    AB
    (AA AC
     (let z:=sub e a.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun z _=>v nw.tt z (nw::a::r)) (CF z 1)) (CD (CC z d) d))
     (CD (CB w a.s0) s)))
   AB
   (let h:=CB t l
    AA AC
     (let q:=xor i j
     AA AC
      (AA AC
       (z2 q fun nw r=>AD (motive:=fun _=>ac) AC (fun e _=>v nw.tt e (nw::r)) (CF e 1))
       (Ad s j i q o p f))
      (AA (CD (CB h q) s) AB (CD (CB h j) s)))
     (CD (CB h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (CC a.lo b.lo) (CC a.hi b.hi)) (CD (CC e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (CB a.lo b.lo) (CB a.hi b.hi)) (CD (CC e d) d)
 A3 ls za zb l2
def K4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d6):ac :=
 AA
  (w6 ls (fun a _ b _=>I4 h e d pz f ws a b)
          (fun a _ b _=>I6 i h e d pz f ws a b) j)
  (Bg ws fun _ l2=>Aw i h e d ls pz f ws l2)
  (CD g h)
def K5 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e7):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e7) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=CB (CB t i) q;
   let u (k:J->W J->ac):ac :=
    AA AC
     (let x:=CC h q;
      let z0:=xor q x;
       AA
        (j4 g tt h l x q z0 a b fun nw =>
         i7 p (m0 f) fun m=>i7 o m fun r=>k nw r)
        (j5 g tt h l x q z0 a b fun nw =>
         i7 p (m0 f) fun m=>i7 o m fun r=>k nw r)
        w)
     (AA (n5 tt ws) (n6 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (l7 v (nw::a::b::r)))
        z)
      (CD (CC s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (CD (CC z1 d) d))
     (CD (CB n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (CD (CC z2 d) d))
     (CD (CB n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (CD n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (CB (CC a.a b.nc) (CC b.a a.nc));
   AA AC
    (let h:=CC a.lo b.lo;let l:=CC a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (CD (CC e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e7) (tt:ℕ):ac :=
  let e:=sub pz (CB (CC a.b b.nc) (CC b.b a.nc));
   AA AC
    (let h:=CB a.lo b.lo;let l:=CB a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (CD (CC e d) d)
 A3 ls y za l2
def R2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let d:=CG nk;AA (AA AC (R9 ws fun h l0=>AA AC (AA (Q8 j k g e d sz ls pz f ws l0 [] 0) (J1 j k g e ls pz f ws l0 [] 0) (CD sz (CG d))) (CD h k)) (CE sz (CG d))) AB (v0 i ws)
def R7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let e:=CG nk;AA (AA AC (AA (AA (AA (Bg ws fun d l2=>AA (C1 h j g d ls pz AB i ws ws []) AB (K5 h j g f ls pz (CD (CG (CG sz)) e) k ws l2)) (As ws fun d l1d=>AA (C1 h j g d ls pz AB i ws ws []) AB (E9 h j g f d ls pz k ws l1d)) (CD (CG sz) e)) (As ws fun d m=>AA (C1 h j g d ls pz AC i ws ws []) AB (K4 h j g f d ls pz k ws m)) (CD sz e)) (R9 ws fun d l0=>AA AC (J1 h j g f ls pz i ws l0 [] 0) (CD d j)) (CD sz (CG e))) (CE sz (CG e))) AB (v0 l ws)
def w5 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=CH g 5;AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v0 d ws,fun _ _ ws=>v0 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 AC d f ws,fun _ _ ws=>v4 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y7 AC h d f ws,fun _ _ ws=>y7 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(R2 h d i g e (CG (CG k2)) ih0,R7 h d i g e (CG (CG k2)) ih0 ih1)) ih) k1) k)
def k9 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w5 g d e h f k).2 ls pz ws else (w5 g d e h f k).1 ls pz ws
lemma P5 (f e g h d k:ℕ) :
  w5 f e g h d (k+3) =
   (R2 f e h d (CH d 5) (k+2)
    (w5 f e g h d (k+2)).1,
    R7 f e h d (CH d 5) (k+2)
    (w5 f e g h d (k+2)).1
    (w5 f e g h d (k+2)).2):=by
 rfl
def A6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g8:=if chkT then (if CD (d4 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l7 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k5 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g8 :=
 let tt:=if h then CB a.tt b.tt else CC a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (CB (CC a.b b.nc) (CC b.b a.nc))
       else sub pz (CB (CC a.a b.nc) (CC b.a a.nc))
 if !CD (CC l f) f then [] else
 if !(if h then n6 v tt ws else n5 tt ws) then [] else
 let x:=if h then CC a.a b.a else CB a.a b.a
 let y:=if h then CB a.b b.b else CC a.b b.b
 let zc:=CB x y
 let k:=CH f 5
 let znc:=xor k zc
 let p:=if h then CB a.lo b.lo else CC a.lo b.lo
 let q:=if h then CB a.hi b.hi else CC a.hi b.hi
 let m:=xor p q
 let j:=CC p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=CB pmCut (d4 d u)
 let i:=CB other (if d then m else j)
 (if CE (sub sz 1) e&&CD i g &&
   (!(d&&CD sz e)||(CD (CB other j) g||CD (CB other n) g))
  then A6 g AC (d&&CD sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if CE sz e&&CD (CC t f) f &&
   ((d&&CD sz e)||CD (CB i sa) g) &&
   (!(d&&CD (CG sz) e)||A8 g other j n a.s0 a.a0)
  then A6 g (d&&CD sz e) (d&&CD (CG sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if CE sz e&&CD (CC s f) f &&
   ((d&&CD sz e)||CD (CB i sb) g) &&
   (!(d&&CD (CG sz) e)||A8 g other j n b.s0 b.a0)
  then A6 g (d&&CD sz e) (d&&CD (CG sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if CE (CG sz) e&&CD (CC o f) f
  then A6 g (d&&CD (CG sz) e) (d&&CD (CG (CG sz)) e) tt o (nw::a::b::r) else [])
def k6 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g8
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e8 d b
  let r:=e6 j k g
  k5 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  k5 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k6 h i f d e sz ls pz ws a sa j g (b::k) (CB pmCut sb)
def i6 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g8
 | [],_,_=>[]
 | a::DN,h,preCut =>
  let sa:=e8 d a
  k6 g i f d e sz ls pz ws a sa h DN [] preCut ++
  i6 g i f d e sz ls pz ws DN (a::h) (CB preCut sa)
def E2 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g8 :=
 let tt:=xor h a.tt
 if !A7 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !CD (CC i d) d then [] else
 if !t5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=CB (CB f (d4 AC k)) a.a0
 (if CE sz e&&CD baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if CE (CG sz) e&&CD (CC j d) d&&CD (CB baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g8
 | [],_,_=>[]
 | a::DO,h,d =>
  E2 g i f e sz ls pz ws a d (h.reverse++DO) DO ++
  v5 g i f e sz ls pz ws DO (a::h) (CB d a.s0)
def v3 (f g e nk:ℕ) (p:ac×g8):W (ac×g8) :=
 let sz:=g7 p.2.ws
 let d:=CG nk
 if !p.1||CD sz (CG d) then
  if CD (d4 AC p.2.ws) g then
   (i6 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (i6 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m3 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g8->ac) :
  (A6 d chkT chkS ls pz c).any f =
   if chkT then (CD (d4 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l7 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A6;cases chkT<;>cases chkS<;>cases CD (d4 AC c) d<;>cases l7 d c<;>simp
lemma O9 (nw a b:J) (e f d:W J) :
  d4 AC (nw::a::b::e6 e f d) =
   CB (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e6,m5,o4,z6,Ai,e8,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 AC e).testBit r<;>cases (d4 AC f).testBit r<;>cases (d4 AC d).testBit r<;>rfl
lemma z4 (nw a:J) (e f d:W J) :
  d4 AC (nw::a::e6 e f d) =
   CB (CB (CB (CB (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e6,m5,o4,z6,Ai,e8,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 AC e).testBit r<;>cases (d4 AC f).testBit r<;>cases (d4 AC d).testBit r<;>rfl
lemma dT (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA AC
   (I7 l e (CH e 5) pz j ws a b k (b4 f) m n (q8 f) (CC a.tt b.tt))
   (i4 ls a.tt b.tt (CC a.tt b.tt))) =
  (k5 o l e AC d (CG d) ls pz ws a b a.s0 b.s0 k (e6 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold I7 j4 k5 e6;simp only[g4,k7,Z9,m5,al,ae,↓reduceIte];have hble0:CE (sub (CG d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:CE (CG d) d=AC:=by
  cases h:CE (CG d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:CE (CG (CG d)) d=AC:=by
  cases h:CE (CG (CG d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (CC a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases CD (CB (CB k (d4 AC f)) (CC (CC a.lo b.lo) (xor (CC a.lo b.lo) (CC a.hi b.hi)))) l
   . cases CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e <;>
     cases n5 (CC a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n5 (CC a.tt b.tt) ws<;>simp[i,g,m4]
lemma eA (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA AC
   (J0 g m e (CH e 5) pz k ws a b l (b4 f) n o (q8 f) (CB a.tt b.tt))
   (i4 ls a.tt b.tt (CB a.tt b.tt))) =
  (k5 g m e AC d (CG d) ls pz ws a b a.s0 b.s0 l (e6 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J0 j5 k5 e6;simp only[g4,k7,Z9,m5,al,ae,↓reduceIte];have hble0:CE (sub (CG d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:CE (CG d) d=AC:=by
  cases h:CE (CG d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:CE (CG (CG d)) d=AC:=by
  cases h:CE (CG (CG d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (CB a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases CD (CB (CB l (d4 AC f)) (CC (CB a.lo b.lo) (xor (CB a.lo b.lo) (CB a.hi b.hi)))) m
   . cases CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e <;>
     cases n6 g (CB a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n6 g (CB a.tt b.tt) ws<;>simp[j,i,m4]
lemma P9 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   J1 i l d (CH d 5) ls pz f ws (q8 m) g n =
    (i6 i l d AC e (CG e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (CB j b.s0)) AB (h7 (CB a.tt b.tt) fun tt=>AA AC (J0 i l d (CH d 5) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt))) AB (h7 (CC a.tt b.tt) fun tt=>AA AC (I7 l d (CH d 5) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k6 i l d AC e (CG e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h7 (CB a.tt b.tt) fun tt=>AA AC (J0 i l d (CH d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i4 ls a.tt b.tt tt))) AB (h7 (CC a.tt b.tt) fun tt=>AA AC (I7 l d (CH d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i4 ls a.tt b.tt tt))=_;rw[f0,f0,ih];simp only[k6,e8,aq];rw[Bool.or_assoc];congr 1
   . rw[f4];simpa only[e6,bd] using dT i l d e ls pz f ws a b j g k h
   . congr 1;rw[f4];simpa only[e6,bd] using eA i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold J1
  change AA (motive:=fun _=>ac) (J1 i l d (CH d 5) ls pz f ws (q8 q) (a::g) (CB n a.s0)) AB _=_;rw[f0,ih];simp only[i6,e8,aq];congr 1;exact o a g q [] n
lemma Gs (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   Q8 h o d (CH d 5) e sz ls pz l ws (q8 r) i n =
    (i6 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:CE (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:CE sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA AC
    (h7 (sub pz (if g then CB (CC a.b b.nc) (CC b.b a.nc) else CB (CC a.a b.nc) (CC b.a a.nc))) fun m =>
     AA AC
      (h7 (if g then CB a.lo b.lo else CC a.lo b.lo) fun p =>
       h7 (if g then CB a.hi b.hi else CC a.hi b.hi) fun q =>
        E3 h o d (CH d 5) e sz pz l ws g a b j (b4 f) i k (q8 f)
         (if g then CB a.tt b.tt else CC a.tt b.tt) m p q)
      (CD (CC m d) d))
    (i4 ls a.tt b.tt (if g then CB a.tt b.tt else CC a.tt b.tt))) =
   (k5 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e6 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E3 j4 j5 k5 e6
  simp only[f4,g4,A5,k7,Z9,m5,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i4 ls a.tt b.tt (CC a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n5 (CC a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
  . cases i4 ls a.tt b.tt (CB a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n6 h (CB a.tt b.tt) ws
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
  conv_lhs=>unfold Q8
  change AA (motive:=fun _=>ac) (Q8 h o d (CH d 5) e sz ls pz l ws (q8 u) (a::i) (CB n a.s0)) AB _=_;rw[f0,ih];simp only[i6,e8,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o2.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (CB j b.s0)) AB (h7 (CB a.tt b.tt) fun tt =>
        AA AC
         (h7 (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) fun m =>
          AA AC
           (h7 (CB a.lo b.lo) fun p=>h7 (CB a.hi b.hi) fun q =>
            E3 h o d (CH d 5) e sz pz l ws AB a b j t i k f tt m p q)
           (CD (CC m d) d))
         (i4 ls a.tt b.tt tt))) AB (h7 (CC a.tt b.tt) fun tt =>
        AA AC
         (h7 (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) fun m =>
          AA AC
           (h7 (CC a.lo b.lo) fun p=>h7 (CC a.hi b.hi) fun q =>
            E3 h o d (CH d 5) e sz pz l ws AC a b j t i k f tt m p q)
           (CD (CC m d) d))
         (i4 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k6 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h7 (CB a.tt b.tt) _)) AB (h7 (CC a.tt b.tt) _)=_;rw[f0,f0,ih2];simp only[k6,e8,aq,bd];congr 1
    . rw[f4];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e6] at hF;exact hF
    . congr 1;rw[f4];have hT:=v AB a b j i k f;simp only[↓reduceIte,e6] at hT;exact hT
  exact z u [] n
lemma Ak (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=CE (CG sz) f) :
  ∀ o g,
   C1 i l e j ls pz d k ws o g=AB ->
    (v5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:CE sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (C1 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[f0,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold E2;simp only[Az,g4,k7,m5] at h1
    by_cases hw:CD (CB j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A7 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:CD (CC (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t5 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,A5,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m3,List.any_cons,bc,bq,p,ak,
             <- u,m5,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:CD (CB (CB (d4 AC g) (d4 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:CD (CC (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:CD (CB (CB (CB (d4 AC g) (d4 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b4 (a::g)=CB (b4 g) a.s0:=by
     change a.s0|||b4 g=b4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev G9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (DJ DK:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DI DH DO ih mid DJ DK =>
   AA (AA (ih (b::mid) (CB DJ b.s1) (CB DK b.s0)) AB (h7 (CB a.tt b.tt) fun tt=>doOr a b DJ DI DK DH pre mid DO tt)) AB (h7 (CC a.tt b.tt) fun tt=>doAnd a b DJ DI DK DH pre mid DO tt)) l mid DJ DK
abbrev N2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (DJ DK:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DI DH DO ih mid DJ DK =>
   AA (ih (b::mid) (CB DJ b.s1) (CB DK b.s0)) AB (AA
    (h7 (CB a.tt b.tt) fun tt=>AA (doOr a b DJ DI DK DH pre mid DO tt) AC (CE tt ls))
    (AA (h7 (CB a.tt b.tt) fun tt=>doOr a b DJ DI DK DH pre mid DO tt) AB (h7 (CC a.tt b.tt) fun tt=>doAnd a b DJ DI DK DH pre mid DO tt))
    (CD b.tt ls))) l mid DJ DK
abbrev N1 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (DJ DK:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DI DH DO ih mid DJ DK =>
   AA (AA (ih (b::mid) (CB DJ b.s1) (CB DK b.s0)) AB (h7 (CB a.tt b.tt) fun tt=>doOr a b DJ DI DK DH pre mid DO tt)) AB (AA
    (AA (h7 (CC a.tt b.tt) fun tt=>AA (doAnd a b DJ DI DK DH pre mid DO tt) AC (CE tt ls)) AC (CE b.tt ls))
    (h7 (CC a.tt b.tt) fun tt=>doAnd a b DJ DI DK DH pre mid DO tt) (CD b.tt ls))) l mid DJ DK
abbrev K7 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (DJ DK:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DI DH DO ih mid DJ DK =>
   AA (ih (b::mid) (CB DJ b.s1) (CB DK b.s0)) AB (h7 (CB a.tt b.tt) fun tt=>AA (doOr a b DJ DI DK DH pre mid DO tt) AC (CE tt ls))) l mid DJ DK
abbrev K6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (a:J) (pre:W J) (l:e7) (mid:W J) (DJ DK:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DI DH DO ih mid DJ DK =>
   AA (AA (ih (b::mid) (CB DJ b.s1) (CB DK b.s0)) AB (h7 (CB a.tt b.tt) fun tt=>doOr a b DJ DI DK DH pre mid DO tt)) AB (AA (h7 (CC a.tt b.tt) fun tt=>AA (doAnd a b DJ DI DK DH pre mid DO tt) AC (CE tt ls)) AC (CE b.tt ls))) l mid DJ DK
abbrev S1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (DF DG:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ DN ih pre DF DG=>AA (ih (a::pre) (CB DF a.s1) (CB DG a.s0)) AB (G9 doAnd doOr a pre DN [] DF DG)) l pre DF DG
abbrev S2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (DF DG:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ DN ih pre DF DG =>
   AA (ih (a::pre) (CB DF a.s1) (CB DG a.s0)) AB (AA
    (AA (N1 ls doAnd doOr a pre DN [] DF DG) (N2 ls doAnd doOr a pre DN [] DF DG) (CE a.tt ls))
    (G9 doAnd doOr a pre DN [] DF DG) (CD a.tt ls))) l pre DF DG
abbrev S3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac) (l:e7) (pre:W J) (DF DG:ℕ):ac :=
 e7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre DF DG =>
   AA (ih (a2::pre) (CB DF a2.s1) (CB DG a2.s0)) AB (AA (K6 ls doAnd doOr a2 pre rest2 [] DF DG) (K7 ls doOr a2 pre rest2 [] DF DG) (CE a2.tt ls))) l pre DF DG
lemma Q2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (CC a.tt b.tt)=AB ->
   p a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) (CC a.tt b.tt)=AB ->
   (k5 v z o AB k sz ls pz ws a b a.s1 b.s1 (CB (c7 d) (c7 e)) (e6 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (CB a.tt b.tt)=AB ->
   u a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) (CB a.tt b.tt)=AB ->
   (k5 v z o AB k sz ls pz ws a b a.s1 b.s1 (CB (c7 d) (c7 e)) (e6 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  A3 ls p u (f5 ws)=AB ->
   (i6 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:J) (xs:W J),CB (c7 xs) x.s1=c7 (x::xs):=fun x xs=>by
  change c7 xs|||x.s1=x.s1|||c7 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),CB (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),CB (CB (c7 d) (c7 e)) b.s1=CB (c7 d) (c7 (b::e)):=fun d e b=>by
  change (c7 d|||c7 e)|||b.s1=c7 d|||(b.s1|||c7 e);rw[bk,bl (c7 e) b.s1]
 have q:∀ (d e:W J) (b:J),CB (CB (b4 d) (b4 e)) b.s0=CB (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,CE x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A3;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   G9 p u a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB ->
   (k6 v z o AB k sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h7 (CB a.tt b.tt) fun tt=>u a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) tt)) AB (h7 (CC a.tt b.tt) fun tt=>p a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) tt)=AB at h;rw[f0,f0,f4,f4,af,af] at h;simp only[k6,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   N2 ls p u a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB ->
   (k6 v z o AB k sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[k6,e8,aq,af];rcases h with h1 | h2
   . simp only[f4,g4,A5] at h1
     by_cases za:CD b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:CE (CB a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   N1 ls p u a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB ->
   (k6 v z o AB k sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f0,f0,af,af] at h;simp only[k6,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g4] at h1
     by_cases za:CD b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:CE b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:CE (CC a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < CB a.tt b.tt:=lt_of_lt_of_le zh (Af a.tt b.tt);exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K7 ls u a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB ->
   (k6 v z o AB k sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[k6,e8,aq,af];rcases h with h1 | h2
   . simp only[f4,g4] at h1
     cases n:CE (CB a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K6 ls p u a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB ->
   (k6 v z o AB k sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f0,f0,af,af] at h;simp only[k6,e8,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g4] at h1
     cases zi:CE b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:CE (CC a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < CB a.tt b.tt:=lt_of_lt_of_le zh (Af a.tt b.tt);exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   S1 p u (f5 g) d (c7 d) (b4 d)=AB ->
   (i6 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i6,e8,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   S2 ls p u (f5 g) d (c7 d) (b4 d)=AB ->
   (i6 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i6,e8,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     by_cases zc:CD a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g4] at h1
       cases n:CE a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   S3 ls p u (f5 g) d (c7 d) (b4 d)=AB ->
   (i6 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f0,af] at h;simp only[i6,e8,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     cases n:CE a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g4] at h
 by_cases h0:CD ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (CD a.tt ls)=AB at h;rw[g4] at h
    by_cases zc:CD a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[f0,af] at h;simp only[i6,e8,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:CB 0 a.s1=c7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma P4 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k5 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (CB (c7 d) (c7 e)) (e6 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (CC a.tt b.tt)=AB /\
   q a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) (CC a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k5 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (CB (c7 d) (c7 e)) (e6 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (CB a.tt b.tt)=AB /\
   w a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) (CB a.tt b.tt)=AB) :
  (i6 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   A3 ls q w (f5 ws)=AB:=by
 have n:∀ (x:J) (xs:W J),CB (c7 xs) x.s1=c7 (x::xs):=fun x xs=>by
  change c7 xs|||x.s1=x.s1|||c7 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),CB (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),CB (CB (c7 d) (c7 e)) b.s1=CB (c7 d) (c7 (b::e)):=fun d e b=>by
  change (c7 d|||c7 e)|||b.s1=c7 d|||(b.s1|||c7 e);rw[bk,bl (c7 e) b.s1]
 have r:∀ (d e:W J) (b:J),CB (CB (b4 d) (b4 e)) b.s0=CB (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->CE x y=AC:=by
  intro x y h;cases hb:CE x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A3;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k6 z z2 p AB l sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   G9 q w a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k6,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h7 (CB a.tt b.tt) fun tt=>w a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) tt)) AB (h7 (CC a.tt b.tt) fun tt=>q a b (CB (c7 d) (c7 e)) (c7 f) (CB (b4 d) (b4 e)) (b4 f) d e (f5 f) tt)=AB;rw[f0,f0,f4,f4,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k6 z z2 p AB l sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   N2 ls q w a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k6,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g4,A5];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o7 _ _ _ _).mp z0;have zm:CC a.tt b.tt<=ls:=le_trans (Ab a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f4,g4,A5];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:CD b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < CB a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k6 z z2 p AB l sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   N1 ls q w a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k6,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f0,f0,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g4];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:CD b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < CC a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Gl a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k6 z z2 p AB l sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   K7 ls w a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k6,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o7 _ _ _ _).mp (zf a b d e f m h1).1;have zm:CC a.tt b.tt<=ls:=le_trans (Ab a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f4,g4];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < CB a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k6 z z2 p AB l sz ls pz ws a a.s1 d g e (CB (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   K6 ls q w a d (f5 g) e (CB (c7 d) (c7 e)) (CB (b4 d) (b4 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k6,e8,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f0,f0,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < CC a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Gl a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i6 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S1 q w (f5 g) d (c7 d) (b4 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i6,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i6 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S2 ls q w (f5 g) d (c7 d) (b4 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i6,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g4]
     by_cases zj:CD a.tt ls=AB
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:CE a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i6 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S3 ls q w (f5 g) d (c7 d) (b4 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i6,e8,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f0,af];rcases h with h1 | h2
   . left;have zg:c7 d=CB (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b4 d=CB (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:CE a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g4]
 by_cases h0:CD ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (CD a.tt ls)=AB;rw[g4]
    by_cases zj:CD a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[f0,af];simp only[i6,e8,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:CB 0 a.s1=c7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma P6 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d6->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e7->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c7 h) d e (f6 ck h) tt =
   fAnd a b f (c7 h) (CB (b4 d) (b4 e)) (b4 h) d e (f5 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c7 h) d e (f6 ck h) tt =
   fOr a b f (c7 h) (CB (b4 d) (b4 e)) (b4 h) d e (f5 h) tt)
  (ws:W J) :
  w6 ls n o (f6 ck ws)=A3 ls fAnd fOr (f5 ws):=by
 have m:∀ (x:J) (xs:W J),CB (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),CB (CB (b4 d) (b4 e)) b.s0=CB (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=CB (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d6):=d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CB f b.s1)) AB (o a ka b kb f j d e h (CB a.tt b.tt))) AB (n a ka b kb f j d e h (CC a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d6):=d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (CB f b.s1)) AB (AA (let tt:=CB a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (CE tt ls)) (AA (o a ka b kb f j d e h (CB a.tt b.tt)) AB (n a ka b kb f j d e h (CC a.tt b.tt))) (CD b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d6):=d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CB f b.s1)) AB (o a ka b kb f j d e h (CB a.tt b.tt))) AB (AA (AA (let tt:=CC a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (CE tt ls)) AC (CE b.tt ls)) (n a ka b kb f j d e h (CC a.tt b.tt)) (CD b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d6):=d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (CB f b.s1)) AB (let tt:=CB a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (CE tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d6):=d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CB f b.s1)) AB (o a ka b kb f j d e h (CB a.tt b.tt))) AB (AA (let tt:=CC a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (CE tt ls)) AC (CE b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f6 ck g) e f=G9 fAnd fOr a d (f5 g) e f (CB (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f6,f5,G9] at ih ⊢;rw[hA,hO,k,ih (b::e) (CB f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f6 ck g) e f=N2 ls fAnd fOr a d (f5 g) e f (CB (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f6,f5,N2] at ih ⊢;rw[hA,hO,k,ih (b::e) (CB f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f6 ck g) e f=N1 ls fAnd fOr a d (f5 g) e f (CB (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f6,f5,N1] at ih ⊢;rw[hA,hO,k,ih (b::e) (CB f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f6 ck g) e f=K7 ls fOr a d (f5 g) e f (CB (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f6,f5,K7] at ih ⊢;rw[hO,k,ih (b::e) (CB f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f6 ck g) e f=K6 ls fAnd fOr a d (f5 g) e f (CB (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f6,f5,K6] at ih ⊢;rw[hA,hO,k,ih (b::e) (CB f b.s1)];rfl
 have t:∀ g d i,d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (CB i a.s1)) AB (iF a ka d l [] i)) (f6 ck g) d i=S1 fAnd fOr (f5 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,S1];rw[q,m,<- w d,ih (a::d) (CB i a.s1)]
 have s:∀ g d i,d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (CB i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (CE a.tt ls)) (iF a ka d l [] i) (CD a.tt ls))) (f6 ck g) d i=S2 ls fAnd fOr (f5 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,S2];rw[z,y,q,m,<- w d,ih (a::d) (CB i a.s1)]
 have r:∀ g d i,d6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (CB i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (CE a2.tt ls))) (f6 ck g) d i=S3 ls fAnd fOr (f5 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f6,f5,S3];rw[v,u,m,<- w d,ih (a2::d) (CB i a2.s1)]
 unfold w6 A3;dsimp only
 cases CD ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (CD a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B5 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d6) (tt:ℕ) :
  D4 j e d pz h ws a b i f k l g tt =
  o8 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold D4 o8;dsimp only
 cases CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e <;>
 cases CD (CB (CB i f) (xor (CC a.lo b.lo) (CC a.hi b.hi))) j<;>simp[g4]
lemma B6 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d6) (tt:ℕ) :
  D7 i k e d pz h ws a b j f l m g tt =
  o9 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold D7 o9;dsimp only
 cases CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e <;>
 cases CD (CB (CB j f) (xor (CB a.lo b.lo) (CB a.hi b.hi))) k<;>simp[g4]
lemma D9 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d6) (tt:ℕ) :
  Bb l e d pz h ws a ka b kb j f i k g tt =
  o8 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Bb
 cases ka<;>cases kb
 . exact B5 ..
 . simp[P7,o8,g4]
 . simp[P7,o8,g4]
 . rfl
lemma E1 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d6) (tt:ℕ) :
  Bf i m e d pz h ws a ka b kb k f j l g tt =
  o9 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Bf
 cases ka<;>cases kb
 . exact B6 ..
 . simp[P8,o9,g4]
 . simp[P8,o9,g4]
 . rfl
lemma Gi (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d6) :
  Ag g h e d ls pz f ws l1 =
  w6 ls (fun a _ b _=>D4 h e d pz f ws a b)
         (fun a _ b _=>D7 g h e d pz f ws a b) l1:=by
 unfold Ag w6;rfl
lemma Z0 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d6} {tt:ℕ} :
  o8 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  o8 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold o8;dsimp only
 cases CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
lemma Z1 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d6} {tt:ℕ} :
  o9 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  o9 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold o9;dsimp only
 cases CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
abbrev e0 (DD:ℕ) (DE:ac) (a b:J):J :=
 let tt:=if DE then CB a.tt b.tt else CC a.tt b.tt
 let lo:=if DE then CB a.lo b.lo else CC a.lo b.lo
 let hi:=if DE then CB a.hi b.hi else CC a.hi b.hi
 let s1:=xor lo hi
 let s0:=CC lo s1
 let a0:=xor s1 s0
 let xa:=if DE then CC a.a b.a else CB a.a b.a
 let yb:=if DE then CB a.b b.b else CC a.b b.b
 let zc:=CB xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (CH DD 5) zc⟩
abbrev z8 (cell DM DD maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (DE:ac) (a b:J) (pre mid DO:W J):ac :=
 h7 (sub pz (if DE then CB (CC a.b b.nc) (CC b.b a.nc) else CB (CC a.a b.nc) (CC b.a a.nc))) fun DL =>
  AA AC
   (h7 (if DE then CB a.lo b.lo else CC a.lo b.lo) fun zlo =>
    h7 (if DE then CB a.hi b.hi else CC a.hi b.hi) fun zhi =>
    h7 (xor zlo zhi) fun zs1 =>
    h7 (CB (CB (CB (c7 pre) (c7 mid)) (c7 DO)) zs1) fun baseZ =>
     let tt:=if DE then CB a.tt b.tt else CC a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA AC (h7 (CC zlo zs1) fun zs0=>h7 (xor zs1 zs0) fun za0=>AA (j4 (CH DD 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i7 mid (m0 (f5 DO)) fun m=>i7 pre m fun r=>k nw r) (j5 (CH DD 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i7 mid (m0 (f5 DO)) fun m=>i7 pre m fun r=>k nw r) DE) (AA (n5 tt ws) (n6 cell tt ws) DE)
     AA (AA (AA (h7 (sub (sub DL a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (l7 DM (nw::a::b::r))) (CD (CG (CG sz)) maxNext)) (CD (CC pzab DD) DD)) AB (AA AC (h7 (sub DL b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (CD (CC pzb DD) DD)) (CD (CB baseZ b.s1) DM))) AB (AA AC (h7 (sub DL a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (CD (CC pza DD) DD)) (CD (CB baseZ a.s1) DM))) AB (AA AC (mkC fun nw r=>next tt DL (nw::r)) (CD baseZ DM)))
   (CD (CC DL DD) DD)
lemma fV (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:CG sz=e) :
  E9 m j d (CH d 5) (b4 ws) ls pz l ws (f6 (fun _=>AC) ws)=AB ->
   (i6 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:CE (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:CE sz e=AB:=ble_eq.mpr (by omega);have z2:CE (CG sz) e=AB:=ble_eq.mpr (by omega);have ze:CD sz e=AC:=by cases h:CD sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:CD (CG sz) e=AB:=beq_eq.mpr zk;have zc:CD (CG (CG sz)) e=AC:=by cases h:CD (CG (CG sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i4 ls a.tt b.tt (if q then CB a.tt b.tt else CC a.tt b.tt)=AB ->
   (if q then o9 m j d (CH d 5) pz (CD (b4 ws) j) l ws
    a (CD (CC (sub pz a.c) d) d) b (CD (CC (sub pz b.c) d) d)
    (CB (c7 g) (c7 i)) (c7 f) g i (f6 ck' f) (CB a.tt b.tt)
    else o8 j d (CH d 5) pz (CD (b4 ws) j) l ws
    a (CD (CC (sub pz a.c) d) d) b (CD (CC (sub pz b.c) d) d)
    (CB (c7 g) (c7 i)) (c7 f) g i (f6 ck' f) (CC a.tt b.tt))=AB ->
   (k5 m j d AB e sz ls pz ws a b a.s1 b.s1 (CB (c7 g) (c7 i)) (e6 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o8,o9,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g0 h;rw[f0,f0,f0,af,af,af] at h;unfold k5
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j9]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1
     first | unfold J6 at h1 | unfold J9 at h1
     obtain ⟨hf,h1⟩:=g0 h1;simp only[j9] at hb
     (first | unfold j4 at h1 | unfold j5 at h1)
     simp only[k7,m6] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g0 h2;obtain ⟨hb,h2⟩:=g0 h2;simp only[j9] at hb
     first | unfold B9 at h2 | unfold C0 at h2
     obtain ⟨zh,h2⟩:=g0 h2;obtain ⟨u,h2⟩:=g0 h2;simp only[j9] at u;obtain ⟨r,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2
     (first | unfold j4 at h2 | unfold j5 at h2);simp only[k7,m6] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=z3 j (e0 d AC a b) a g i (f6 ck' f);simp only[e0,ae,↓reduceIte,m6] at hd;rw[hd] at r)
     | (have hd:=z3 j (e0 d AB a b) a g i (f6 ck' f);simp only[e0,↓reduceIte,m6] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g0 h3;obtain ⟨hb,h3⟩:=g0 h3;simp only[j9] at hb
     first | unfold B9 at h3 | unfold C0 at h3
     obtain ⟨zg,h3⟩:=g0 h3;obtain ⟨u,h3⟩:=g0 h3;simp only[j9] at u;obtain ⟨r,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3
     (first | unfold j4 at h3 | unfold j5 at h3);simp only[k7,m6] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=z3 j (e0 d AC a b) b g i (f6 ck' f);simp only[e0,ae,↓reduceIte,m6] at hd;rw[hd] at r)
     | (have hd:=z3 j (e0 d AB a b) b g i (f6 ck' f);simp only[e0,↓reduceIte,m6] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g0 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Am at h4 | unfold Ap at h4
     obtain ⟨z0,h4⟩:=g0 h4;obtain ⟨y,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j4 at h4 | unfold j5 at h4);simp only[k7,m6] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hc:=(O9 (e0 d AC a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(O9 (e0 d AB a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=CD (CC (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d6->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->o8 j d (CH d 5) pz (CD (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->o9 m j d (CH d 5) pz (CD (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   w6 ls fA fO (f6 ck' ws)=AB ->
    (i6 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[P6 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f6 ck' (m0 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f6 ck' (m0 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at z
  exact Q2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j6,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j6,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E9
 cases n:CD (b4 ws) j
 . rw[u7];dsimp only;rw[Gz]
   cases ws.filter (fun w=>!m7 (xor j (0|||(0&&&f7 ws)|||e4 ws)) w) with
   | nil =>
    rw[R1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E1];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CD a.tt u1.tt<;>cases hb:CD b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D9] at h;exact h) | (rw[B5] at h;exact Z0 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CD a.tt u1.tt<;>cases hb:CD b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E1] at h;exact h) | (rw[B6] at h;exact Z1 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CD a.tt u1.tt<;>cases hb:CD b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D9] at h;exact h) | (rw[B5] at h;exact Z0 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CD a.tt u1.tt<;>cases hb:CD b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E1] at h;exact h) | (rw[B6] at h;exact Z1 h))
     | cons u3 tl3 =>
      rw[Gi];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B5] at h;exact Z0 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact Z1 h)
 . rw[R1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma fU (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  K4 l j e (CH e 5) (b4 ws) ls pz k ws (f6 (fun _=>AC) ws)=AB ->
   (i6 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:CE (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:CE d d=AB:=ble_eq.mpr (le_refl _);have r:CE (CG d) d=AC:=by cases h:CE (CG d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:CD d d=AB:=beq_eq.mpr rfl;have v:CD (CG d) d=AC:=by cases h:CD (CG d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold K4
 cases CD (b4 ws) j
 . intro x
   rw[P6 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>I4 j e (CH e 5) pz k ws a b y p g i (f6 (fun _=>AC) (m0 f)) tt)
    (fun a b y p _ _ g i f tt=>I6 l j e (CH e 5) pz k ws a b y p g i (f6 (fun _=>AC) (m0 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at x
   refine Q2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[I4,I6] at h;simp only[j6] at h;obtain ⟨hb,h⟩:=g0 h;obtain ⟨z,h⟩:=g0 h;obtain ⟨m,h⟩:=g0 h;obtain ⟨n,h⟩:=g0 h;obtain ⟨hf,h⟩:=g0 h;simp only[j9] at hb m;rw[f0] at m
    (first | unfold j4 at h | unfold j5 at h);simp only[k7,m6] at h
    unfold k5
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j9,aq,bc,m3,m4,af,bq]
    first
    | (have hd:=O5 j (e0 e AC a b) g i (f6 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m6] at hd;rw[hd] at n)
    | (have hd:=O5 j (e0 e AB a b) g i (f6 (fun _=>AC) f);simp only[e0,↓reduceIte,m6] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[R6];unfold Aw;refine Q2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g0 h;rw[f0,af] at h;unfold k5
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j9]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g0 h1;simp only[j9] at hb;obtain ⟨m,h1⟩:=g0 h1;simp only[j9] at m;obtain ⟨n,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1
      (first | unfold j4 at h1 | unfold j5 at h1);simp only[k7,j6] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
      first
      | (have hd:=P2 j (e0 e AC a b) g i (f5 f);simp only[e0,ae,↓reduceIte,j6] at hd;rw[hd] at n)
      | (have hd:=P2 j (e0 e AB a b) g i (f5 f);simp only[e0,↓reduceIte,j6] at hd;rw[hd] at n)
      rw[f0] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f0,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g0 h2;obtain ⟨z1,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2
        (first | unfold j4 at h2 | unfold j5 at h2);simp only[k7,j6] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z4 (e0 e AC a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z4 (e0 e AB a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g0 h3;obtain ⟨z0,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3
        (first | unfold j4 at h3 | unfold j5 at h3);simp only[k7,j6] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z4 (e0 e AC a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z4 (e0 e AB a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma fW (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:CG sz < d) :
  K5 m n f (CH f 5) ls pz (CD (CG (CG sz)) d) k ws (f5 ws)=AB ->
   (i6 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:CE (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:CE sz d=AB:=ble_eq.mpr (by omega);have r:CE (CG sz) d=AB:=ble_eq.mpr (by omega);have w:CD sz d=AC:=by cases h:CD sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:CD (CG sz) d=AC:=by cases h:CD (CG sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i4 ls a.tt b.tt (if l then CB a.tt b.tt else CC a.tt b.tt)=AB ->
   z8 m n f d sz pz k ws l a b i j e=AB ->
   (k5 m n f AB d sz ls pz ws a b a.s1 b.s1 (CB (c7 i) (c7 j)) (e6 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z8,ae,↓reduceIte] at g h;rw[f4] at h;obtain ⟨z,h⟩:=g0 h;rw[f4,f4,f4,f4,f0,f0,f0,af,af,af] at h;unfold k5
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j9]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1;simp only[j9] at hb;rw[f4,f4] at h1;(first | unfold j4 at h1 | unfold j5 at h1);simp only[k7,j6] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g0 h2;simp only[j9] at hb;rw[f4] at h2;obtain ⟨y,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2;rw[f4,f4] at h2;(first | unfold j4 at h2 | unfold j5 at h2);simp only[k7,j6] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g0 h3;simp only[j9] at hb;rw[f4] at h3;obtain ⟨x,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3;rw[f4,f4] at h3;(first | unfold j4 at h3 | unfold j5 at h3);simp only[k7,j6] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f4] at h4;obtain ⟨q,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4;rw[f4,f4] at h4;(first | unfold j4 at h4 | unfold j5 at h4);simp only[k7,j6] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:CD (CG (CG sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g0 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold K5
 exact Q2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[z8,f4,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[z8,f4,↓reduceIte] using h))
lemma fJ (f i m g e k2:ℕ) (p:ac×g8) :
  k9 f i m g e (CG (CG (CG k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (v0 i p.2.ws||(v3 f g e (CG (CG k2)) p).any
    (fun q=>k9 f i m g e (CG (CG k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold k9 v3;simp only[s,ae,↓reduceIte,aj,an,P5];unfold R2;simp only[f0,R5,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g0 d;obtain ⟨o,d⟩:=g0 d;simp only[o,↓reduceIte,AP,bs]
     cases n:CD (g7 p.2.ws) (CG (CG (CG (CG k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=CG (CG (CG k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠CG (CG (CG (CG k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Gs f g e (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[P9 f g e (CG (CG (CG k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k9 v3;simp only[s,↓reduceIte,ai,ao,P5];unfold R7;simp only[f0,R5,R6,Gy,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g0 d;have hle_all:g7 p.2.ws<=CG (CG (CG (CG k2))):=ble_eq.mp r
     cases j:CD (g7 p.2.ws) (CG (CG (CG (CG k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AP,bs,af]
       have hneT:g7 p.2.ws≠CG (CG (CG (CG k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:CD (g7 p.2.ws) (CG (CG (CG k2)))
       . rw[l] at d
         have hne0:g7 p.2.ws≠CG (CG (CG k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:CD (CG (g7 p.2.ws)) (CG (CG (CG k2)))
         . rw[k] at d;rw[af] at d
           have hne1:CG (g7 p.2.ws)≠CG (CG (CG k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:CG (g7 p.2.ws) < CG (CG (CG k2)):=by omega
           rcases d with hb | hu
           . left;exact fW f g e (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Ak f g e (d4 AC p.2.ws) (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:CG (g7 p.2.ws)=CG (CG (CG k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact fV f g e (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m5] using hb)
           . right;exact Ak f g e (d4 AC p.2.ws) (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=CG (CG (CG k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact fU f g e (CG (CG (CG k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m5] using hb)
         . right
           have y:AC=CE (CG (g7 p.2.ws)) (CG (CG (CG k2))):=by
            cases x:CE (CG (g7 p.2.ws)) (CG (CG (CG k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Ak f g e (d4 AC p.2.ws) (CG (CG (CG k2))) (g7 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g0 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[P9 f g e (CG (CG (CG k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma cO (f d g i e k2:ℕ) (ps:W (ac×g8))
  (k:ps.all (fun p=>!v0 d p.2.ws)=AB)
  (j:(ps.flatMap (v3 f i e (CG (CG k2)))).all
   (fun q=>!k9 f d g i e (CG (CG k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!k9 f d g i e (CG (CG (CG k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v0 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:k9 f d g i e (CG (CG (CG k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=fJ f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (v3 f i e (CG (CG k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Gb (g d f h e k2:ℕ) (rs:W g8)
  (j:rs.all (fun s=>!v0 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>v3 g h e (CG (CG k2)) (AB,s))).all
   (fun q=>!k9 g d f h e (CG (CG k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!k9 g d f h e (CG (CG (CG k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=cO g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f8 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>CF x.c ih) ws
def x5 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&CE l.length (k+1)&&CD (CC (sub e (f8 l)) d) d&&CD (d4 (!CD l.length (k+1)) l) f&&(if CD l.length k then l7 f l else AB)
end FastEval
section Soundness
def K1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c9 x l<=1/\(c9 x l=1->P l)
structure d9 (M:ℕ) (DB:W (ℕ×ℕ)) (DC:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 DB w.tt
 hhi:w.hi=q9 DB w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:K1 w.a DC.length (fun l=>w.tt&&&(DC.getD l (0,0)).1=0)
 hb:K1 w.b DC.length (fun l=>w.tt&&&(DC.getD l (0,0)).1=(DC.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n8 DC.length^^^w.c
lemma n4 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d9 M e d w) :
  K1 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ r8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p4];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ax i g;refine ⟨h1,fun he=>(u5 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n3 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t0,r9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t0,r9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma w3 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t0,r9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma eO {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma gM {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n8 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,gI]
 . rw[ha.hhi,hb.hhi,gE]
 . refine ⟨r8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ax u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u0 ha.hb.1,fun l hl=>?_⟩;rw[u6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=R4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r4,uP (h2 he).1,vP (h2 he).2,cm]
lemma hH {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n8 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t1,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,gZ]
 . rw[ha.hhi,hb.hhi,gO]
 . refine ⟨u0 ha.ha.1,fun l hl=>?_⟩;rw[u6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=R4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t1,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ax u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t1];rcases h2 he with h | h
   . rw[uP h,bl,z5 (by rw[bn,cm])]
   . rw[vP h,z5 (by rw[bn,cm])]
lemma gN {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,gJ (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,gF (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t0,r9]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I9 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I9 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma eZ {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c9 pz l)
  (v:∀ l < e.length,c9 pz l<=62)
  (r:ac) :
  (if r then sub pz (CB (CC a.b b.nc) (CC b.b a.nc))
   else sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d9 M o e w->∀ l < e.length,¬(c9 w.a l=1/\c9 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Gx (Ac _) (n4 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Gx (Ac _) (n4 hb).1;have x:a.c < 64^e.length:=(n4 ha).1;have hbc_lt:b.c < 64^e.length:=(n4 hb).1
 have j:=Z2 e.length pz (a.c&&&b.c) m (u0 x) (fun l hl=>by
  rw[u6];have:=v l hl;have:=((n4 ha).2 l hl).1;have:=((n4 hb).2 l hl).1;have:=(R4 (by omega:c9 a.c l<=1) (by omega:c9 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=r8 (u0 ha.ha.1) (u0 hb.ha.1);have k:zc < 64^e.length:=r8 (r8 ha.ha.1 hb.ha.1) (u0 ha.hb.1)
   have f:∀ l < e.length,c9 d l<=1/\c9 d l+c9 (a.c&&&b.c) l=c9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eQ h1 h2 h3 h4 h5 h6
    have t:c9 a.nc l=1^^^(c9 a.a l|||c9 a.b l):=by
     rw[ha.hnc,ha.hc,J5,I1 _ _ hl,p4]
    have s:c9 b.nc l=1^^^(c9 b.a l|||c9 b.b l):=by
     rw[hb.hnc,hb.hc,J5,I1 _ _ hl,p4]
    have z:c9 a.c l=c9 a.a l|||c9 a.b l:=by rw[ha.hc,p4]
    have y:c9 b.c l=c9 b.a l|||c9 b.b l:=by rw[hb.hc,p4]
    simpa[d,zc,p4,u6,t,s,z,y] using u
   have i:=m1 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m1 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gk e.length _ _ i.1 h.1 (fun l hl=>by
    change c9 (pz - d) l=c9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=r8 (u0 ha.hb.1) (u0 hb.hb.1);have k:zc < 64^e.length:=r8 (u0 ha.ha.1) (r8 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c9 d l<=1/\c9 d l+c9 (a.c&&&b.c) l=c9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eX h1 h2 h3 h4 h5 h6
    have t:c9 a.nc l=1^^^(c9 a.a l|||c9 a.b l):=by
     rw[ha.hnc,ha.hc,J5,I1 _ _ hl,p4]
    have s:c9 b.nc l=1^^^(c9 b.a l|||c9 b.b l):=by
     rw[hb.hnc,hb.hc,J5,I1 _ _ hl,p4]
    have z:c9 a.c l=c9 a.a l|||c9 a.b l:=by rw[ha.hc,p4]
    have y:c9 b.c l=c9 b.a l|||c9 b.b l:=by rw[hb.hc,p4]
    simpa[d,zc,p4,u6,t,s,z,y] using u
   have i:=m1 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m1 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gk e.length _ _ i.1 h.1 (fun l hl=>by
    change c9 (pz - d) l=c9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma cR {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c9 (a.c&&&b.c) l<=c9 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u6,p4]
 . exact dH h1 h2 h3 h4
 . exact dU h1 h2 h3 h4
lemma gA (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma gL (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E4 (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fR (M p q a b z:ℕ) (hz:z ∈ e9 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[e9,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D3 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d9 M e i w)
  (h:j1 (e9 M) (g3 M) f nu zs (ws.map J.tt).toFinset) :
  d4 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=cG (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (gA M e[r].1 e[r].2) (gL M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[m8 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[m8 (k w hw)] at j;simp[hr] at j
lemma Z6 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d9 M d f w)
  (h:j1 (e9 M) (g3 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=cH (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (E4 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n3 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[n3 (i w hw)] at g;simp[hr] at g
lemma B7 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:j1 (e9 M) (g3 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 AC ws=2^d.length - 1:=by
 have f:=o6 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Z5 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (E4 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n3 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e8 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[n3 (l w hw)] at i;simp[hr] at i
lemma Y7 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j1 (e9 M) (g3 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o6 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Z5 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (E4 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E4 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases E4 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases fR M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o6 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Z5 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (E4 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Gd {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  l7 (2^e.length - 1) ws=AB:=by
 rw[J3,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,CC d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n3 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[m8 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=I2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=I2 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,CC d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[w3 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[m8 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=I2 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=I2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m7;rw[af]
   by_cases h1:CC d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[BZ];apply aw;intro r;rw[dY,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:CD (CC d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x4;simp only[s,↓reduceIte]
       by_cases t:CD (CC d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n3 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:CD (CC d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x4;simp only[t,↓reduceIte]
       by_cases s:CD (CC d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[w3 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x4 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x4 at n;split_ifs at n
       . rw[m8 (h w hw)] at n;simp[hr] at n
       . rw[w3 (h w hw)] at n;simp[hr] at n
       . rw[n3 (h w hw)] at n;simp[hr] at n
lemma Z3 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:j1 (e9 M) (g3 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l7 (2^f.length - 1) ws=AB:=by
 have g:=o6 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B7 hp m j h (Nat.le_refl _) (by omega);refine Gd ws j (ws.map J.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m2,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[n3 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Y7 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Gd ws j R S hR hS n q
lemma dZ {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:j1 (e9 M) (g3 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (CD (CB (d4 AB r) nw.s0) (2^d.length - 1) ||
   CD (CB (d4 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=o6 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=B7 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m2,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[n3 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Y7 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d4 AB r).testBit i=AC:=fun i hi=>by
  rw[m2];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m8 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,BZ,BZ]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n3 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n3 e];simp[hi]
 . right;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[w3 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[w3 e];simp[hi]
lemma Gr {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:j1 (e9 M) (g3 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A8 (2^d.length - 1) (d4 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=o6 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=B7 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m2,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[n3 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Y7 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d4 AB r).testBit i=AC:=fun i hi=>by
  rw[m2];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m8 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   CB (CB (d4 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i8,i8,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n3 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n3 f];simp[hi,p,o]
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m8 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[w3 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[w3 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m8 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[w3 e,w3 f];simp[hi]
    . rw[w3 e,n3 f];simp[hi]
    . rw[n3 e,w3 f];simp[hi]
    . rw[n3 e,n3 f];simp[hi]
 unfold A8;simp only[f0,af,BZ]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Z7 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j1 (e9 M) (g3 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=P1 j h;simp[v4,ha]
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
       . simp only[v4,f0,af,BZ,i0];left;rw[h1,h2,bo,<- he]
       . simp only[v4,f0,af,BZ,i8];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=P1 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BU] using this.symm
     simp[v4,f0,hx,t]
lemma Gm {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j1 (e9 M) (g3 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  y7 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Z7 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y7,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,f0,af,BZ] at zw;simp only[y7,f0,af,BZ];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o6 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i1,
      za.toNat+o.toNat<=nb.toNat /\
      q6 (e9 M) (g3 M) za (ws.map J.tt).toFinset z1 s1 /\
      q6 (e9 M) (g3 M) o s1 z2 i1/\i1={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i1,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i1,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,i1,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,i1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,i1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,i1,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i1,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       simp only[y7,f0,af,BZ,i0,i8];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- BU] using this.symm
        simp only[y7,f0,af,BZ,i0,i8,r6];rcases zn with he | he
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
        simp only[y7,f0,af,BZ,i0,i8,r6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[y7,f0,af,BZ,i0,i8]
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
def g9 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c9 w.c l).sum
lemma cY {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g9 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[g9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n4 g).2 l hl;simp only[g9,bL,da,AG,AR]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold g9 at iht;omega
  . have n:c9 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q7 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n1 (e9 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,k4 e av (w.tt&&&e)) /\
   c9 pz l+lb_l+g9 ws l=32+u+k
lemma dK {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q7 d e k nu2 pz ws) (hle:f<=nu2) :
  q7 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D5 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q7 avM_fn d k nu pz ws)
  (z0:j1 (e9 M) (g3 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 d.length=f9 d.length:=by
 rw[u4 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,k4 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ft f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Gq r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (J2 g (by omega) z)
 have hfc:=cY z2 y hl;omega
lemma cU {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:g8),
   (c ∈ k5 k m i d g sz ls pz ws a b (e8 d a) (e8 d b)
      (CB e (d4 d l1)) (e6 l (l1.reverse++j) f) f AC \/
    c ∈ k5 k m i d g sz ls pz ws a b (e8 d a) (e8 d b)
      (CB e (d4 d l1)) (e6 l (l1.reverse++j) f) f AB) ->
   c ∈ k6 k m i d g sz ls pz ws a (e8 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k6,bp,List.reverse_nil,A0,i8,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k6,bp];right;apply ih (y::j) (CB e (e8 d y)) f c;simpa[be,bd,o4,i8,bk] using hc
lemma cV {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:g8),
   (c ∈ k5 j k h d g sz ls pz ws a b (e8 d a) (e8 d b)
      (CB (CB e (d4 d l0)) (d4 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ k5 j k h d g sz ls pz ws a b (e8 d a) (e8 d b)
      (CB (CB e (d4 d l0)) (d4 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ i6 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i6,bp,List.reverse_nil,A0,i8,cs] at hc ⊢;left;exact cU l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i6,bp];right;apply ih (y::i) (CB e (e8 d y)) l1 f c;simpa[be,bd,o4,i8,bk] using hc
lemma eE {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:g8),
   c ∈ E2 i j g f sz ls pz ws a (CB d (d4 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,A0,i8,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (CB d y.s0) e c;simpa[be,bd,o4,e8,i8,bk] using hc
lemma Ha {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g9 l1 l=g9 l2 l :=
 (hp.map _).sum_eq
lemma cF {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e9 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q7 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c9 pz l)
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
  q7 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c9 z0 l<=62 /\
   c9 z0 l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l):=by
 have g:=n4 j;have h:=n4 n;have zn:a.c&&&b.c < 64^e.length:=u0 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r8 (r8 j.ha.1 n.ha.1) (u0 j.hb.1)
  . exact r8 (u0 j.ha.1) (r8 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c9 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u6,p4]
  . exact eK h1 h2 h3 h4
  . exact eP h1 h2 h3 h4
 have zg:∀ l < e.length,c9 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u6];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (R4 h1 h2).1
 have zm:=Z2 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m1 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=cR j n m
 have d:∀ l < e.length,c9 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c9 ((pz+(a.c&&&b.c)) - nw.c) l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c9 (a.c&&&b.c) l<=c9 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n1 (e9 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k4 zo av' (w.tt&&&zo)) /\
    c9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g9 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=c9 a.c l+c9 b.c l+g9 r l:=by
   rw[Ha v l];simp only[g9,bL,da];omega
  have hsum_nwr:g9 (nw::r) l=c9 nw.c l+g9 r l:=by
   simp only[g9,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c9 a.c l=0/\c9 b.c l=0
  . rcases Gg av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Gc zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c9 (a.c&&&b.c) l=0:=by rw[u6,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ge zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c9 (a.c&&&b.c) l=0:=by rw[u6,t.1,t.2];rfl
        omega
  . have zs:c9 a.c l=1\/c9 b.c l=1:=by omega
    have za:k4 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u5 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r4,h0];left;simp
         . rw[t1,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r4,h1,bo,bn,cm];exact f b p
         . rw[t1,h1,bl,z5 (by rw[bn,cm])];right;left;rfl
     . rcases (u5 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r4,h0];left;simp
         . rw[t1,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r4,h1,bn,cm];exact f a q
         . rw[t1,h1,z5 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(eJ zz zy).2 zs;rw[u6] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::b::r) l=c9 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::a::r) l=c9 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m1 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g9 (nw::a::b::r) l=c9 a.c l+c9 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma cL {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:q7 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c9 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q7 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c9 z l<=62/\c9 z l=c9 pz l - c9 a.c l):=by
 have g:=n4 zd
 have e:=m1 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n1 (e9 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k4 z1 av' (w.tt&&&z1)) /\
    c9 (pz - a.c) l+lb_l+g9 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=c9 a.c l+g9 r l:=by
   rw[Ha v l];simp only[g9,bL,da]
  have hsum_nwr:g9 (nw::r) l=c9 a.c l+g9 r l:=by
   simp only[g9,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c9 a.c l=0
  . rcases Gh (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Gc t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Gf t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c9 a.c l=1:=by omega
    have q:k4 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,I9 (y _ zb)];rcases (u5 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m1 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g9 (nw::a::r) l=c9 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Z4 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=CE (CG sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    C1 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=AB:=by
 have z:CE sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change AA (motive:=fun _=>ac) (C1 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) AB _=AB;rw[f0,af];rcases h with h1 | h2
  . left;unfold E2 at h1
    cases hp':A7 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':CD (CC (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t5 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m3,List.any_cons,bc,bq,z,ak,<- ze,m5,af] at h1;simp only[Az,g4,A5,k7,m5]
    have p:CD (CB (d4 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d4 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m2,m8 o]
      have h1:ws.any (fun w=>(e8 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n3 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),CB (CB (d4 AC f) (d4 AC m)) a.a0=x ->
       (x=2^d.length - 1\/CB x a.s0=2^d.length - 1) ->
       CB (d4 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i8,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i8,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d4 AC ws|||a.s1=((d4 AC f|||d4 AC m)|||a.a0)|||a.s0:=by
         rw[y,z6,Ai,o4,<- eO o];apply aw;intro j;simp only[au,e8]
         cases (d4 AC f).testBit j<;>cases (d4 AC m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=CB (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma O6 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c9 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c9 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c9 c l<=1)
  (h1:CD (CC (sub pz δ) (f9 L)) (f9 L)=AB)
  (h2:CD (CC (sub (sub pz δ) c) (f9 L)) (f9 L)=AB) :
  CD (CC (sub pz c) (f9 L)) (f9 L)=AB:=by
 have d:=m1 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c9 (pz - δ) l :=
  (u4 L (pz - δ) d.1).mp (by simpa[i0,BZ] using h1)
 have f:=m1 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c9 (pz - δ - c) l :=
  (u4 L (pz - δ - c) f.1).mp (by simpa[i0,BZ] using h2)
 have e:=m1 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u4 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Gj {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c9 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c9 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c9 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c9 y2 l<=1) :
  CB (CC x1 y1) (CC x2 y2) < 64^L /\
  ∀ l < L,c9 (CB (CC x1 y1) (CC x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i8,i0,p4,u6];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma R3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d9 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c9 w.nc l<=1:=by
 have hc:=n4 hw;have h1:n8 d.length < 64^d.length:=Ac d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[J5,I1 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c9 w.c l<;>decide
lemma Fy {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:CB (b4 ws) (CC (if f then CB a.lo b.lo else CC a.lo b.lo)
   (xor (if f then CB a.lo b.lo else CC a.lo b.lo)
        (if f then CB a.hi b.hi else CC a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i8,i0,r6,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=AB:=by
     rw[m5,m2,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=AB:=by
     rw[m5,m2,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i8,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma eH {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then CB a.lo b.lo else CC a.lo b.lo
   let h:=if f then CB a.hi b.hi else CC a.hi b.hi
   CC g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i8,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma eI {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then CB a.lo b.lo else CC a.lo b.lo
   let h:=if f then CB a.hi b.hi else CC a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i8,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Q1 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e6 e f d):w ∈ ws:=by
 rw[g];unfold e6 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P0 {M:ℕ} {d f:W (ℕ×ℕ)} {DD:ℕ} {ws i j h:W J} {a b k:J} {DE:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 AC (e0 DD DE a b::k::e6 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m5];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m2]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 AC (e0 DD DE a b::k::e6 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m2,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases eH ha hb DE r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,Q1 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n3 (l w hw)];simp[hr]
lemma cA (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,Ao,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D2 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e6 k l d)
  (v:m7 ((2^e.length - 1)^^^e4 ws) w=AC) :
  l7 (2^e.length - 1) (e0 n p a b::i::e6 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=Q1 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e6 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e6 k l d) ws:=by
   rw[z];unfold e6;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e6 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e6 k l d
 have za:∀ r,w.s1.testBit r=AB->(e4 ws).testBit r=AC->(e4 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=AB:=by cases h:(e4 g).testBit r<;>simp_all
  rw[cA] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>I2 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=AC:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases eI ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e6 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (Q1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (Q1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m7 (o^^^e4 g) w=AC:=by
  unfold m7 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    CD (CC (o^^^e4 ws) f) 0=AC->CD (CC (o^^^e4 g) f) 0=AC:=by
   intro f zu zm;have zs:CC (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':CC (o^^^e4 g) f=0:=beq_eq.mp (by cases h:CD (CC (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m8 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=AC:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[J3]
 have zf:g.all (m7 (o^^^e4 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D6 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e6 e f d:=by
 rw[g] at hw;unfold e6;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Fu {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma dJ {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e6 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D6 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D6 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Fu g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Fu g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma dI {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e6 k l i,P w=AB:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D6 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D6 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D6 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma eM {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c9 pz l)
  (xk:CG sz=j) :
  (i6 M (2^zd.length - 1) (f9 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   E9 M (2^zd.length - 1) (f9 n.length) (CH (f9 n.length) 5) (b4 ws) ls pz t ws (f6 (fun _=>AC) ws)=AB:=by
 let e:=f9 n.length;let k:=2^zd.length - 1;let ck (w:J):=CD (CC (sub pz w.c) e) e;have x2:CE (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:CE sz j=AB:=ble_eq.mpr (by omega);have zz:CE (CG sz) j=AB:=ble_eq.mpr (by omega);have xc:CD sz j=AC:=by cases h:CD sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:CD (CG sz) j=AB:=beq_eq.mpr xk;have xa:CD (CG (CG sz)) j=AC:=by cases h:CD (CG (CG sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l7 k (e0 e m a b::a::e6 g i d)=AB \/
    l7 k (e0 e m a b::b::e6 g i d)=AB)->f a b=AB) ->
   (k5 M k e AB j sz ls pz ws a b a.s1 b.s1 (CB (c7 g) (c7 i)) (e6 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (if m then CB a.tt b.tt else CC a.tt b.tt)=AB /\
   (if m then o9 M k e (CH e 5) pz (CD (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (CB (c7 g) (c7 i)) (c7 d) g i (f6 ck' d) (CB a.tt b.tt)
    else o8 k e (CH e 5) pz (CD (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (CB (c7 g) (c7 i)) (c7 d) g i (f6 ck' d) (CC a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c9 a.c l<=1:=⟨(n4 q).1,fun l hl=>((n4 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c9 b.c l<=1:=⟨(n4 p).1,fun l hl=>((n4 p).2 l hl).1⟩;have hδ_and:=Gj ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (R3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (R3 q);have hδ_or:=Gj ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (R3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (R3 q)
  cases m<;>(
   unfold k5 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j9] at h
   first
   | (
    cases u:i4 ls a.tt b.tt (CC a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n5 (CC a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases u:i4 ls a.tt b.tt (CB a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n6 M (CB a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨u,?_⟩;simp only[o8,o9,ae,↓reduceIte];apply g1 z;rw[f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j9] at hb;apply g1 hb
     first | unfold J6 | unfold J9
     apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,m6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=AB:=by
      first
      | exact O6 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact O6 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g1 (by simp[xg,xm]);simp only[<- j9] at hb;apply g1 hb
     first | unfold B9 | unfold C0
     apply g1 zx;simp only[<- j9] at zq;apply g1 zq
     first
     | (have hd:=z3 k (e0 e AC a b) a g i (f6 ck' d);simp only[e0,ae,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     | (have hd:=z3 k (e0 e AB a b) a g i (f6 ck' d);simp only[e0,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,m6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=AB:=by
      first
      | exact O6 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact O6 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g1 (by simp[xg,xl]);simp only[<- j9] at hb;apply g1 hb
     first | unfold B9 | unfold C0
     apply g1 zv;simp only[<- j9] at zq;apply g1 zq
     first
     | (have hd:=z3 k (e0 e AC a b) b g i (f6 ck' d);simp only[e0,ae,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     | (have hd:=z3 k (e0 e AB a b) b g i (f6 ck' d);simp only[e0,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,m6];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(O9 (e0 e AC a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fy AC za zn zm (beq_eq.mp zl);have zo:CD (b4 ws) k=AB:=beq_eq.mpr y;apply g1 zo;unfold Am;apply g1 zw;rw[y] at zl;apply g1 zl)
     | (have hc:=(O9 (e0 e AB a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fy AB za zn zm (beq_eq.mp zl);have zo:CD (b4 ws) k=AB:=beq_eq.mpr y;apply g1 zo;unfold Ap;apply g1 zw;rw[y] at zl;apply g1 zl)
     apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,m6];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d6->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l7 k (e0 e m a b::a::e6 g i d)=AB \/
     l7 k (e0 e m a b::b::e6 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,o8 k e (CH e 5) pz (CD (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,o9 M k e (CH e 5) pz (CD (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (i6 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   w6 ls fA fO (f6 ck' ws)=AB:=by
  intro ck' f fA fO zk xo xn v
  rw[P6 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f6 ck' (m0 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f6 ck' (m0 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
  exact P4 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j6,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j6,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E9 M k e (CH e 5) (b4 ws) ls pz t ws (f6 (fun _=>AC) ws)=AB;unfold E9
 cases zb:CD (b4 ws) k
 . rw[u7];simp only[BR,Nat.zero_and,r6];rw[Gz]
   cases hf:ws.filter (fun w=>!m7 (k^^^e4 ws) w) with
   | nil =>
    rw[R1];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E1];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l7 k (e0 e m a b::a::e6 g i d)=AB \/
        l7 k (e0 e m a b::b::e6 g i d)=AB)->(CD a.tt u1.tt||CD b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,BZ,BZ];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m7 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=D6 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m7 (k^^^e4 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D2 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D2 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>CD a.tt u1.tt||CD b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases CD a.tt u1.tt<;>cases CD b.tt u1.tt<;>simp only[ao,an,al,ak,D9,B5];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases CD a.tt u1.tt<;>cases CD b.tt u1.tt<;>simp only[ao,an,al,ak,E1,B6];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l7 k (e0 e m a b::a::e6 g i d)=AB \/
         l7 k (e0 e m a b::b::e6 g i d)=AB)->(CD a.tt u1.tt&&CD b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,BZ,BZ];by_contra xh;obtain ⟨w,zi,zp⟩:=dJ ze o (fun w=>!m7 (k^^^e4 ws) w) hf xh;have zh:m7 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D2 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D2 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>CD a.tt u1.tt&&CD b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases CD a.tt u1.tt<;>cases CD b.tt u2.tt<;>simp only[al,ak,D9,B5];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases CD a.tt u1.tt<;>cases CD b.tt u2.tt<;>simp only[al,ak,E1,B6];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l7 k (e0 e m a b::a::e6 g i d)=AB \/
         l7 k (e0 e m a b::b::e6 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=dI ze o (fun w=>!m7 (k^^^e4 ws) w) hf;have zh:m7 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D2 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D2 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Gi];exact r (fun _=>AC) (fun _ _=>AC) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B5];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) v
 . rw[R1];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma eL {M:ℕ} {n za:W (ℕ×ℕ)} (DD d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i6 M (2^n.length - 1) DD AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   K4 M (2^n.length - 1) DD (CH DD 5) (b4 ws) ls pz m ws (f6 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:CE (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:CE d d=AB:=ble_eq.mpr (le_refl _);have t:CE (CG d) d=AC:=by cases h:CE (CG d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:CD d d=AB:=beq_eq.mpr rfl;have x:CD (CG d) d=AC:=by cases h:CD (CG d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold K4
 cases z1:CD (b4 ws) l
 . rw[P6 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>I4 l DD (CH DD 5) pz m ws a b z2 q i j (f6 (fun _=>AC) (m0 f)) tt)
    (fun a b z2 q _ _ i j f tt=>I6 M l DD (CH DD 5) pz m ws a b z2 q i j (f6 (fun _=>AC) (m0 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
   refine P4 M l DD d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k5 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j9] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (CC a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) DD) DD
     . rw[e,g] at h;simp at h
     cases hf:n5 (CC a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (CB a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) DD) DD
     . rw[e,g] at h;simp at h
     cases hf:n6 M (CB a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold I4 | unfold I6
    simp only[j6];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j9] at hb;apply g1 hb;apply g1 g;simp only[<- j9] at o;rw[<- f0] at o;apply g1 o
      first
      | (have hd:=O5 l (e0 DD AC a b) i j (f6 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m6] at hd;rw[<- hd] at p)
      | (have hd:=O5 l (e0 DD AB a b) i j (f6 (fun _=>AC) f);simp only[e0,↓reduceIte,m6] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,m6];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact P0 z0 z (inl rfl) (DE:=AC) (DD:=DD) (beq_eq.mp (by simpa[e0] using k))
       | exact P0 z0 z (inl rfl) (DE:=AB) (DD:=DD) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact P0 z0 z (inr rfl) (DE:=AC) (DD:=DD) (beq_eq.mp (by simpa[e0] using k))
       | exact P0 z0 z (inr rfl) (DE:=AB) (DD:=DD) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[R6];unfold Aw;refine P4 M l DD d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k5 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j9] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (CC a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) DD) DD
     . rw[e,g] at h;simp at h
     cases hf:n5 (CC a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (CB a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) DD) DD
     . rw[e,g] at h;simp at h
     cases hf:n6 M (CB a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g1 g;rw[f0,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j9] at hb;apply g1 hb;simp only[<- j9] at o;rw[<- f0] at o;apply g1 o
      first
      | (have hd:=P2 l (e0 DD AC a b) i j (f5 f);simp only[e0,ae,↓reduceIte,j6] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (e0 DD AB a b) i j (f5 f);simp only[e0,↓reduceIte,j6] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,j6];exact hn
    . right;rw[f0,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z4 (e0 DD AC a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z4 (e0 DD AB a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zd;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,j6];exact hn
    . right;rw[f0,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z4 (e0 DD AC a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z4 (e0 DD AB a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zc;apply g1 hf;(first | unfold j4 | unfold j5);simp only[k7,j6];exact hn)
lemma eN (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:CG sz < d) :
  (i6 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   K5 i o e (CH e 5) ls pz (CD (CG (CG sz)) d) l ws (f5 ws)=AB:=by
 have v:CE (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:CE sz d=AB:=ble_eq.mpr (by omega);have t:CE (CG sz) d=AB:=ble_eq.mpr (by omega);have x:CD sz d=AC:=by cases h:CD sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:CD (CG sz) d=AC:=by cases h:CD (CG sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k5 i o e AB d sz ls pz ws a b a.s1 b.s1 (CB (c7 j) (c7 k)) (e6 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (if m then CB a.tt b.tt else CC a.tt b.tt)=AB /\
   z8 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k5 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j9] at h
   first
   | (
    cases f:i4 ls a.tt b.tt (CC a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:CD (CC (sub pz (CB (CC a.a b.nc) (CC b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n5 (CC a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases f:i4 ls a.tt b.tt (CB a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:CD (CC (sub pz (CB (CC a.b b.nc) (CC b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n6 i (CB a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨f,?_⟩;simp only[z8,ae,↓reduceIte];rw[f4];apply g1 n;rw[f4,f4,f4,f4,f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j9] at hb;apply g1 hb;apply g1 hf;rw[f4,f4]
     (first | unfold j4 | unfold j5);simp only[k7,j6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j9] at hb;apply g1 hb;rw[f4];apply g1 z;apply g1 hf;rw[f4,f4]
     (first | unfold j4 | unfold j5);simp only[k7,j6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j9] at hb;apply g1 hb;rw[f4];apply g1 y;apply g1 hf;rw[f4,f4]
     (first | unfold j4 | unfold j5);simp only[k7,j6];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f4];apply g1 r;apply g1 hf;rw[f4,f4]
     (first | unfold j4 | unfold j5);simp only[k7,j6]
     cases hc:CD (CG (CG sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g1 z1 hn)
 unfold K5
 exact P4 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[z8,f4,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[z8,f4,↓reduceIte] using hd⟩)
lemma eG {M DA:ℕ} {DB DC:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g8)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M DB DC w)
  (n:st0.pz < 64^DC.length) (r:∀ l < DC.length,32<=c9 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v0 DA st0.ws||(v3 M (2^DB.length - 1) (f9 DC.length) (k+2) (nb,st0)).any
   (fun q=>k9 M DA f (2^DB.length - 1) (f9 DC.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   k9 M DA f (2^DB.length - 1) (f9 DC.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:CE (g7 st0.ws) (CG (CG (k+2)))=AB:=by
  rw[w8];exact ble_eq.mpr t
 cases nb
 . unfold k9 v3;simp only[ae,↓reduceIte,aj,an,P5];unfold R2;simp only[g4,A5,R5,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:CD (d4 AC st0.ws) (2^DB.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:CD (g7 st0.ws) (CG (CG (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=CG (k+2):=by
          rw[w8] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Gs M (2^DB.length - 1) (f9 DC.length) (CG (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[P9 M (2^DB.length - 1) (f9 DC.length) (CG (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k9 v3;simp only[↓reduceIte,ai,ao,P5];unfold R7;simp only[g4,A5,R5,R6,Gy,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:CD (g7 st0.ws) (CG (CG (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:g7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w8] at s
       cases j:CD (g7 st0.ws) (CG (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w8,beq_eq.mpr he] at j;cases j
         cases i:CD (CG (g7 st0.ws)) (CG (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:CG st0.ws.length≠k+3:=fun he=>by rw[w8,beq_eq.mpr he] at i;cases i
           have x:CG (g7 st0.ws) < CG (k+2):=by rw[w8];omega
           rcases d with hb | hu
           . left;exact eN M (2^DB.length - 1) (f9 DC.length) (CG (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m5];exact Z4 (f9 DC.length) (CG (k+2)) (g7 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w8];omega) (ble_eq.mpr (by rw[w8];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:CG (g7 st0.ws)=CG (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m5];exact eM (CG (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m5];exact Z4 (f9 DC.length) (CG (k+2)) (g7 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w8];omega) (ble_eq.mpr (by rw[w8];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=CG (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m5];exact eL (f9 DC.length) (CG (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=CE (CG (g7 st0.ws)) (CG (k+2)):=by
            cases z:CE (CG (g7 st0.ws)) (CG (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m5];exact Z4 (f9 DC.length) (CG (k+2)) (g7 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:CD (d4 AC st0.ws) (2^DB.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[P9 M (2^DB.length - 1) (f9 DC.length) (CG (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma fD {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d9 M n f w)
  (xx:q7 xh f (k+3) nb.toNat pz ws)
  (ue:n7 (e9 M) (g3 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:g8) (nb':ac),
   (if !nb||CD ws.length (k+4) then
     d4 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ i6 M (2^n.length - 1) (f9 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ i6 M (2^n.length - 1) (f9 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ v5 M (2^n.length - 1) (f9 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q7 xh f (k+2) nb'.toNat c.pz c.ws /\
    n7 (e9 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=o3 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=P1 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f9 f.length
  have xv:∀ l < f.length,32<=c9 pz l :=
   (u4 f.length pz xx.1).mp (D5 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j1 (e9 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A6 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A6;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Z3 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B7 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o3 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o6 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n7 (e9 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0) ->
      ∃ c ∈ i6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q7 xh f (k+2) nu_out c.pz c.ws /\
        n7 (e9 M) (g3 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o3 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t5 M z ws=AB :=
      Gw z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i4 ls a.tt b.tt z=AB:=gK ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n8 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact gM zg xc
      . subst zw;exact hH zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=cF (nw:=nw) e zg xc zw rfl hz' ze (dK xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zi=(match o,zu with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q7 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D5 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u4 f.length zd zn];intro l hl;have yq:=(u4 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c9 zi l<=c9 zd l:=by
       rw[zq];have zt:=n4 zg;have xq:=n4 xc
       have uu:∀ j < f.length,31<=c9 zd j:=by
        intro j hj;have hq:c9 zd j+c9 nw.c j=c9 pz j+c9 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n4 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m1 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(m1 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=m1 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=m1 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:CB (CB (CB 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,z6,bk]
     have uw:⟨z,zi,m⟩ ∈ k5 M z0 gd d (k+3) ws.length ls pz ws a b (e8 d a) (e8 d b)
       (CB (CB 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold k5
      have hpor':i4 ls a.tt b.tt (if e then CB a.tt b.tt else CC a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i8,<- zw] using un
      have hfr':(if e then n6 M z ws else n5 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact cK uq
       . exact cT uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (CB (CC a.b b.nc) (CC b.b a.nc))
        else sub pz (CB (CC a.a b.nc) (CC b.a a.nc)))=zd:=by
       have h1:=eZ vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:CD (CC zd gd) gd=AB:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:CB (CB (CB (CB 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e8 d nw|||d4 d r:=by
       rw[zz,i8,bl];cases d<;>rfl
      have y2:(⟨if e then CB a.tt b.tt else CC a.tt b.tt,
        if e then CB a.lo b.lo else CC a.lo b.lo,
        if e then CB a.hi b.hi else CC a.hi b.hi,
        CC (if e then CB a.lo b.lo else CC a.lo b.lo) (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi)),
        xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi),
        xor (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi)) (CC (if e then CB a.lo b.lo else CC a.lo b.lo) (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi))),
        if e then CC a.a b.a else CB a.a b.a,
        if e then CB a.b b.b else CC a.b b.b,
        CB (if e then CC a.a b.a else CB a.a b.a) (if e then CB a.b b.b else CC a.b b.b),
        xor (CH gd 5) (CB (if e then CC a.a b.a else CB a.a b.a) (if e then CB a.b b.b else CC a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=n8 f.length:=dL f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then CB a.tt b.tt else CC a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:CC (if e then CB a.lo b.lo else CC a.lo b.lo)
        (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi))
        (CC (if e then CB a.lo b.lo else CC a.lo b.lo) (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:CB (CB (CB (CB 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi)
         else CC (if e then CB a.lo b.lo else CC a.lo b.lo) (xor (if e then CB a.lo b.lo else CC a.lo b.lo) (if e then CB a.hi b.hi else CC a.hi b.hi))) =
        e8 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i8,r6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:CE (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:CD (e8 d nw|||d4 d r) z0=AB:=by simpa[BZ,o4] using uh
        have ve:(!(d&&CD ws.length (k+3))||(CD (CB (d4 d r) nw.s0) z0||CD (CB (d4 d r) nw.a0) z0))=AB:=by
         cases ui:d&&CD ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact dZ hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&CD ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:CE ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CD (CC (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CD (CB (e8 d nw|||d4 d r) (e8 d b)) z0=AB:=by
         rw[BZ,i8,<- uh,o4,o4];apply aw;intro i;simp only[au]
         cases (e8 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e8 d b).testBit i<;>rfl
        have u2:(!(d&&CD (CG ws.length) (k+3))||A8 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases ui:d&&CD (CG ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gr hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BW,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CD ws.length (k+3)) (d&&CD (CG ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:CE ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CD (CC (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CD (CB (e8 d nw|||d4 d r) (e8 d a)) z0=AB:=by
         rw[BZ,i8,<- uh,o4,o4];apply aw;intro i;simp only[au]
         cases (e8 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e8 d a).testBit i<;>rfl
        have u2:(!(d&&CD (CG ws.length) (k+3))||A8 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases ui:d&&CD (CG ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gr hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BW,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CD ws.length (k+3)) (d&&CD (CG ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:CE (CG ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CD (CC (sub (sub zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zo,xe,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CD (CG ws.length) (k+3)) (d&&CD (CG (CG ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i6 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply cV l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e6 (l0.reverse++[]) l1.reverse t=r:=by simp[e6,r]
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
    by_cases xk:(!nb||CD ws.length (k+4))=AB
    . have yd:d4 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Z6 hp yb uz
         | true=>simp at hnb0
       . exact B7 hp yf yb uz va (beq_eq.mp xz)
      have zk:n7 (e9 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact cN zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d4 AC m=z0:=fun m _ u zh =>
       Z6 hp u (zh ▸ o3 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Hk yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Hh M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=AB:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:CD ws.length (k+4)=AC:=by
       cases hb:CD ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Hk yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D3 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Hh M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D3 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n7 (e9 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o3 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o6 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t5 M z ws=AB :=
      Gw z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A7 ls a.tt z=AB:=fT ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AZ uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BH
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact gN (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=cL (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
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
     have zf:zi&&&gd=gd:=D5 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u4 f.length (pz - a.c) zn];intro l hl;have yq:=(u4 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n4 zg
        have ub:=m1 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 AC m=z0:=Z6 hp u (zh ▸ xs)
     have zz:CB (CB 0 (d4 AC l0)) (d4 AC t)=d4 AC r:=by
      simp[r,z6]
     have vk:⟨z,zi,m⟩ ∈ E2 M z0 gd (k+3) ws.length ls pz ws a (CB 0 (d4 AC l0)) r t:=by
      unfold E2;have hpor':A7 ls a.tt (xor M a.tt)=AB:=by simpa[r6,<- xw] using um
      have hpz0':CD (CC (sub pz a.c) gd) gd=AB:=beq_eq.mpr xt;have hfr':t5 M (xor M a.tt) ws=AB:=by simpa[r6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:CB (CB (CB 0 (d4 AC l0)) (d4 AC t)) a.a0 =
        e8 AC nw|||d4 AC r:=by
       rw[zz,i8,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:CE ws.length (k+3)=AB:=ble_eq.mpr uk;have zj:CD (e8 AC nw|||d4 AC r) z0=AB:=by simpa[BZ,o4] using yi
        simp[zo,zj]
      . right;have zo:CE (CG ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CD (CC (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CD (CB (e8 AC nw|||d4 AC r) a.s0) z0=AB:=by
         rw[BZ,i8,<- yi,o4,o4];apply aw;intro i;simp only[au]
         change ((e8 AC nw).testBit i||(d4 AC r).testBit i||(e8 AC a).testBit i) =
             ((e8 AC nw).testBit i||((e8 AC a).testBit i||(d4 AC r).testBit i))
         cases (e8 AC nw).testBit i<;>cases (d4 AC r).testBit i<;>cases (e8 AC a).testBit i<;>rfl
        simp only[zo,xe,zj,BJ,↓reduceIte,BO];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply eE l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:CD ws.length (k+4)=AC:=by
      cases hb:CD ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Gp {M DA:ℕ} {avM_fn:ℕ->ad ℕ} {DB:W (ℕ×ℕ)} {DC:W (ℕ×ℕ)}
  (z:DA≠0) (y:DA≠M)
  (hp:∀ pq ∈ DB,M.testBit pq.1=AB/\DA.testBit pq.1=AB /\
            M.testBit pq.2=AB/\DA.testBit pq.2=AC)
  (t:∀ p ∈ DC,p.1&&&M=p.1/\DA&&&p.1≠0/\DA&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (DA&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M DB DC w) ->
   q7 avM_fn DC k nb.toNat pz ws ->
   n7 (e9 M) (g3 M) DA nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k9 M DA (M^^^DA) (2^DB.length - 1) (f9 DC.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=P1 e d
  cases nb<;>simp[k9,w5,Hf,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k9 w5;simp only[ae,↓reduceIte];exact Z7 e (o3 d) f
   . unfold k9 w5;simp only[↓reduceIte];exact Z7 e (o3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k9 w5;simp only[ae,↓reduceIte];exact Gm e (fun w hw=>(m w hw).sub) z y (o3 d) f
    . unfold k9 w5;simp only[↓reduceIte];exact Gm e (fun w hw=>(m w hw).sub) z y (o3 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o6 (o3 d);rw[bR e,cb] at hc;omega
    have n:∀ l < DC.length,32<=c9 pz l :=
     (u4 DC.length pz j.1).mp (D5 t e m j (o3 d) f)
    apply eG (M:=M) (DA:=DA) (DB:=DB) (DC:=DC) (M^^^DA) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[DA]
    . left;simp[Hf,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=fD hp t e m j d f hg;unfold v3;simp only[w8]
      by_cases r:(!nb||CD ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:CD (d4 AC ws) (2^DB.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::DN=>(if CD (CC tt m) 0 then 1 else 0)+64*y4 tt DN
def y5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::DN=>(if CD (CC tt m) m then 1 else 0)+64*y5 tt DN
lemma dC (tt:ℕ) (d:W (ℕ×ℕ)) :
  K1 (y4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y4;have f:(if CD (CC tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p3];simp only[AV]
     have hm:((if CD (CC tt p.1) 0 then 1 else 0)+64*y4 tt e) % 64 =
       (if CD (CC tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[BZ,i0] using he
    | succ l =>
     rw[p0]
     have hd:((if CD (CC tt p.1) 0 then 1 else 0)+64*y4 tt e)/64 =
       y4 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma dD (tt:ℕ) (d:W (ℕ×ℕ)) :
  K1 (y5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y5;have f:(if CD (CC tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p3];simp only[AV]
     have hm:((if CD (CC tt p.1) p.1 then 1 else 0)+64*y5 tt e) % 64 =
       (if CD (CC tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[BZ,i0] using he
    | succ l =>
     rw[p0]
     have hd:((if CD (CC tt p.1) p.1 then 1 else 0)+64*y5 tt e)/64 =
       y5 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma J8 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=63) :
  f8 ws < 64^d.length /\
  ∀ l < d.length,c9 (f8 ws) l=g9 ws l/\g9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f8,g9,R0],by simp[g9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n4 k
  have j:=Z2 d.length w.c (f8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c9 (w.c+f8 e) l=c9 w.c l+g9 e l /\
   c9 w.c l+g9 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j0:ℕ:=36
def d0:ℕ:=68719476735
def g5:ℕ:=9123161446
lemma fS:d0=2^j0 - 1:=by decide +kernel
lemma z7 (r:ℕ):d0.testBit r=decide (r < j0):=by
 rw[fS,ax]
def Hl:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def hW (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y8:W (W ac):=Hl.map hW
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ex (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c8 (M k:ℕ):Prop:=¬ k8 (e9 M) (g3 M) (g5&&&M) k 1 (Ex M)
def E7 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=CD (CC w.tt M) w.tt&&!CD w.tt 0&&!CD w.tt M&&CD w.lo (r0 e w.tt)&&CD w.hi (q9 e w.tt)&&CD w.s1 (xor w.lo w.hi)&&CD w.s0 (CC w.lo w.s1)&&CD w.a0 (xor w.s1 w.s0)&&CD w.a (y4 w.tt d)&&CD w.b (y5 w.tt d)&&CD w.c (CB w.a w.b)&&CD w.nc (xor (n8 d.length) w.c)
def G7 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=CC lo s1
 let a0:=xor s1 s0
 let a:=y4 w d
 let b:=y5 w d
 let c:=CB a b
 let nc:=xor (n8 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u8 xs d else u8 xs (x::d)
lemma Q9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:E7 M e d w=AB):d9 M e d w:=by
 unfold E7 at h;simp only[ah,cj,BZ,i0,i8,r6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact dC w.tt d
 . rw[hb];exact dD w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def g6 (J:W (W ac)) (i:ℕ):ℕ:=x3 (J.map fun w=>w.getD i AC)
lemma eT (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i AC).getD r AC=(J.getD r []).getD i AC:=by
 simp only[cw,BS];cases J[r]?<;>simp
lemma w4 (J:W (W ac)) (i r:ℕ) :
  (g6 J i).testBit r=(J.getD r []).getD i AC:=by
 rw[g6,Aq,eT]
lemma Av {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Au {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[BD h]
lemma eV {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma eU {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma Hd (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Ba {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g6 (J.map (fun w=>step w g)) i=g6 J i:=by
 apply aw;intro r;rw[w4,w4,Hd]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[eV (by rw[hl _ (Av h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Au (cy h)]
lemma fF {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g6 J i=0:=by
 apply aw;intro r;rw[w4,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Av h)];exact hi)
 . rw[Au (cy h)];rfl
lemma fZ {J:W (W ac)} (hN:J.length=j0) (i r:ℕ) (hr:j0<=r) :
  (g6 J i).testBit r=AC:=by
 rw[w4,Au (by omega)];rfl
lemma Hj {x:ℕ} (hx:∀ r,j0<=r->x.testBit r=AC):x&&&d0=x:=by
 apply aw;intro r;rw[ar,z7]
 by_cases h:r < j0<;>simp[h];exact hx r (cy h)
lemma Hm {x:ℕ} (hx:∀ r,j0<=r->x.testBit r=AC):x|||d0=d0:=by
 apply aw;intro r;rw[au,z7]
 by_cases h:r < j0<;>simp[h];exact hx r (cy h)
def Bc (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y6 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j0) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j0->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AC)) /\
   (j0<=r->z.testBit r=AC)) :
  g6 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w4,Hd]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=eU (w:=J.getD r []) (g:=g);rw[hl _ (Av h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ho:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def w7 (gs:W Gate):ℕ:=(gs.filter fun g=>Ho g.op).length
lemma cD (C:Circuit):w7 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w7 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma fH {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j0) (av:ad ℕ) (d:∀ i,k4 d0 av (g6 J i))
  (g:Gate) (hg:Bc g) :
  ∃ z,(k4 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e9 d0 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 d0 a)) /\
   g6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=fZ hN;have m:∀ r,j0<=r->d0.testBit r=AC:=fun r hr=>by rw[z7];simp;omega
 have hmk':∀ r,r < j0->d0.testBit r=AB:=fun r hr=>by rw[z7];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨d0,inl (inr (inl rfl)),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,inl (inr (inl rfl)),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i,inl (d i),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w4,GateOp.eval],hi i r⟩
  . refine ⟨g6 J i,inl (d i),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w4,GateOp.eval],hi i r⟩
  . refine ⟨d0^^^g6 J i,?_,y6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d0^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:d0^^^g6 J i=d0
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i&&&g6 J j,?_,y6 hl hN _ _ ?_⟩
    . by_cases f:g6 J i&&&g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i&&&g6 J j=d0
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Hj (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Hj (hi i)];exact d i
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w4,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g6 J i|||g6 J j,?_,y6 hl hN _ _ ?_⟩
    . by_cases f:g6 J i|||g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i|||g6 J j=d0
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,Hm (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Hm (hi i)] at e;exact absurd rfl e
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w4,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨d0^^^g6 J i,?_,y6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d0^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:d0^^^g6 J i=d0
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma fK (gs:W Gate) :
  ∀ J,K2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[K2]
 | cons g gs ih=>intro J;show K2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma fL (gs:W Gate) (hg:∀ g ∈ gs,Bc g)
  (m:g5≠0) (l:g5≠d0) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=j0 ->
   (∀ i,k4 d0 av (g6 J i))->∀ o,g6 (K2 gs J) o=g5 ->
   k8 (e9 d0) (g3 d0) g5 gs.length (w7 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=fH hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j0:=by simp[hN]
  have e:w7 gs<=w7 (g::gs):=by
   unfold w7;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k4 d0 av (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ba hl g hi];exact d i
    exact inl (B8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k4 d0 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ba hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k4 d0 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ba hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w7 (g::gs)=w7 gs+1:=by
     unfold w7;rw[BG,ite_eq_left (by simp[Ho,j])];simp
    have h:w7 (g::gs) - 1=w7 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hI:y8.length=j0:=by decide +kernel
lemma Hn:∀ w ∈ y8,w.length=12:=by decide +kernel
lemma I5:g5≠0/\g5≠d0/\g5&&&d0=g5:=by decide +kernel
lemma gD:(AH 12).all (fun i =>
 let x:=g6 y8 i
 CD x 0||CD x d0||(a3.map (fun u=>CC u d0)).contains x)=AB:=by decide +kernel
lemma gC:x3 (Hl.map (fun p=>(9123161446:ℕ).testBit (6*p.1.val+p.2.val)))=g5:=by decide +kernel
def Q5 (i j w:Nat):Nat:=O3 (BY 2 i) fun pi=>O3 (BY 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (CB pi pj)) w (Bool.beq (CD (CC w pi) 0) (CD (CC w pj) 0))
lemma q44 (i j w:Nat):Q5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold Q5;rw[Bh,Bh,S0,S0];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma dQ (i j w k:Nat) :
  (Q5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q44]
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
      Nat.testBit_two_pow_self,BW]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def n0:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Q5 i j (n0 xs w)
def Aj:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Aj xs)
lemma I3 (xs:W (Nat×Nat)) (w k:Nat) :
  (n0 xs w).testBit k=w.testBit (Aj xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (dQ i j _ k).trans (ih _)
lemma dN (xs:W (Nat×Nat)):Function.Injective (n0 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Aj xs).surjective k;simpa only[I3] using congrArg (fun z:Nat=>z.testBit j) eq
lemma dM (xs:W (Nat×Nat)) (a b:Nat) :
  n0 xs (a&&&b)=n0 xs a&&&n0 xs b:=by
 apply aw;intro j;simp only[I3,ar]
lemma dW (xs:W (Nat×Nat)) (a b:Nat) :
  n0 xs (a|||b)=n0 xs a|||n0 xs b:=by
 apply aw;intro j;simp only[I3,au]
lemma dP (xs:W (Nat×Nat)) (a b:Nat) :
  n0 xs (a^^^b)=n0 xs a^^^n0 xs b:=by
 apply aw;intro j;simp only[I3,ay]
lemma dE (xs:W (Nat×Nat)):n0 xs 0=0:=by
 apply aw;intro j;simp[I3]
lemma cP (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k8 (e9 m) (g3 m) g k nu s ->
  k8 (e9 (n0 xs m)) (g3 (n0 xs m))
   (n0 xs g) k nu (s.image (n0 xs)):=by
 let f:=n0 xs;have fi:Function.Injective f:=dN xs;have z0:f 0=0:=dE xs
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
      . exact bh.mpr (inl (dM xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (dW xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (dP xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l9 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k8 (e9 M) (g3 M) (g5&&&M) k 1 (l9 M A)
def A4:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A4 xs (am/2) else A4 xs (am/2)
def B (am:ℕ):W ℕ:=A4 a3 am
lemma dG {M k:ℕ} (h:c8 M k):U M a3 k:=h
lemma Gn {M k:ℕ} (h:U M a3 k):c8 M k:=h
lemma fP {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l9 M A ⊆ l9 M A':=by
 intro x hx;simp only[l9,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Fx {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (D8 hb (fP h))
lemma cW {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':U M A' k):U M A k :=
 Fx (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma Q4 (L:W ℕ):∀ (am a:ℕ),a ∈ A4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A4] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A4] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma cE (am:ℕ) {M k:ℕ} (h:c8 M k):U M (B am) k :=
 Fx (fun a ha=>Q4 a3 am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n7 (e9 M) (g3 M) (g5&&&M) 1 0 zs S
lemma Y6 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=dV hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma eF (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l9,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K3 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (CC r M))
def l8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t6 M d (AH j0)
 let raw:=(A.map (fun x=>CC x M)).filter (fun y=>!CD y 0&&!CD y M)
 (u8 raw []).map (G7 e f)
def y3 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t6 M d (AH j0)
 CD (CC M d0) M &&
 CD d (CC g5 M)&&!CD d 0&&!CD d M &&
 CD h (xor M d) &&
 CD k (2^g.length - 1) &&
 CD i (f9 e.length) &&
 CD j (l6 K e) &&
 CE K 15 &&
 e.all (fun p=>CD (CC p.1 M) p.1 &&
  !CD (CC g5 p.1) 0&&!CD (CC g5 p.1) p.1 &&
  CE 1 p.2&&CE p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (E7 M g e) &&
 A.all (fun x=>let y:=CC x M;CD y 0||CD y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>CC x M)).contains w.tt)
def d8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t6 M d (AH j0)
 CD (CC M d0) M &&
 CD d (CC g5 M)&&!CD d 0&&!CD d M &&
 CD g (xor M d) &&
 CD j (2^f.length - 1) &&
 CD h (f9 e.length) &&
 CD i (l6 K e) &&
 CE K 15 &&
 e.all (fun p=>CD (CC p.1 M) p.1 &&
  !CD (CC g5 p.1) 0&&!CD (CC g5 p.1) p.1 &&
  CE 1 p.2&&CE p.2 (16+K))
def i9 (M d f g:ℕ):ac :=
 let e:=t6 M d (AH j0)
 CD (CC M d0) M &&
 CD d (CC g5 M)&&!CD d 0&&!CD d M &&
 CD f (xor M d) &&
 CD g (2^e.length - 1)
def a7 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 CD e (f9 d.length) &&
 CD f (l6 K d) &&
 CE K 15 &&
 d.all (fun p=>CD (CC p.1 M) p.1 &&
  !CD (CC g5 p.1) 0&&!CD (CC g5 p.1) p.1 &&
  CE 1 p.2&&CE p.2 (16+K))
lemma a8 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:i9 M d e i=AB)
  (hl:a7 M g h K f=AB) :
  d8 M d e i g h K f=AB:=by
 unfold d8;unfold i9 at hb;unfold a7 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma eB (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  y3 M d g j h i K f e A =
   (d8 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E7 M (t6 M d (AH j0)) f) &&
   A.all (fun x=>let y:=CC x M;CD y 0||CD y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>CC x M)).contains w.tt)):=rfl
lemma Hc:∀ (xs d:W ℕ) (y:ℕ),y ∈ u8 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u8]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AB
  . have hx:x ∈ d:=bu.mp hc;rw[u8,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u8,ite_eq_right hc,ih,aN,aN];tauto
lemma eC:∀ (xs d:W ℕ),d.Nodup->(u8 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[u8,ite_eq_left hc];exact ih d h
  . rw[u8,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma hU (d e:W (ℕ×ℕ)) (w:ℕ):(G7 d e w).tt=w:=rfl
lemma fI (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (G7 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,hU]
lemma Hg (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l8 M d e A).map J.tt =
   u8 ((A.map (fun x=>CC x M)).filter (fun y=>!CD y 0&&!CD y M)) [] :=
 fI _ _ _
lemma fG {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:CC y M=y)
  (h0:CD y 0=AC) (h1:CD y M=AC) :
  E7 M d e (G7 d e y)=AB:=by
 unfold E7 G7;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma He {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ l8 M d e A) :
  ∃ x ∈ A,w=G7 (t6 M d (AH j0)) e (CC x M) /\
   CD (CC x M) 0=AC/\CD (CC x M) M=AC:=by
 simp only[l8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Hc _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ah {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d8 M d f j g i K e=AB) :
  y3 M d f j g i K e (l8 M d e A) A=AB:=by
 rw[eB,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Hg];exact eC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=He hw;exact fG (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (CD (CC x M) 0||CD (CC x M) M ||
    ((l8 M d e A).map J.tt).contains (CC x M))=AB
   rw[Hg]
   cases h0:CD (CC x M) 0
   . cases h1:CD (CC x M) M
     . simp only[ao];apply bu.mpr;apply (Hc _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=He hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma H {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fQ ha hl
lemma cI {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:U M A k2):U M A k1 :=
 fun hb=>h (J2 hb d (le_refl 1))
lemma dF {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma bY {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (D8 (J2 (Fv (o3 d)) f (le_refl 1)) hS)
lemma Hb {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:y3 M d xe zv m o K e z A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>K3 M zu l&&x5 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n7 (e9 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset) :
  V M A K zu:=by
 unfold y3 at zr
 simp only[ah,cj,BZ,CA,i0,r6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t6 M d (AH j0)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Al M d (AH j0)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g5&&&p.1:=by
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
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  Q9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l9,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n7 (e9 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=o3 hpor'
 have zt:l.length<=K+1:=by
  have:=o6 htr';rw[bR za,cb] at this;omega
 have xn:=P3 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=J8 j (by omega)
 have zb:=m1 e.length (l6 K e) (f8 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q7 (fun M'=>l9 M' A) e K 1 (o - f8 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l9 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f8 l)&&&m=m:=by
  rw[x1];exact D5 (avM_fn:=fun M'=>l9 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=D3 v j htr';rw[hl,A0] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < j0,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < j0
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < j0,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < j0
      . by_cases z0:M.testBit b=AB
        . have y1:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Aa,J7,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x5 zv m o K l=AB:=by
  unfold x5;simp only[yh,aj,ak,ah,CA,BZ,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:CD l.length (K+1)
    . simp only[aj];exact D3 v j htr'
    . simp only[ai];exact B7 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Z3 v za j htr' t h
    . rfl
 have zw:K3 M zu l=AB:=by
  simp only[K3,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>K3 M zu l&&x5 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma cQ {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:y3 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:x5 zn o j K f=AB ->
   !k9 M d ze zn o K AB 0 (sub j (f8 f)) f=AB) :
  V M A K A:=by
 unfold y3 at zt
 simp only[ah,cj,BZ,CA,i0,r6,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t6 M d (AH j0)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Al M d (AH j0)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g5&&&p.1:=by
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
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>Q9 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l9,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n7 (e9 M) (g3 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=o3 hpor'
 have zu:f.length<=K+1:=by
  have:=o6 htr';rw[bR g,cb] at this;omega
 have xh:=P3 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=J8 m (by omega)
 have zc:=m1 e.length (l6 K e) (f8 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q7 (fun M'=>l9 M' A) e K 1 (j - f8 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l9 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f8 f)&&&o=o:=by
  rw[zj];exact D5 (avM_fn:=fun M'=>l9 M' A) v g m zi htr' z
 have yb:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=D3 r m htr';rw[hl,A0] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < j0,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < j0
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < j0,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < j0
      . by_cases za:M.testBit b=AB
        . have xw:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Aa,J7,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:x5 zn o j K f=AB:=by
  unfold x5;simp only[yb,aj,ak,ah,CA,BZ,i0];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:CD f.length (K+1)
    . simp only[aj];exact D3 r m htr'
    . simp only[ai];exact B7 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Z3 r g m htr' z h
    . rfl
 have h1:=Gp (avM_fn:=fun M'=>l9 M' A) xm xl r v K AB 0
  (j - f8 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k9 M d ze zn o K AB 0 (j - f8 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma y0 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d8 M d f j g h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f8 (l8 M d e A)),l8 M d e A⟩]:W g8).all
   (fun s=>!k9 M d f j g K AB s.ls s.pz s.ws)=AB) :
  V M A K A :=
 cQ (Ah k) hL (fun _=>by simpa using i)
lemma cS {K m:ℕ}
  (d:a3.all (fun x=>(CC x d0==x)&&(x != 0)&&(x != d0))=AB)
  (h:V d0 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n7 (e9 d0) (g3 d0) g5 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d0=x/\x≠0/\x≠d0:=by
  have hp:=bt.mp d x (Q4 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g5&&&d0=g5:=I5.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b6 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':U M A' k):U M A k:=cW h h'
lemma a6 (am:ℕ) {M k:ℕ} (h:c8 M k):U M (B am) k:=cE am h
lemma Fo {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:U M A k2):U M A k1:=cI d h
lemma a9 {M k:ℕ} (h:c8 M k):U M a3 k:=h
lemma d5 {M k:ℕ} (h:U M a3 k):c8 M k:=h
lemma c6 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=eF w hA h1 h2
lemma c5 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d:=dF e h
lemma l4 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=bY d h
lemma i5 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=Y6 h
lemma O {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=N (O (O h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=N h
def R8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>CC a M)).filter (fun y=>!CD y 0&&!CD y M)
lemma Fs {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ R8 M A<->x ∈ l9 M A:=by
 simp only[R8,l9,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=CD (n0 xs M) M'&&CD (n0 xs (CC g5 M)) (CC g5 M')&&(R8 M A).all (fun x=>(R8 M' A').contains (n0 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AB)
  (h:U M' A' k):U M A k:=by
 unfold X at d;simp only[ah,BZ,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=cP xs M (g5&&&M) k 1 (l9 M A) hb;rw[hM,hT] at hb';apply h;apply D8 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Fs.mp (e x (Fs.mpr hx))
lemma Ae:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A4
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (Q4 xs (m/2) x e),Ae xs (m/2) d.2⟩
  . exact Ae xs (m/2) d.2
def h8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=CD (CC M_sub d0) M_sub&&!CD (CC g5 M_sub) 0&&!CD (CC g5 M_sub) M_sub&&CE K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma i2 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(CC x d0==x)&&(x != 0)&&(x != d0))=AB)
  (z1:a3.Nodup)
  (d:h8 M_sub K_sub K (B m)=AB)
  (hL:U M_sub (B m) K_sub) :
  V d0 (B m) K (B m):=by
 unfold h8 at d;simp only[ah,cj,BZ,CA,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g5&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g5&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g5&&&d0=g5:=I5.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d0=x/\x≠0/\x≠d0:=by
  have hp:=bt.mp p x (Q4 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l9,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o3 k
 have g:∀ t ∈ (B m).toFinset,k4 M_sub (l9 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ft j z0 z zs 1 (B m).toFinset (l9 M_sub (B m)) y g;have q:(B m).Nodup:=Ae a3 m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AB)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AB)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (J2 z2 e (le_refl 1))
def E0 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g8
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g8) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g8) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l7 e l) (CD len K))
       (CD (d4 AC l) e)
       (CD len (K+1))))
    (!f.isEmpty&&CD cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W g8) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g8)
       (AA (motive:=fun _=>W g8) []
        (E0 e d K g M ws sufsTl len pz cut1 f)
        (CD (CB cut1 h) e))
       []
       (g.any (fun r=>CD (CC r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g8) []
       (O3 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g8) []
         (O3 (CB cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g8) []
           (E0 e d K g M ws sufsTl (CG len) pz' cut1' (w::f))
           (CD (CB cut1' h) e))
         (CD (CC pz' d) d))
       (CE (CG len) (K+1))
     om++incl)
    sufs
def u9 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g8:=E0 h e K g M d (E8 AB d) 0 f 0 []
lemma fE (l1 l2:W J):f8 (l1++l2)=f8 l1+f8 l2:=by
 induction l1 with
 | nil=>simp[f8]
 | cons w ws ih=>change w.c+f8 (ws++l2)=(w.c+f8 ws)+f8 l2;omega
lemma fM {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t0,r9];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Y8 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=AC:=by
 rw[m2];simp only[AQ];intro w hw;have h1:=fM (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Fw {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d9 M d f w) (h:d4 AC ws=2^d.length - 1) :
  d4 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m2,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m2,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Y8 g r i,ax];simp[hr]
lemma Fq {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:d4 AB (l1++l2)=2^d.length - 1) :
  CB (d4 AB l1) (d4 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 AB l1)|||(d4 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z6,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m2,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 AB ws).testBit r=AB:=by
      rw[m2,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BW]
 . have j:d.length<=r:=by omega
   rw[Y8 h r j,Y8 g r j,ax];simp[hr]
lemma dB {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l6 K d - f8 (p++q))&&&f9 d.length=f9 d.length) :
  (l6 K d - f8 p)&&&f9 d.length=f9 d.length:=by
 have u:=P3 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=J8 n (by omega);have j:=J8 m (by simp at t;omega)
 have i:=m1 d.length (l6 K d) (f8 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m1 d.length (l6 K d) (f8 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u4 d.length _ i.1] at hg;rw[u4 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g9 p f<=g9 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g9]
  | cons w ws ih=>simp only[ci,g9];exact Nat.add_le_add_left ih _
 omega
lemma Fr {M K:ℕ} {e:W (ℕ×ℕ)} {DC:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ DC,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e DC w) ->
   K3 M zb (d.reverse++l2)=AB ->
   x5 (2^e.length - 1) (f9 DC.length) (l6 K DC) K (d.reverse++l2)=AB ->
   (⟨0,l6 K DC - f8 (d.reverse++l2),d.reverse++l2⟩:g8) ∈
    E0 (2^e.length - 1) (f9 DC.length) K zb M ws (E8 AB ws)
     d.length (l6 K DC - f8 d.reverse) (d4 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x5 at q;simp only[ah,cj,CA,BZ,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fw o hnc
  unfold E0
  have zi:(!d.isEmpty&&CD (d4 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (l7 (2^e.length - 1) d.reverse) (CD d.length K))
    (CD (d4 AC d.reverse) (2^e.length - 1))
    (CD d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[g4]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l6 K DC - f8 d.reverse,d.reverse⟩:g8) ∈
   AA (motive:=fun _=>W g8) [] [⟨0,l6 K DC - f8 d.reverse,d.reverse⟩]
    (AA
     (AA AB (l7 (2^e.length - 1) d.reverse) (CD d.length K))
     (CD (d4 AC d.reverse) (2^e.length - 1))
     (CD d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e DC x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e DC w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e DC x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e DC x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold x5 at i;simp only[ah,cj,CA,BZ,i0] at i
  have l:d4 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fw zm hnc
  rw[fC AB (w::ws)];unfold E0;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>CD (CC r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>CD (CC r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:CC r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:CB (d4 AB d.reverse) (d4 AB ws)=2^e.length - 1 :=
    Fq hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e DC x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:CE (CG d.length) (K+1)=AB:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[CV,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f8 (w::d).reverse=f8 d.reverse+w.c:=by
    rw[be,fE];change f8 d.reverse+(w.c+0)=_;omega
   have zf:sub (l6 K DC - f8 d.reverse) w.c =
     l6 K DC - f8 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e DC x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e DC x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l6 K DC - f8 (w::d).reverse)&&&f9 DC.length =
     f9 DC.length:=by
    apply dB zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:CB (d4 AB d.reverse) w.s1=d4 AB (w::d).reverse:=by
    rw[be,z6];change (d4 AB d.reverse)|||w.s1=(d4 AB d.reverse)|||(w.s1|||0);simp
   have k:CB (d4 AB (w::d).reverse) (d4 AB ws)=2^e.length - 1:=by
    apply Fq hsub' m j;rw[n];exact l
   simp only[s,g4,↓reduceIte,Bh,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e DC x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma dX {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:y3 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(u9 zf k g K zr M m).all
   (fun s=>!k9 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  V M A K zr:=by
 have zz:=zc;unfold y3 at zc
 simp only[ah,cj,BZ,CA,i0,r6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t6 M e (AH j0)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=Al M e (AH j0)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (e9 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g5&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>Q9 (zd w hw);apply Hb zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f8 l,l⟩:g8) ∈ u9 zf k g K zr M m:=by
  unfold u9;rw[zi,r,t]
  have h1:=Fr xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f8,d4] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o3 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o6 htr';rw[bR zj,cb] at this;omega
 have x1:=P3 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=J8 zg (by omega)
 have y:=m1 d.length (l6 K d) (f8 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q7 (fun M'=>l9 M' A) d K 1 (g - f8 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l9 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Gp (avM_fn:=fun M'=>l9 M' A) xe xd zn o K AB 0
  (g - f8 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f8 l,l⟩ ze;change !k9 M e z1 zf k K AB 0 (g - f8 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d8 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u9 j f h K k M (l8 M d e A)).all
   (fun s=>!k9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  V M A K k :=
 dX (Ah l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d8 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u9 j f h K [] M (l8 M d e A)).all
   (fun s=>!k9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  U M A K :=
 Y6 (b8 k hL i)
lemma m9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d8 M d g j f h K e=AB)
  (hL:∀ p ∈ e,c8 p.1 (p.2 - 1))
  (i:(u9 j f h K [] M (l8 M d e a3)).all
   (fun s=>!k9 M d g j f K AB s.ls s.pz s.ws)=AB) :
  c8 M K :=
 Gn (d7 k (fun p hp=>dG (hL p hp)) i)
abbrev w9 (cell DA ngoal DM DD k:ℕ) (s:g8):ac :=
 !k9 cell DA ngoal DM DD k AB s.ls s.pz s.ws
abbrev Hp (cell DA ngoal DM DD k:ℕ) (q:ac×g8):ac :=
 !k9 cell DA ngoal DM DD k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u9 M60 GD BI K req M (l8 M T L A)).all (w9 M T NG M60 GD K)
lemma eY {K u t:ℕ} {masks:W ℕ}
  (z1:d8 d0 g5 t u 0 0 K []=AB)
  (v:a3.all (fun x=>(CC x d0==x)&&(x != 0)&&(x != d0))=AB)
  (z0:(u9 u 0 0 K [] d0 (l8 d0 g5 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=AB)
  (every:∀ m ∈ masks,V d0 (B m) K (B m)) :
  c8 d0 K:=by
 have d:=Ah (A:=a3) z1;have z:=d;unfold y3 at d
 simp only[ah,cj,BZ,CA,i0,r6,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t6 d0 g5 (AH j0)
 have k:∀ w ∈ l8 d0 g5 [] a3,d9 d0 r [] w :=
  fun w hw=>Q9 (g w hw)
 apply Gn;apply Y6;apply Hb z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l8 d0 g5 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f8 l,l⟩:g8) ∈
   u9 u 0 0 K [] d0 (l8 d0 g5 [] a3):=by
  unfold u9
  have h1:=Fr (DC:=[]) z2 (fun _ h=>by cases h)
   (l8 d0 g5 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f9,l6] using y)
  rw[q];simpa[f8,d4,f9,l6] using h1
 have h:=bt.mp z0 ⟨0,0 - f8 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact cS v (every m hm) zs hz hp
abbrev dg:=[(27917395584,8)]
abbrev dh:=[(988524160,10)]
abbrev di:=[(64440241980,10)]
abbrev dj:=[(61083746360,9)]
abbrev dk:=[(64356093632,11)]
abbrev dl:=[(30072225792,8)]
abbrev dm:=[(1056698240,11)]
abbrev dn:=[(1022361660,10)]
abbrev dp:=[(954207744,6),(954204160,4)]
abbrev dq:=[(13634868,8)]
abbrev dr:=B 3071
abbrev ds:=B 3967
abbrev dt:=B 4079
abbrev du:=B 4091
abbrev dv:=B 3583
abbrev dw:=B 4031
abbrev dx:=B 4087
abbrev dy:=B 2047
abbrev dz:=B 4063
abbrev ea:=B 3839
abbrev eb:=B 4094
abbrev ec:=B 4093
abbrev ed:=B 3963
abbrev ee:=B 3067
abbrev ef:=B 3835
abbrev eg:=B 3579
abbrev eh:=B 3069
abbrev ei:=B 3070
abbrev ej:=B 3063
abbrev ek:=B 3055
abbrev el:=B 3965
abbrev em:=B 3959
abbrev en:=B 3039
abbrev eo:=B 4027
abbrev ep:=B 2046
abbrev er:=B 2043
abbrev es:=B 3951
abbrev et:=B 3582
abbrev eu:=B 4030
abbrev ev:=B 4015
abbrev ew:=B 3567
abbrev ex:=B 2039
abbrev ey:=B 3831
abbrev ez:=B 3575
abbrev fa:=B 4029
abbrev fb:=B 4023
abbrev fc:=B 2031
abbrev fd:=B 3999
abbrev fe:=B 3935
abbrev ff:=B 3966
abbrev fg:=B 3837
abbrev fh:=B 3581
abbrev fj:=B 3838
abbrev fk:=B 3823
abbrev fl:=B 3551
abbrev fm:=B 3455
abbrev fo:=B 2045
abbrev fp:=34905131040
abbrev fq:=1056964608
abbrev fr:=67645734912
abbrev fs:=17452565520
abbrev ft:=16515072
abbrev fu:=4363141380
abbrev fv:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fw:=2181570690
abbrev fx:=8726282760
abbrev fy:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fz:=0x7ffffffffffffffffffffffff
abbrev ga:=0x7fffffffffffffff
abbrev gb:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gc:=258048
abbrev gf:=0xfffffffffffffffffffffffff
abbrev gg:=65446871100
abbrev gh:=0xffffffffffffffff
abbrev gi:=1056698240
abbrev gj:=988524160
abbrev gk:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gl:=32220243840
abbrev gm:=64356093691
abbrev gn:=66588503998
abbrev gp:=1090785345
abbrev gq:=1022365500
abbrev gr:=65447116800
abbrev gu:=67628691328
abbrev gv:=0xfffffffffffffff
abbrev gw:=937393655
abbrev gx:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gy:=46903593664
abbrev gz:=0x7ffffffff
abbrev ia:=0x20820820
abbrev ib:=63250108090
abbrev ic:=61083749944
abbrev ie:=0x820820
abbrev ig:=67628437438
abbrev ii:=1056698302
abbrev ij:=0xffffffffffffffffffffffff
abbrev ik:=67628687360
abbrev il:=0x20820820820820820820820820820820820820820820820820820820820820820
abbrev im:=28998219456
abbrev io:=920128950
abbrev ip:=0x20820820820820820820820820820820820820820820820
abbrev iq:=51266908160
abbrev ir:=869010675
abbrev it:=0x20820820820
abbrev iu:=0x820820820820
abbrev iv:=68719218687
abbrev iw:=63265549952
abbrev ix:=920350080
abbrev iy:=33294251968
abbrev iz:=1022361660
abbrev ja:=46892321515
abbrev jb:=65447120640
abbrev jc:=0x7fffffffffffff
abbrev jd:=65446874940
abbrev je:=62277267130
abbrev jf:=61083746304
abbrev jg:=0x20820820820820820
abbrev jh:=64440241980
abbrev ji:=27924211328
abbrev jj:=0xfffffffff
abbrev jk:=0x820820820
abbrev jl:=0x20820
abbrev jm:=9123161446
abbrev jn:=886259712
abbrev jo:=664697280
abbrev jp:=27917395584
abbrev jq:=13847808
abbrev jr:=954204160
abbrev js:=61083746360
abbrev jt:=27924209664
abbrev ju:=838864050
abbrev jv:=834928689
abbrev jw:=749912064
abbrev jx:=0x820820820820820
abbrev jy:=664537575
abbrev jz:=596379840
abbrev kc:=587204835
abbrev kd:=14380416
abbrev ke:=13581555
abbrev kf:=10385856
abbrev kg:=5858688
abbrev kh:=4793472
abbrev kk:=937168375
abbrev kl:=61083975680
abbrev km:=28998108864
abbrev kn:=647498112
abbrev ko:=44722028544
abbrev kp:=32220120990
abbrev kq:=27924104832
abbrev kr:=26850100800
abbrev ks:=0x7ffffffffffffffffffffff
abbrev kt:=903086133
abbrev ku:=7989120
abbrev kv:=61069066296
abbrev kx:=59596315289
abbrev ky:=49404370944
abbrev kz:=26178748416
abbrev la:=21480161280
abbrev lc:=988286592
abbrev ld:=0x820820820820820820820
abbrev lf:=64440487740
abbrev lg:=64440238140
abbrev lh:=64356093632
abbrev li:=57985436312
abbrev lj:=56374591512
abbrev lk:=55300065945
abbrev ll:=45108338688
abbrev lm:=45097328682
abbrev ln:=954204216
abbrev lp:=939527736
abbrev lq:=302064768
abbrev lr:=0xffffffffffffff
abbrev lu:=0x20820820820820
abbrev lv:=5059776
abbrev lw:=0xfffff
abbrev lx:=971247225
abbrev ly:=715653120
abbrev lz:=540248704
abbrev ma:=516449536
abbrev mb:=6124992
abbrev md:=58522307200
abbrev me:=5326080
abbrev mf:=4981971
abbrev mg:=47994372140
abbrev mh:=28998108891
abbrev mi:=26172458496
abbrev mj:=0x820820820820820820
abbrev ml:=9106384128
abbrev mm:=9072279588
abbrev mo:=9056027746
abbrev mq:=8603067686
abbrev mr:=1864128
abbrev ms:=749734656
abbrev mt:=538384529
abbrev mu:=399009126
abbrev mv:=56374820864
abbrev mw:=0x820820820820820820820820820
abbrev mx:=954433536
abbrev my:=886046772
abbrev mz:=783998976
abbrev nd:=340869120
abbrev nf:=9072295936
abbrev ng:=62174527545
abbrev nh:=61218229881
abbrev ni:=61218229824
abbrev nj:=51118272
abbrev nl:=47994552320
abbrev nm:=33814345664
abbrev nn:=20403556992
abbrev np:=15036113792
abbrev nq:=1056440382
abbrev nr:=1022365440
abbrev nt:=539200128
abbrev nv:=449324032
abbrev nx:=12586032
abbrev ny:=0x3ffffffffffff
abbrev nz:=0x229a89679e8a28a28a28a28a289659628a29228a59659659659659659659669a6
abbrev oa:=208050
abbrev ob:=1022611200
abbrev oc:=973319808
abbrev od:=954437120
abbrev oe:=647495680
abbrev og:=60144222264
abbrev oh:=60129545784
abbrev oi:=540019224
abbrev oj:=49404373934
abbrev ol:=482346276
abbrev oo:=47256354816
abbrev oq:=30541873180
abbrev os:=301991058
abbrev ot:=24699572864
abbrev ou:=23625564800
abbrev ov:=15032443776
abbrev ow:=91520
abbrev ox:=145635
abbrev oy:=12848241
abbrev oz:=10119552
abbrev pa:=10117120
abbrev pb:=988524218
abbrev pc:=971247168
abbrev pd:=920346624
abbrev pe:=8594679040
abbrev pf:=698616384
abbrev pg:=540248728
abbrev ph:=516449574
abbrev pk:=382207270
abbrev pl:=340787220
abbrev pm:=9320640
abbrev pn:=67612438400
abbrev po:=65514246013
abbrev pp:=59596081817
abbrev pt:=58522077848
abbrev pu:=54223964824
abbrev pv:=49392315310
abbrev pw:=47256174636
abbrev px:=44711280681
abbrev py:=42416377856
abbrev ra:=38664290304
abbrev rb:=32212379520
abbrev rc:=30072225792
abbrev rd:=27917289114
abbrev re:=13086277632
abbrev rf:=11814044352
abbrev rg:=11811205824
abbrev rh:=0x8a071a5c5504543582
abbrev ri:=0x71959344b34a3c9407
abbrev rj:=0x7135506cd5ca449747
abbrev rk:=0x6d85520c0
abbrev rl:=988520448
abbrev rm:=939757056
abbrev rn:=886046720
abbrev ro:=664694784
abbrev rp:=443131520
abbrev rq:=9123136870
abbrev rr:=9106359590
abbrev rt:=9026143266
abbrev ru:=8850530304
abbrev rv:=8594662464
abbrev rx:=15978240
abbrev ry:=14380470
abbrev rz:=13315250
abbrev sc:=13048896
abbrev sd:=0x5c55434c1480
abbrev se:=0x258618a79e79e79e49649a69a59a18e39e79e79e18e7926
abbrev sf:=65446874880
abbrev sg:=65431392000
abbrev sh:=64440487680
abbrev si:=61083749888
abbrev sj:=5857280
abbrev sk:=58522304512
abbrev sl:=56720621620
abbrev sn:=56374823424
abbrev so:=56374594072
abbrev sp:=54226291328
abbrev sq:=53687323288
abbrev sr:=52078578200
abbrev ss:=47244820524
abbrev su:=31632774976
abbrev sv:=30534649600
abbrev sw:=30064887552
abbrev sx:=28353603200
abbrev sy:=28353496730
abbrev s2:=12888096768
abbrev s3:=11814043648
abbrev s4:=0x7196d86987d078f8cb44b8098878463865c5503581540
abbrev s5:=0x5c54c1480
abbrev s6:=0x3ffff
abbrev s7:=954207744
abbrev s8:=817889328
abbrev s9:=749731884
abbrev ta:=537921680
abbrev tb:=477103900
abbrev tc:=15445632
abbrev td:=13844532
abbrev te:=13634868
abbrev tf:=0x71a2885c55045824c1480
abbrev tg:=0x6d77167552c98458848c3
abbrev th:=0x38d44c48b58a4c85075c6
abbrev ti:=9106382848
abbrev tj:=9072297216
abbrev tk:=9072280868
abbrev tm:=9039258624
abbrev tn:=9005171744
abbrev tp:=8589943842
abbrev tq:=6030807
abbrev tr:=4981952
abbrev ts:=2884288
abbrev tu:=1022607360
abbrev tv:=66588500030
abbrev tw:=63265546298
abbrev tx:=63265546240
abbrev ty:=63250345600
abbrev tz:=56720621568
abbrev ua:=50164067200
abbrev ub:=47994372096
abbrev uc:=47256354860
abbrev ud:=45812809728
abbrev ue:=38120196736
abbrev uf:=32220241920
abbrev ug:=32220119070
abbrev uh:=27269531200
abbrev ui:=26850099200
abbrev uj:=16110121920
abbrev uk:=15732540
abbrev ul:=15267324800
abbrev um:=14377014
abbrev uo:=14176801600
abbrev uq:=13086228492
abbrev ur:=11811205120
abbrev ut:=10907811840
abbrev uu:=10905231360
abbrev uv:=0x8e25d6450
abbrev uw:=0x8df5d32c7141
abbrev ux:=0x8a18e3968928a28a249249239e78e69a3968
abbrev uy:=0x820820820820820820820820820820820820
abbrev uz:=0x81f38d58a5494c8507
abbrev va:=0x7548d270e58d88c6c85478465c54c54442c3
abbrev vb:=0x71a2885c5504543582
abbrev vc:=0x6d771675565344f2c9
abbrev vd:=0x4043c3382341
abbrev ve:=973082298
abbrev vf:=920128896
abbrev vg:=872415284
abbrev vh:=869010624
abbrev vi:=869007411
abbrev vj:=839068800
abbrev vk:=839065650
abbrev vl:=805309488
abbrev vm:=7190208
abbrev vn:=687868521
abbrev vo:=630607872
abbrev vp:=5768598
abbrev vq:=562298913
abbrev vr:=540016664
abbrev vs:=538318976
abbrev vt:=538118272
abbrev vu:=537135249
abbrev vv:=4744448
abbrev vw:=443025050
abbrev vx:=398984550
abbrev vy:=382231808
abbrev vz:=331875426
abbrev wc:=238609280
abbrev wd:=126378304
abbrev we:=0x279e59659658a28a28a59659248e28a5965
abbrev wf:=0x228a2
abbrev wg:=0x20820820820820820820820820820820820
abbrev wh:=8783396928
abbrev wi:=0x289e79e69e59648a29a69e29e28a38a6
abbrev wj:=0x20820820820820820820820820820820
abbrev wk:=9177280
abbrev wl:=6923904
abbrev wm:=50344128
abbrev wn:=13847860
abbrev wo:=13048945
abbrev wp:=13045809
abbrev wq:=12249984
abbrev wr:=0x7135506cd5ca449747185484303601
abbrev wt:=0x6da5548d189084e
abbrev wu:=0x279659659669a69a69a69a68a28a3
abbrev wv:=0x20820820820820820820820820820
abbrev ww:=920350134
abbrev wx:=801045440
abbrev wy:=766774125
abbrev wz:=749734700
abbrev xd:=715825152
abbrev xe:=704815146
abbrev xf:=704643114
abbrev xg:=323826880
abbrev xh:=65447116860
abbrev xi:=65431146300
abbrev xj:=64440483900
abbrev xk:=64356089915
abbrev xl:=63265308730
abbrev xm:=61069069880
abbrev xn:=60144455224
abbrev xo:=59992968695
abbrev xp:=58902187446
abbrev xq:=56720834560
abbrev xr:=55848206388
abbrev xt:=55837952536
abbrev xu:=55300065920
abbrev xv:=54525955200
abbrev xw:=53152579609
abbrev xx:=50175937408
abbrev xy:=49404373888
abbrev xz:=48330181485
abbrev ya:=47994374912
abbrev yc:=47983018028
abbrev yd:=47983017984
abbrev ye:=47982837804
abbrev yf:=47256177452
abbrev yg:=46903767040
abbrev yh:=46892497600
abbrev yi:=46892494848
abbrev yj:=46182349504
abbrev yk:=46171077355
abbrev yl:=45801971712
abbrev ym:=44722031168
abbrev yn:=44711283305
abbrev yo:=44023414825
abbrev yp:=32220120960
abbrev yq:=30541987840
abbrev yr:=30541874944
abbrev yu:=30064772892
abbrev yv:=29451204288
abbrev yw:=29451093723
abbrev yx:=28360312448
abbrev yy:=28353601536
abbrev yz:=27924103194
abbrev zd:=27269529600
abbrev ze:=26843547200
abbrev zf:=25769903616
abbrev zg:=20403454592
abbrev zh:=19329548928
abbrev zi:=15270936590
abbrev zj:=15036112896
abbrev zk:=13958697792
abbrev zl:=13086229248
abbrev zm:=11998593728
abbrev zn:=11995754496
abbrev zo:=10905190410
abbrev zp:=10737459210
abbrev zq:=0x9e59a69249659669a69a28a18e4
abbrev zr:=0x9a59659649238e5965961861924
abbrev zt:=0x81f8de38d44c48b5494c85075c6
abbrev zu:=0x718286100
abbrev zv:=0x698512206
abbrev zw:=0x5d32c7141
abbrev zx:=0x44b3c9388
abbrev zy:=0x4043c3382
abbrev zz:=0x404341300
abbrev L0:=7456512
abbrev St:=3728256
abbrev aa0:=9114772800
abbrev aa1:=9056027712
abbrev aa2:=9021947936
abbrev aa3:=8602535204
abbrev aa4:=8594679104
abbrev aa5:=8594662400
abbrev aa6:=8594654272
abbrev aa7:=14913024
abbrev aa8:=14646775
abbrev aa9:=14110773
abbrev ab0:=13897077
abbrev ab1:=13844480
abbrev ab2:=13116514
abbrev ab3:=1056694334
abbrev ab4:=1056694272
abbrev ab5:=1022607420
abbrev ab6:=1005326075
abbrev ab7:=0xffffffff
abbrev ab8:=0x8e281e5d65122852c4243182
abbrev ab9:=0x6176567137521851c42812c0
abbrev ac0:=0x38d58a4c8507
abbrev ac1:=0x21864921
abbrev ac2:=0x269e79e79e79649238a38a2
abbrev ac3:=0x20820820820820820820820
abbrev ac4:=988520506
abbrev ac5:=971480640
abbrev ac6:=954433592
abbrev ac7:=954207800
abbrev ac8:=937390135
abbrev ac9:=920346678
abbrev ad0:=886259764
abbrev ad1:=852176000
abbrev ad2:=851971250
abbrev ad3:=838860850
abbrev ad4:=834928640
abbrev ad5:=738377772
abbrev ad6:=738197548
abbrev ad7:=732871360
abbrev ad8:=732695232
abbrev ad9:=715827840
abbrev ae0:=704645802
abbrev ae1:=681574440
abbrev ae2:=620757029
abbrev ae3:=562300992
abbrev ae4:=540246040
abbrev ae5:=539232793
abbrev ae6:=539200152
abbrev ae7:=539197464
abbrev ae8:=538970752
abbrev ae9:=538183825
abbrev af0:=516423718
abbrev af1:=477218560
abbrev af2:=449324066
abbrev af3:=449315840
abbrev af4:=432014432
abbrev af5:=432014400
abbrev af6:=415237120
abbrev af7:=323749075
abbrev af8:=318768339
abbrev af9:=0xa299269a79259a69628e3
abbrev ag0:=0x9638e28e39248638e38e1
abbrev ag1:=0x8df5d32c73454043c3382
abbrev ag2:=0x8a071a2885c5504543582
abbrev ag3:=0x8a051054f58e4cd48c288
abbrev ag4:=0x89f71944b34a3c9388407
abbrev ag5:=0x89e7182865c54845434c1
abbrev ag6:=0x8669239658e39658e4925
abbrev ag7:=0x8578d581444f6c5743682
abbrev ag8:=9853248
abbrev ag9:=7722816
abbrev ah0:=7341852
abbrev ah1:=6657600
abbrev ah2:=5767190
abbrev ah3:=5591040
abbrev ah4:=108160
abbrev ah5:=0x249218618648a28a28a2
abbrev ah6:=0x20820820820820820820
lemma h9:a3.all (fun x=>(Nat.land x d0==x)&&(x != 0)&&(x != d0))=AB:=by decide +kernel
lemma i3:a3.Nodup:=by decide +kernel
abbrev bW:CZ (ℕ×ℕ):=[]
abbrev aC:=[(29120,5)]
abbrev aD:CZ (ℕ×ℕ):=[]
abbrev aE:=[(jr,4)]
abbrev aG:CZ (ℕ×ℕ):=[]
abbrev aH:=[(1235,4)]
abbrev aI:=[(s7,6),(834931776,5)]
abbrev aJ:=[(wm,5),(kn,7),(ro,8)]
abbrev aK:=[(ab1,4)]
abbrev aL:=[(pa,5),(29120,5),(mr,7),(oz,7)]
abbrev aM:=[(kf,9)]
abbrev aO:CZ (ℕ×ℕ):=[]
abbrev aP:=[(mr,8)]
abbrev aQ:CZ (ℕ×ℕ):=[]
abbrev aR:CZ (ℕ×ℕ):=[]
abbrev aS:CZ (ℕ×ℕ):=[]
abbrev aT:=[(mr,7),(pm,6),(kn,6),(wm,5),(nj,5),(ro,8),(1835456,5)]
abbrev aU:=[(jo,10)]
abbrev aV:=[(9439524,5),(me,5),(jq,7),(td,7)]
abbrev aW:=[(iz,9),(oe,5),(ly,5),(xf,5),(ad3,5)]
abbrev aX:=[(nq,10)]
abbrev aY:CZ (ℕ×ℕ):=[]
abbrev Ja:=[(45760,5)]
abbrev Jb:=[(rf,8)]
abbrev Jc:=[(ui,5)]
abbrev Jd:=[(kr,7),(kq,7),(ui,5)]
abbrev Je:CZ (ℕ×ℕ):=[]
abbrev Jf:=[(ab1,4),(nl,9),(rn,5),(jr,5),(la,5),(kz,5),(jf,7),(jn,7)]
abbrev Jg:=[(uq,5)]
abbrev Jh:=[(zm,9)]
abbrev Ji:=[(rf,8)]
abbrev Jj:=[(ut,5),(s3,5),(nj,5),(ts,5)]
abbrev Jk:=[(gy,10)]
abbrev Jl:=[(s7,6),(jr,5)]
abbrev Jm:=dp
abbrev Jn:=dp
abbrev Jo:=[(tw,11),(ac8,11),(lh,11),(zi,8),(ja,10),(zm,9),(nq,10),(wc,8),(rp,8),(nj,5)]
abbrev Jp:=[(kc,8)]
abbrev Jq:=[(jv,7),(kc,7)]
abbrev Jr:=[(jz,8)]
abbrev Js:=[(jz,7),(mf,6),(jv,6),(oy,6),(wk,5),(nj,5),(2275,5),(kc,7)]
abbrev Jt:=[(sj,5),(me,5),(ow,5)]
abbrev Ju:=[(pa,5)]
abbrev Jv:=[(ly,5),(783810606,8),(ah2,5)]
abbrev Jw:=[(jy,10),(jz,7),(vp,8),(1835456,5),(937164855,10),(mf,7)]
abbrev Jx:=[(me,5),(ow,5),(kh,5),(jq,7),(kg,8),(208000,5)]
abbrev Jy:=dg
abbrev Jz:=dg
abbrev Ka:=[(kq,7)]
abbrev Kb:=[(ov,7),(15032386446,7),(lm,7),(ss,7)]
abbrev Kc:=[(yf,9),(zp,5),(lm,7),(uc,9),(15036056462,9),(ky,9),(pv,10)]
abbrev Kd:=[(rd,8),(rf,8),(mf,8)]
abbrev Ke:=[(ky,9)]
abbrev Kf:=[(mi,5),(yr,8),(jf,7),(nr,8)]
abbrev Kg:=[(50176122880,10)]
abbrev Kh:=[(kq,6),(kr,6)]
abbrev Ki:=[(me,5),(ah3,5)]
abbrev Kj:=[(ro,8),(ll,6),(mz,8),(ky,8),(uu,5),(yi,8),(ur,5)]
abbrev Kk:CZ (ℕ×ℕ):=[]
abbrev Kl:=[(pm,6),(nj,5),(wm,5)]
abbrev Km:=[(ro,8),(xd,6),(s3,5),(ky,8),(ut,5),(mz,8),(yg,9)]
abbrev Kn:=[(ro,8),(xd,6),(ur,5),(s3,5),(ky,8),(ut,5),(mz,8),(yg,9)]
abbrev Ko:=[(lg,9),(ji,9)]
abbrev Kp:=dg
abbrev Kq:=[(kg,8)]
abbrev Kr:=[(ku,9)]
abbrev Ks:=[(23628178816,9)]
abbrev Kt:=dg
abbrev Ku:=[(jt,6),(sw,6),(ah4,5),(kh,5),(me,5),(yp,8)]
abbrev Kv:=di
abbrev Kw:=[(lf,11),(kp,10)]
abbrev Kx:=[(kd,9),(gl,10)]
abbrev Ky:=[(gl,10),(jh,10)]
abbrev Kz:=dl
abbrev La:=di
abbrev Lb:=[(66588503936,11)]
abbrev Lc:=di
abbrev Ld:=[(gl,10)]
abbrev Le:=di
abbrev Lf:=[(ji,9)]
abbrev Lg:=[(kp,10)]
abbrev Lh:CZ (ℕ×ℕ):=[]
abbrev Li:CZ (ℕ×ℕ):=[]
abbrev Lj:=[(kg,6),(wl,5),(St,5),(L0,5)]
abbrev Lk:=[(zj,6),(ov,6),(sw,6),(kq,6),(jt,6),(kg,6),(ku,7)]
abbrev Ll:=[(jt,7)]
abbrev Lm:=[(kr,6),(lv,6)]
abbrev Ln:CZ (ℕ×ℕ):=[]
abbrev Lo:=[(lv,6),(wl,5),(ah1,4)]
abbrev Lp:=[(vm,7),(lv,6),(jt,6),(kh,5)]
abbrev Lq:=[(vm,7)]
abbrev Lr:=[(lv,6)]
abbrev Ls:=[(jt,6),(vm,7),(kq,6),(lv,6),(kr,6)]
abbrev Lt:=[(ms,6)]
abbrev Lu:=[(td,6),(oz,6),(jq,6),(kg,6),(rz,7),(vp,6),(224694,7)]
abbrev Lv:=[(td,6),(oa,6),(gl,9),(kp,9),(sh,9),(xj,9),(kg,6),(jt,6),(jq,6),(oz,6),(xy,9),(ry,9)]
abbrev Lw:=[(lv,7),(tr,5),(kh,5),(ow,5),(5768576,5),(mr,7)]
abbrev Lx:=[(oz,6),(mr,6),(ag8,6),(pm,6)]
abbrev Ly:=[(lq,5),(ly,5),(rp,8),(rl,8)]
abbrev Lz:=[(ad1,8),(rl,8),(kh,5),(ly,5)]
abbrev Ma:CZ (ℕ×ℕ):=[]
abbrev Mb:=[(kh,5),(lq,5),(715655808,6)]
abbrev Mc:=[(rl,8),(lq,5),(kh,5),(tc,8),(oc,8)]
abbrev Md:=[(lq,5),(kh,5),(rl,8),(xd,6)]
abbrev Me:=[(wx,11),(iq,11),(gn,12),(mb,9),(kf,8),(ky,8),(mh,9),(gj,10),(lv,7),(ug,8),(ro,8),(ja,10),(ts,5),(vk,6)]
abbrev Mf:=[(um,8),(pd,8),(vk,6),(sj,5),(pa,5)]
abbrev Mg:=[(ir,10),(kc,7),(jz,7),(jv,7),(kt,9),(391906775,10),(jy,10)]
abbrev Mh:=[(ju,8),(oh,8),(rd,8)]
abbrev Mi:=[(145600,5),(pm,7),(ag8,6),(29120,5)]
abbrev Mj:=[(jr,5),(ln,6),(s9,6),(ad6,5)]
abbrev Mk:=[(15974460,7),(iz,8),(jw,6)]
abbrev Ml:=[(pm,7),(lv,6),(wo,7),(wp,4),(ox,7)]
abbrev Mm:=[(kf,9),(29120,5),(mb,8),(wo,7),(14114165,9),(ox,7),(ag8,6),(lv,6),(aa9,7),(ke,10)]
abbrev Mn:=[(jq,7)]
abbrev Mo:=[(rc,8),(jw,6),(re,5),(kl,8),(oo,8)]
abbrev Mp:=[(tq,9),(2275,5),(wk,5),(jz,7),(kc,7),(ir,10),(jy,10),(ab0,9),(oy,6)]
abbrev Mq:=[(ja,11)]
abbrev Mr:=[(ja,11)]
abbrev Ms:=[(kk,12)]
abbrev Mt:=[(gy,11)]
abbrev Mu:=[(kk,12)]
abbrev Mv:=[(xo,13)]
abbrev Mw:=[(sy,9)]
abbrev Mx:=[(oh,8)]
abbrev My:=[(oh,8)]
abbrev Mz:=[(ah3,5),(jq,7),(me,5)]
abbrev Na:=[(ve,9)]
abbrev Nb:=[(lp,6),(ju,7),(kv,6),(os,5),(3250,5)]
abbrev Nc:=[(pm,7),(ox,7)]
abbrev Nd:=[(oa,7),(kh,5),(nx,5)]
abbrev Nf:=[(rz,8)]
abbrev Ng:=[(oy,6),(pm,6),(mf,6),(lv,6),(2275,4),(ox,6),(oa,6),(rz,7),(wo,7),(sc,5),(wp,4)]
abbrev Nh:=[(js,8),(jv,6),(vq,4),(px,6),(ko,6)]
abbrev Ni:=[(kn,6),(jz,6),(vo,6),(kf,8)]
abbrev Nj:=[(xl,9),(ng,9)]
abbrev Nk:=[(yy,6)]
abbrev Nl:=[(af1,8),(uh,8),(zd,6),(357912576,6),(yq,8),(yr,8),(sv,8),(uo,8)]
abbrev Nm:=[(su,11)]
abbrev Nn:=[(km,9)]
abbrev No:=[(mb,9)]
abbrev Np:=[(mb,8),(kr,6),(zk,6),(uj,9),(im,9),(ts,5),(tr,5),(45760,5)]
abbrev Nq:=[(iy,11)]
abbrev Nr:=[(ae2,5),(kt,8),(jy,10),(jz,7),(kc,7),(gy,10),(px,6),(ko,6),(ir,10),(xz,9),(wy,9),(lx,9),(ng,9),(2275,5),(ad4,5),(wk,5),(nj,5),(nh,9),(tr,5),(tq,8),(ja,10),(51266715695,10),(33814218719,12),(po,11)]
abbrev Ns:=[(ts,5),(ly,5),(jz,7),(nj,5)]
abbrev Nt:=[(iz,9),(jf,7),(yc,9),(oq,9)]
abbrev Nu:=[(St,5)]
abbrev Nv:=[(rc,8),(jp,8),(ku,9),(np,9)]
abbrev Nw:=[(gr,11)]
abbrev Nx:=[(iz,9),(sy,9),(kt,9),(sf,10),(ib,10),(tw,11),(rp,8),(sv,8),(vw,8),(tb,8),(pl,5),(mi,5)]
abbrev Ny:=[(ms,7),(9439524,5)]
abbrev Nz:=[(mi,5),(oh,8),(si,9),(js,9)]
abbrev Oa:=[(mx,6)]
abbrev Ob:=[(jt,6),(mx,6),(kh,5),(gj,10),(jp,8),(kl,8),(lq,5)]
abbrev Oc:=[(ic,11)]
abbrev Od:=[(ib,11)]
abbrev Oe:=[(nq,10),(sf,10),(iz,9),(ib,10),(sy,9),(vw,8),(tb,8),(jf,7),(pl,5),(mi,5),(s8,5),(vg,5),(ad3,5),(os,5),(kv,6)]
abbrev Of:=dn
abbrev Og:=[(te,8),(my,8),(647498150,8),(nx,5),(ju,7),(vl,4)]
abbrev Oh:=[(io,11)]
abbrev Oi:=[(xp,12)]
abbrev Oj:=[(ju,8)]
abbrev Ok:=dq
abbrev Ol:=dq
abbrev Om:=[(my,8)]
abbrev On:=[(s8,5),(os,5),(nx,5),(vg,5),(ju,7)]
abbrev Oo:=[(lg,9)]
abbrev Op:=[(sl,7),(kv,7),(lg,8),(iz,9)]
abbrev Oq:=[(30072111132,8)]
abbrev Os:=dj
abbrev Ot:=[(ye,8)]
abbrev Ou:=dj
abbrev Ov:=[(rn,5),(jr,5),(kz,5),(pw,6),(mg,8),(jf,7)]
abbrev Ow:=[(iz,9)]
abbrev Ox:=[(js,8),(sl,7),(og,6),(kz,5),(pl,5),(s8,5)]
abbrev Oy:=[(ac7,9)]
abbrev Oz:=dq
abbrev Pa:=[(my,8)]
abbrev Pb:=dn
abbrev Pc:=[(s8,5),(lp,6),(pl,5),(nx,5),(nr,8)]
abbrev Pd:=[(lv,6)]
abbrev Pe:=[(og,6),(jh,10),(xl,9),(io,10),(ib,10),(mi,5),(gg,10),(pl,5),(jf,6),(kv,6),(kp,10),(gq,10),(lc,8),(ju,7),(vf,7),(3250,5),(kq,6),(4719762,5),(nx,5),(tz,5),(xv,4)]
abbrev Pf:=[(iz,9),(kt,9),(xi,10),(su,11),(kn,7),(ul,8),(zi,8),(wc,8),(uo,8),(tb,8),(ad5,6)]
abbrev Pg:=[(jq,6),(vf,7),(nd,5),(kh,5)]
abbrev Ph:=[(kn,6),(vj,5),(kd,8)]
abbrev Pi:=[(pd,7),(oz,6),(kn,6),(lq,5),(kh,5)]
abbrev Pj:=[(kn,6),(jq,6),(oz,6),(kg,6),(vj,5),(jn,6),(vf,7),(pd,7)]
abbrev Pk:=[(mx,5),(rm,4),(aa7,4)]
abbrev Pl:=[(jn,6),(jq,6),(rm,4),(jw,7),(od,7)]
abbrev Pm:=[(ah1,4),(sc,5),(rm,4),(pf,6),(mx,5),(pc,7)]
abbrev Pn:CZ (ℕ×ℕ):=[]
abbrev Po:=dh
abbrev Pp:CZ (ℕ×ℕ):=[]
abbrev Pq:=[(jr,5),(wl,5),(ly,5),(tc,7),(aa7,4),(od,7),(lq,5)]
abbrev Pr:CZ (ℕ×ℕ):=[]
abbrev Ps:=[(rp,8)]
abbrev Pt:=[(ah0,5)]
abbrev Pu:=[(jr,5),(wl,5),(ly,5),(tc,7),(oc,6)]
abbrev Pv:=[(ud,6),(ll,6),(kl,7),(yl,5),(jr,4)]
abbrev Pw:CZ (ℕ×ℕ):=[]
abbrev Px:=[(gj,9),(tx,9),(ll,6),(od,7),(ty,9)]
abbrev Py:=dg
abbrev Pz:=[(kl,7),(gj,9),(kh,5),(ty,9),(lq,5),(jt,6),(ll,6)]
abbrev Qa:=[(ix,9),(jn,6),(jw,7),(ob,10),(ua,8),(oo,8),(sg,8),(66572251008,9),(iw,11),(ra,5),(pa,5),(oc,6)]
abbrev Qb:=[(rb,8),(ow,5),(50163878784,8),(zl,5)]
abbrev Qc:=[(jw,6),(jq,7),(np,8),(ra,5),(kg,8),(tu,9),(oz,7),(pn,11),(s2,5),(St,5)]
abbrev Qd:=[(kd,10)]
abbrev Qe:=[(16510848,11)]
abbrev Qf:=[(iw,12)]
abbrev Qg:=[(ik,12)]
abbrev Qh:=[(oe,5),(kn,7),(jn,7),(kd,9)]
abbrev Qi:=[(ix,10)]
abbrev Qj:=[(ob,10)]
abbrev Qk:=dh
abbrev Ql:=dh
abbrev Qm:=[(ku,9)]
abbrev Qn:=[(jq,6),(jn,6),(ix,9),(ob,9),(gj,9),(me,5),(kh,5),(lq,5),(nd,5),(mz,7),(wq,7),(jw,6),(ad9,6),(pa,5),(sj,5),(ow,5),(mx,5),(rm,4)]
abbrev Qo:=[(nl,9),(ya,9)]
abbrev Qp:=[(tu,9)]
abbrev Qq:=dl
abbrev Qr:=[(gr,11)]
abbrev Qs:=[(kl,7),(kz,5),(nd,5)]
abbrev Qt:=[(kl,8)]
abbrev Qu:=[(jw,7)]
abbrev Qv:CZ (ℕ×ℕ):=[]
abbrev Qw:=[(jw,6)]
abbrev Qx:=[(xq,8)]
abbrev Qy:=[(jf,6),(jw,6),(ub,6),(jn,6),(yd,5)]
abbrev Qz:=[(sh,9),(sg,8),(ob,9),(jw,6),(la,5),(nd,5),(ra,5),(s2,5),(kl,7),(gr,9)]
abbrev Ra:=[(nl,9)]
abbrev Rb:=[(gy,10)]
abbrev Rc:=dl
abbrev Rd:=[(rl,8),(pa,5),(sj,5),(pd,8),(mz,8)]
abbrev Re:=[(ab4,10)]
abbrev Rf:=[(ra,5),(jw,6),(jt,6),(gr,9),(ll,6),(la,5),(nd,5),(s2,5),(re,5)]
abbrev Rg:=[(sw,6),(np,8),(nd,5),(ix,9),(gi,11),(ra,5),(sj,5),(pa,5),(ow,5),(lq,5),(ty,9),(sh,9),(iw,11),(jw,6),(ku,7),(jt,6),(ll,6),(ov,6),(ua,8),(kl,7),(sg,8),(kh,5),(me,5),(re,5),(s2,5),(la,5),(uu,5),(gl,10),(jb,11),(ik,11),(wq,7)]
abbrev Rh:=[(ln,8),(ae1,5),(jv,8),(vn,7),(pf,7)]
abbrev Ri:CZ (ℕ×ℕ):=[]
abbrev Rj:=[(my,8),(lp,8),(te,8)]
abbrev Rk:=[(ln,7),(vn,7),(oy,7),(pf,7),(jv,7),(lp,7)]
abbrev Rl:=[(jh,10),(jy,10),(iz,9),(kt,9),(yn,9),(ym,9),(lx,10)]
abbrev Rm:=[(vk,6),(xe,6),(rl,8)]
abbrev Rn:=[(xg,7),(sx,8),(zn,6),(28360417280,8),(11995755200,8),(uh,8),(yx,8),(460175040,9)]
abbrev Ro:=[(si,9)]
abbrev Rp:=dj
abbrev Rq:=dj
abbrev Rr:=[(jr,5),(jf,7),(kz,5),(60144225848,8)]
abbrev Rs:=[(gj,10),(wc,8),(kt,9),(yw,11),(oq,8),(vw,8),(tb,8),(47994552364,10),(su,11),(tw,11),(49073544045,11)]
abbrev Rt:=[(gq,11)]
abbrev Ru:=dn
abbrev Rv:=[(ic,11)]
abbrev Rw:=[(jh,11)]
abbrev Rx:=[(wz,9)]
abbrev Ry:=[(uk,9)]
abbrev Rz:=[(jr,5),(s9,6),(uk,7),(ms,7),(rn,5)]
abbrev Sa:=[(js,8),(52344913968,5),(gg,10),(xm,9),(s9,6),(og,6),(nx,5),(47994374956,10),(jh,10),(gq,10),(yu,6)]
abbrev Sb:=[(rd,8)]
abbrev Sc:=dg
abbrev Sd:=dg
abbrev Se:=[(oa,8)]
abbrev Sf:=[(3250,5),(ah4,5),(oa,7),(208000,5)]
abbrev Sg:=[(nl,9),(gg,10),(gj,10),(jy,10),(kd,9),(ad0,9),(gl,10),(48330365760,10)]
abbrev Sh:=[(ic,10),(yw,11)]
abbrev Si:=[(ic,10),(gy,10)]
abbrev Sj:=[(ja,10),(xm,9)]
abbrev Sk:=[(pf,6),(lp,6),(lx,9),(7079643,8),(ir,10)]
abbrev Sl:=[(ab6,11)]
abbrev Sm:=[(js,8),(yo,5),(ln,7),(px,7),(53448278065,8),(ko,6)]
abbrev Sn:=[(ng,10)]
abbrev So:=[(km,9)]
abbrev Sp:=dk
abbrev Sq:=dk
abbrev Sr:=[(ib,10)]
abbrev Ss:=[(km,9),(ni,9)]
abbrev Su:=dk
abbrev Sv:=[(kc,6),(ju,6),(oy,6),(jz,6),(mf,6),(jv,6),(vl,4),(ad2,7),(vi,7),(af7,7),(vh,7),(vq,4),(ae3,4)]
abbrev Sw:=[(kv,6),(kc,6),(mf,6),(ib,9),(ir,9),(js,8),(vh,7),(vi,7),(kq,6),(lp,6),(yz,6),(gy,9),(mh,9),(nh,9),(lx,9),(ja,9),(kr,6),(ko,6),(pf,6),(ud,6),(ju,6),(vq,4),(1235,4)]
abbrev Sx:=[(gm,12),(oa,7),(yj,10),(jh,10),(tq,9),(mb,9),(ab0,9),(yk,10)]
abbrev Sy:=[(uq,5),(jf,7),(lg,9),(iz,8)]
abbrev Sz:=[(mg,8),(ln,6),(s9,6),(js,8),(pw,6),(13631540,5),(rn,5),(kz,5),(ub,6)]
abbrev Ta:=[(mg,8),(ln,6),(s9,6),(ub,6),(my,6),(js,8),(xr,5),(tz,5),(kv,6),(pw,6),(sl,7),(jf,6),(og,6),(jr,4)]
abbrev Tb:=[(uf,9),(ky,9)]
abbrev Tc:=[(ix,9),(oe,5),(af1,8),(wc,8),(gj,10)]
abbrev Td:=[(kn,6),(jn,6),(jw,7),(ix,9),(ms,7),(kd,8),(gj,9),(oc,6)]
abbrev Te:=dh
abbrev Tf:=dh
abbrev Tg:=dh
abbrev Th:=[(St,5),(jw,6),(ms,6),(ku,7),(wl,5),(L0,5),(wq,7),(rx,7),(jr,5),(ly,5),(tc,7),(oc,6),(rm,4),(gj,9)]
abbrev Ti:=[(nr,7),(jw,6),(mz,7),(ms,6),(kn,6),(ix,9),(jn,6),(ku,7),(vj,5),(wq,7),(jq,6)]
abbrev Hs:=dm
abbrev Ht:=[(wn,9),(ix,10)]
abbrev Hu:=[(iz,9),(gi,11)]
abbrev Hv:=[(gj,10),(io,10)]
abbrev Hw:=[(gq,10)]
abbrev Hx:=dm
abbrev Hy:=[(ve,9)]
abbrev Hz:=dh
abbrev Ia:=[(pb,11)]
abbrev Ib:=[(io,10)]
abbrev Ic:=[(ww,11)]
abbrev Id:=dm
abbrev Ie:=[(mb,9),(ab0,9)]
abbrev If:=[(ad0,9),(jy,10)]
abbrev Ig:=[(ac8,11)]
abbrev Ih:=[(kd,9),(wn,9)]
abbrev Ii:=[(ke,9),(mb,9),(jo,10),(ir,9),(ry,9),(ox,6),(vk,6),(vi,7),(os,5)]
abbrev Ij:=[(kt,9),(ke,9),(jy,10),(ry,9),(ox,6),(kd,8),(jq,6),(sc,5),(79040,4),(vj,5)]
abbrev Ik:=[(aa8,12)]
abbrev Il:=[(ir,10)]
abbrev Im:=[(ww,11)]
abbrev In:=[(oa,7),(rz,8),(io,10),(ix,9),(ry,9),(kh,5),(ow,5),(me,5),(nd,5),(jn,6),(td,6),(jq,6),(aa9,7),(wo,7),(s8,5),(vg,5),(jv,6),(wp,4)]
abbrev Io:=[(kf,8),(14114165,9),(ke,9),(ix,9),(pa,5),(sj,5),(ow,5),(29120,5),(9584676,5),(me,5),(kh,5),(lq,5),(nd,5),(ox,6),(pm,6),(jn,6),(oa,6),(jv,6),(wp,4)]
abbrev Ip:=[(kf,8),(ke,9),(ix,9),(jy,9),(ir,9),(ry,9),(vp,6),(my,6),(ju,6),(pd,7),(vi,7)]
abbrev Iq:=[(js,8),(mg,8),(kf,8),(kp,9),(ir,9),(jy,9),(ry,9),(ke,9),(lx,9),(wy,9),(sh,9),(nh,9),(im,9),(uj,9),(xz,9),(xx,9),(ib,9),(51266718703,12),(gm,12),(gg,10),(gu,12),(ii,12),(gn,12),(mh,9),(ix,9),(gy,9),(lv,6),(mf,6),(jv,6),(zj,6),(mr,6),(vo,6),(lp,6),(ju,6),(kc,6),(jz,6),(ms,6),(7866270,7),(sl,7),(ja,9),(yu,6),(ua,8),(gw,12)]
lemma b5:(((((((((((X (Y 0x8566d3509884282701) mi ah2 dv dx)&&(X (Y 0x8a071a243282) uq mi dv dv))&&((X (Y 0x71b856814103) pl uq dr dv)&&(X (Y 0x6da554884842) kz pl dr dr)))&&((X (Y 0x58a549) mi kz dr dr)&&(X (Y 0x89e718286) 9814671936 mi dw dr)))&&((X (Y 0x6d9853792247) nj 9814671936 dw dw)&&(X (Y 0x6584874c6) nj nj ds dw)))&&(((((X (Y 0x4cd48c) wm nj ds ds)&&(X (Y 0x717685504) 13631540 pl dx dr))&&((X (Y 0x5d6705744682) rn 13631540 dx dx)&&(X (Y 0x697656754713) oe rn dt dx)))&&((X (Y 0x75168e64d) pa oe du dt)&&(X (Y 0x5d6450) sj pa du du)))&&((X (Y ac0) ow sj du du)&&(X (Y 0x40c286) 29120 ow du du))))&&(((((ef.all (fun a=>du.contains a))&&(X (Y 0x64e68d74c48b4c85075c6) kn mr es ef))&&((X (Y 0x7182865c5484) ae3 vl a3 a3)&&(X (Y 0x6055c51857404802c0) vq ae3 a3 a3)))&&((X (Y 0x75449160e585400) ab1 vq a3 a3)&&(X (Y 0x38d44c58a5075c6) 79040 ab1 a3 a3)))&&((X (Y zz) 1235 79040 a3 a3)&&(X (Y 0x6d9247884841780) 27262977600 af8 a3 a3))))&&(((((X (Y 0x79d8576d688b489286706606) 834931776 27262977600 a3 a3)&&(X (Y zv) nr pc dr dr))&&((X (Y 0x71959344b34a3c9388) mz nr ds dr)&&(X (Y 0x6d85523cc) ro mz ds ds)))&&((es.all (fun a=>ds.contains a))&&(X (Y 0x74b70a688) jn jq dx dx)))&&((X (Y wt) jf jn dx dx)&&(X (Y 0x89d8576d6) jf jf dv dx))))&&((((((((X (Y wt) jn jf ea dv)&&(X (Y 0x71959344b388407) kn jn ea ea))&&((X (Y 0x75168e64d) oz kn ea ea)&&(ef.all (fun a=>ea.contains a))))&&((X (Y 0x38d44c48b4c85075c6) kf kf ed ef)&&(X (Y 0x58e2885043414c1300480) mr mf el el)))&&((X (Y zv) jz kn dw ea)&&(X (Y s5) kc jz dw dw)))&&(((((X (Y zu) ju kc dr dw)&&(X (Y 0x6567137521851c42812c0) mf ju ds dr))&&((X (Y zz) lv mf ds ds)&&(X (Y 0x51058e4cd48c288) mr lv ds ds)))&&((X (Y 0x8df81f51154f5cd141081) lm pw a3 a3)&&(X (Y 0x3cc8cb7c78460c0) ox lm a3 a3)))&&((X (Y s5) pm ox a3 a3)&&(X (Y zz) mf lv a3 a3))))&&(((((X (Y zw) oy mf a3 a3)&&(X (Y 0x74b70a606) jv oy a3 a3))&&((X (Y rk) ln jv a3 a3)&&(X (Y 0x6d77167558458848c3) jf ln a3 a3)))&&((X (Y wt) jn jf a3 a3)&&(X (Y 0x71959344b388407) kn jn a3 a3)))&&((X (Y 0x85b8955ca749185783) ae1 ze dt dv)&&(X (Y 0x7dd85b54f5cd141) zp ae1 dz dt))))&&(((((X (Y 0x84a3c77c42c3341141) 3250 zp dr dz)&&(X (Y 0x2865c54844c1) wk 3250 dw dr))&&((X (Y 0x50b5c84874c6) 1835456 wk ds dw)&&(ds.all (fun a=>a==4032||el.contains a))))&&(([4032,gc,fq].all (fun r=>(4032::[gc,fq]).contains r))&&(ds.all (fun a=>a==gc||ed.contains a))))&&(([gc,fq].all (fun r=>(gc::[fq]).contains r))&&(ds.all (fun a=>a==fq||es.contains a))))))&&(((((((([fq].all (fun r=>(fq::[]).contains r))&&(X (Y 0x54f50f40f58e6cd4cd68d70d8cb8894498485c87c7747185304483601) tw wx dt ds))&&((X (Y 0x34a388407) ow ow ec du)&&(X (Y 0x4ce588407) kh ow dr ec)))&&((X (Y 0x404341) 4719762 kh dr dr)&&(X (Y zw) nx 4719762 dr dr)))&&((X (Y 0x2885c5504582) 9439524 nx ea dr)&&(X (Y 0x5104ca348) me sj ea du)))&&(((((X (Y 0x74b70a688) jq jn ea ea)&&(X (Y 0x5d64502852c4202) td jq ea ea))&&((X (Y 0x5d34915072c7345585304404182382282) mb wn ec ea)&&(X (Y 0x404382341300) tq mb ec ec)))&&((X (Y 0x5d355270a6887476c61410c0) iz tq dt ec)&&(X (Y 0x6da5c55034c1) xf oe dt dt)))&&((X (Y 0x5c55434c1) ly xf dt dt)&&(X (Y 0x71b103) ad3 xf dt dt))))&&(((((X (Y 0x6d85523cc0c0) ac8 ab3 dt dt)&&(X (Y 0x44f84d40b309887286) 145600 zf dw ec))&&((X (Y 0x49158d54c78b887846) ui 145600 dv dw)&&(X (Y 0x8e281e5d6512) 47256174592 ui dv dv)))&&((X (Y 0x5d68d489455084e) la 47256174592 du dv)&&(X (Y 0x89251080c) ah3 la ea du)))&&((X (Y 0x8568d4792385403300) yo ah3 dy ea)&&(X (Y 0x8df4c5543480) s3 yo ds dy))))&&(((((X (Y 0x54f4cd48c) ur s3 ds ds)&&(X (Y 0x3097c93c7787346846) 45760 ur dw ds))&&((eo.all (fun a=>dw.contains a))&&(X (Y 0x89e40c286) jp rg ee eo)))&&((X (Y 0x78f4ca7c9409489887547846346) rf jp fe ee)&&(X (Y 0x7de58a5494874c6) kq kr dv dv)))&&((X (Y 0x8df5d32c7) ni km dv dv)&&(X (Y ab8) lg ni dv dv)))))&&((((((((X (Y 0x8158895882c48c35c2) yf lg dz dv)&&(X (Y zx) uc yf dz dz))&&((X (Y ag7) nl uc dx dz)&&(X (Y 0x6da554) jr rn dx dx)))&&((X (Y 0x8a051058e) la la dx du)&&(X (Y 0x6996d97c9803201841) zl zo ec dz)))&&((X (Y 0x3c9388) re zl du ec)&&(X (Y 0x8a071a54f58e) kz re dx du)))&&(((((X (Y 0x89f81e71969844b3c94073865c5543581500) ja gr eb dx)&&(X (Y sd) gy ja dx eb))&&((em.all (fun a=>dx.contains a))&&(ew.all (fun a=>dv.contains a))))&&((X (Y 0x71b6997d484a58a889549807103081) sy oq ek ew)&&(X (Y 0x7de89e6587184ca4841c4543243181) zm sy es ek)))&&((X (Y 0x7de3c95493074873464c6) rf rg el eo)&&(X (Y 0x89f719593) ut kz ds dr))))&&(((((X (Y 0x40c286) ah4 45760 dr dw)&&(X (Y 0x49054f4cd286) ts ah4 dw dr))&&((X (Y 0x5494874c6) ts ts ds dw)&&([4032,ft,fq,fr].all (fun r=>(4032::[ft,fq,fr]).contains r))))&&(([ft,fq,fr].all (fun r=>(fq::[ft,fr]).contains r))&&(ds.all (fun a=>a==ft||em.contains a))))&&(([ft,fr].all (fun r=>(ft::[fr]).contains r))&&(ds.all (fun a=>a==fr||fe.contains a)))))&&((((([fr].all (fun r=>(fr::[]).contains r))&&(X (Y 0x89d8576d678b60a489) uh pc dt dr))&&((X (Y 0x8a07de71a65838a5493c9588487346) ul uh dt dt)&&(X (Y 0x81f6995494c85073c3342381) zi ul dt dt)))&&((X (Y sd) ja gy ds ds)&&(ej.all (fun a=>dr.contains a))))&&((ej.all (fun a=>dx.contains a))&&(ek.all (fun a=>dr.contains a))))))=AB:=by decide +kernel
lemma b3:(((((((((((dr.all (fun a=>a==fq||ek.contains a))&&([ft,fq].all (fun r=>(fq::[ft]).contains r)))&&((dr.all (fun a=>a==ft||ej.contains a))&&([ft].all (fun r=>(ft::[]).contains r))))&&((X (Y rj) ad1 lc dx dr)&&(X (Y vc) rp ad1 dt dx)))&&((X (Y 0x71a51054f58e4cd288) wc rp dt dt)&&(es.all (fun a=>dt.contains a))))&&(((((X (Y 0x6966d37521858041c32828418c0) ye mf et el)&&(X (Y 0x6996d88cb8078460810c0) kc ye eu et))&&((X (Y zw) oy mf dy ds)&&(X (Y 0x55274b70a6c60c0) ln oy dy dy)))&&((X (Y rk) jv ln dy dy)&&(X (Y 0x717605484) jv jv dt dy)))&&((ev.all (fun a=>dt.contains a))&&(ev.all (fun a=>dw.contains a)))))&&(((((X (Y s5) jz kc fb eu)&&(X (Y s5) 2275 wk dw dw))&&((dw.all (fun a=>a==ft||fb.contains a))&&([63,ft,fq].all (fun r=>(ft::[63,fq]).contains r))))&&((dw.all (fun a=>a==fq||ev.contains a))&&([63,fq].all (fun r=>(fq::[63]).contains r))))&&((dw.all (fun a=>a==63||eu.contains a))&&([63].all (fun r=>(63::[]).contains r)))))&&(((((X (Y tf) jy ir dw dw)&&(X (Y 0x6137475c6205681500) jy jy dx dw))&&((X (Y 0x6137475c6) jz jz dx dw)&&(X (Y ac0) kg kg ed ef)))&&((X (Y 0x2885044045823824c1341) vp kg em ed)&&(X (Y 0x719593) ly jr dx dx)))&&((ed.all (fun a=>du.contains a))&&(X (Y 0x6d675151155068e5ce64d4cd103142) 783810606 um em ed))))&&((((((((X (Y rk) 937164855 nq em em)&&(em.all (fun a=>ds.contains a)))&&((X (Y tf) kk kk ff em)&&(h8 kk 11 14 ff)))&&((h8 kk 11 14 em)&&(X (Y 0x51058e288) me me dr ea)))&&((X (Y 0x49130b38a4ca3485884075075c6) jq mr eh ef)&&(X (Y 0x59334a388407) kg kg eh ed)))&&(((((X (Y 0x44f2c9) 208000 ah4 dr dr)&&(eh.all (fun a=>dr.contains a)))&&((eh.all (fun a=>ec.contains a))&&(X (Y 0x59344b34a388407) kd kd ed eh)))&&((h8 kd 9 14 ed)&&(X (Y 0x89549078f4ca7c9346) jt kr dz dv)))&&((X (Y 0x8e24505855434c1) lm jt dz dz)&&(X (Y 0x8df5d33c9388447141) 15036056462 uc dz dz))))&&(((((X (Y 0x89549078f4ca7c9346) ji km dz dv)&&(fl.all (fun a=>dz.contains a)))&&((X (Y 0x40f84a8897c7) jp jp eg ee)&&(X (Y 0x89f34a3c9407) jp jp fh eg)))&&((dv.all (fun a=>a==4032||fh.contains a))&&([4032,gc,fr].all (fun r=>(4032::[gc,fr]).contains r))))&&((dv.all (fun a=>a==gc||eg.contains a))&&([gc,fr].all (fun r=>(gc::[fr]).contains r)))))&&(((((dv.all (fun a=>a==fr||fl.contains a))&&(X (Y uz) 30072227584 ji dv dv))&&((X (Y 0x7d588f58d38a809507) rb 30072227584 dz dv)&&(X (Y uz) uf rb dz dz)))&&((X (Y uv) ky uf dz dz)&&(X (Y 0x8a054f58e4cd288) ov kq dv dv)))&&((X (Y 0x89f8df5935d334a3c9447) ll kq dv dv)&&(X (Y 0x3cc8cb7c78465c54c1540) ox ll dw dv)))))&&((((((((X (Y 0x38d3cc8cb8078460810c0) ss ox dv dw)&&(X (Y 0x8df3c9388447141) 15032386446 ss dv dv))&&((X (Y 0x81f38d081) lm ss dv dv)&&(X (Y 0x7cf8c9447205803381) pv pv dz dv)))&&((h8 oj 11 14 fe)&&(fe.all (fun a=>dz.contains a))))&&((X (Y 0x89f1c44042433c3281341) rd jp el ee)&&(h8 mh 10 14 el)))&&(((((X (Y 0x7de6583c9388307346) uo ul dt dt)&&(X (Y 0x89e71840c286) sv uo dt dt))&&((X (Y 0x8a071a51054f58e288) yr sv dt dt)&&(X (Y 0x8948538d270e6cd74c5885475c6) jf mr ek ef)))&&((ek.all (fun a=>dt.contains a))&&(X (Y ag2) xi sf fk ek)))&&((X (Y 0x89e81e7186982862065c5484543582) 62174531136 xi ek fk)&&(X (Y 0x89f81e71969859351244b34a3c9386) 50176122880 62174531136 es ek))))&&(((((X (Y 0x5c55434c1) ll lm a3 a3)&&(X (Y uv) jt ll a3 a3))&&((X (Y 0x4043c3341) yz jt a3 a3)&&(X (Y 0x8df5d3141) og yz a3 a3)))&&((X (Y 0x8e25d62852c4243) 60144225792 og a3 a3)&&(X (Y 0x8de48b58a5495c6) kr 60144225792 a3 a3)))&&((X (Y 0x7de58a5494874c6) kq kr a3 a3)&&(X (Y 0x8df5d32c7) ni km dr dr))))&&(((((X (Y ab8) lg ni dy dr)&&(X (Y 0x8df5d3141) ug lg ds dy))&&((X (Y 0x8e25d64443c3382341) ky ug ds ds)&&(X (Y 0x81f69938d) uu re du du)))&&((X (Y 0x40f6ce34a84a6487c7) ow uu dr du)&&(X (Y 0x34a388407) ow ow ds dr)))&&((X (Y 0x51058e4cd288) 5768576 ow ds ds)&&(X (Y 0x512206) tr 5768576 ds ds)))))&&((((((((X (Y 0x58a4874c6) tr tr dw ds)&&(X (Y 0x5d355270a7476c6) jr tr dv dw))&&((X (Y 0x6da719554593) oe jr ea dv)&&(X (Y 0x7544c5642) 613416996 oe dt ea)))&&((X (Y 0x75168e) 9584676 613416996 du dt)&&(X (Y 0x5d6450285202) me 9584676 du du)))&&((X (Y 0x8568d57d479240f44f38d6ca749648606) yi ag9 ed ef)&&(ed.all (fun a=>ds.contains a))))&&(((((X (Y 0x71a44b38a3c95c5543582) ad5 s7 ea dr)&&(X (Y 0x69938d081) xe ad5 ds ea))&&((X (Y 0x5c55434c1) xd xe ds ds)&&(X (Y 0x6d85523cc8cb7897c7846) yg ad7 ds ds)))&&(([gc,ft,fq,fr,fx].all (fun r=>(ft::[gc,fq,fr,fx]).contains r))&&(ds.all (fun a=>a==fx||fm.contains a))))&&(([gc,fq,fr,fx].all (fun r=>(fx::[gc,fq,fr]).contains r))&&([gc,fq,fr].all (fun r=>(gc::[fq,fr]).contains r)))))&&((((([fq,fr].all (fun r=>(fq::[fr]).contains r))&&(X (Y 0x8df5d33454043c3382) lg uf dz dz))&&((X (Y 0x8907cf84d247) jp jp en ee)&&(X (Y 0x51054f58e4cd288) ku ku ej ef)))&&((X (Y 0x7d588f58d38a809507) 23628178816 ku eh ef)&&(X (Y 0x8a054f58e4cd288) ov kq a3 a3)))&&((X (Y 0x7de3c9388307346) zk ov a3 a3)&&(X (Y 0x89e40c286) sw zk a3 a3))))&&(((((X (Y 0x81e512206) yp km dr dr)&&(dr.all (fun a=>a==gc||ee.contains a)))&&(([4032,gc,ft,fr].all (fun r=>(gc::[4032,ft,fr]).contains r))&&(dr.all (fun a=>a==4032||eh.contains a))))&&(([4032,ft,fr].all (fun r=>(4032::[ft,fr]).contains r))&&(dr.all (fun a=>a==fr||en.contains a))))&&((X (Y vd) kp gl dr dr)&&(X (Y uw) jh kp dr dr)))))=AB:=by decide +kernel
lemma b9:(((((((((((X (Y 0x8d549178f50b809386585883282400) lf po eb dr)&&(X (Y 0x8e25d62852c4243202) jh jh dy dr))&&((X (Y 0x8158895882c48c35c2) jh jh eb dy)&&(X (Y ag1) gl jh du eb)))&&((X (Y vd) kp gl eb du)&&(X (Y th) kd mb dx ec)))&&((X (Y 0x8a051054f58e4cd288) gl gl dx du)&&(X (Y uz) gl gl ec dx)))&&(((((X (Y 0x8e25d62852c4243202) jh jh ec eb)&&(X (Y 0x81f38d58a549507) rc jp ee ee))&&(([gc].all (fun r=>(gc::[]).contains r))&&(X (Y 0x8d57d55d349178f8095072c7386883282581141400) 33294125023 lf eb dr)))&&((X (Y 0x4043c3382341300) iy 33294125023 du eb)&&(X (Y 0x81f8de38d44c48b58a5494c85075c6) 66588503936 iy du du)))&&((X (Y 0x89f59334a3c9388407) gl gl ds dr)&&(X (Y 0x7d58095074048833c3282382581341) kp gl ea ec))))&&(((((X (Y 0x5d6450705744682) td jn a3 a3)&&(X (Y 0x40c286100) oa ox a3 a3))&&((X (Y 0x8a051054f58e4cd) zj jt a3 a3)&&(X (Y 0x71944b3c94075c5543581) mx ae0 a3 a3)))&&((X (Y 0x6da5548d189080f) tz mx a3 a3)&&(X (Y 0x8df5d370a688747) 23628088704 tz a3 a3)))&&((X (Y 0x8a051058e4cd288) 23622411648 23628088704 a3 a3)&&(X (Y 0x8df81f89f5105ce58d2051c4282) xr 23622411648 a3 a3))))&&(((((X (Y 0x8158c95c8285883582) ah0 xr a3 a3)&&(X (Y zy) L0 ah0 a3 a3))&&((X (Y 0x38d58a5494c8507) wl L0 a3 a3)&&(X (Y 0x5931c4243202281) 3670926 ah0 a3 a3)))&&((X (Y 0x3c3382341) St 3670926 a3 a3)&&(X (Y vd) kp gl a3 a3)))&&((X (Y 0x40b3455854441c43c32435435c1) 14909496 174762 a3 a3)&&(X (Y 0x40c44c5ca185585484243543) ah1 14909496 a3 a3))))&&((((((((X (Y ac0) kh me du du)&&(a3.all (fun a=>a==4032||ec.contains a)))&&(([4032,gc,ft,fr,fw].all (fun r=>(4032::[gc,ft,fr,fw]).contains r))&&(a3.all (fun a=>a==fw||ds.contains a))))&&(([gc,ft,fr,fw].all (fun r=>(fw::[gc,ft,fr]).contains r))&&(a3.all (fun a=>a==gc||du.contains a))))&&(([gc,ft,fr].all (fun r=>(gc::[ft,fr]).contains r))&&(a3.all (fun a=>a==ft||dx.contains a))))&&(((((a3.all (fun a=>a==fr||dz.contains a))&&(X (Y ag3) uj im a3 a3))&&((X (Y zt) xy uj a3 a3)&&(X (Y 0x89f8df5935d340b3454441c43c3243382202) xj xy a3 a3)))&&((X (Y 0x8e25d64502852c4243202) sh xj a3 a3)&&(X (Y 0x74b70a688) jq jn a3 a3)))&&((X (Y 0x59344b34a388407) oz jq a3 a3)&&(X (Y 0x6d77167558458848c3) kv og a3 a3))))&&(((((X (Y 0x89e7185c5484543) ko kv a3 a3)&&(X (Y 0x6da5548d184e78c) vo ko a3 a3))&&((X (Y 0x6d85523cc) jw vo a3 a3)&&(X (Y zx) ms jw a3 a3)))&&((X (Y zv) pc nr a3 a3)&&(X (Y 0x71969859351244b34a3c9386) mz pc a3 a3)))&&((X (Y 0x40f44f38d54b5ca4c85076c5744642681) 224694 mz a3 a3)&&(X (Y 0x5ce40b5883451c44c2) rz 224694 a3 a3))))&&(((((X (Y 0x404382341) vp kg a3 a3)&&(a3.all (fun a=>a==fu||ea.contains a)))&&(([63,4032,gc,ft,fr,fw,fu,fx,fs,fp].all (fun r=>(fu::[63,4032,gc,ft,fr,fw,fx,fs,fp]).contains r))&&(a3.all (fun a=>a==fx||dv.contains a))))&&(([63,4032,gc,ft,fr,fw,fx,fs,fp].all (fun r=>(fx::[63,4032,gc,ft,fr,fw,fs,fp]).contains r))&&(a3.all (fun a=>a==fs||dr.contains a))))&&(([63,4032,gc,ft,fr,fw,fs,fp].all (fun r=>(fs::[63,4032,gc,ft,fr,fw,fp]).contains r))&&([63,4032,gc,ft,fr,fw,fp].all (fun r=>(fw::[63,4032,gc,ft,fr,fp]).contains r))))))&&((((((((a3.all (fun a=>a==fp||dy.contains a))&&([63,4032,gc,ft,fr,fp].all (fun r=>(fp::[63,4032,gc,ft,fr]).contains r)))&&(([63,4032,gc,ft,fr].all (fun r=>(gc::[63,4032,ft,fr]).contains r))&&([63,4032,ft,fr].all (fun r=>(4032::[63,ft,fr]).contains r))))&&(([63,ft,fr].all (fun r=>(ft::[63,fr]).contains r))&&(a3.all (fun a=>a==63||eb.contains a))))&&(([63,fr].all (fun r=>(63::[fr]).contains r))&&(X (Y 0x59334a407) kh kh ds dr)))&&(((((X (Y 0x51058e4cd48c288) mr lv a3 a3)&&(X (Y 0x74b688606) ag8 vo a3 a3))&&((X (Y 0x4043c3341300) mh im a3 a3)&&(X (Y 0x718286304341) os wm ds ds)))&&((X (Y 0x404341) lq os ds ds)&&(X (Y ri) rl lc ds dr)))&&((X (Y 0x74b70a606) 835129344 sc ee ee)&&(X (Y 0x6d85523cc) mx 835129344 ee ee))))&&(((((X (Y 0x71959344b3c9407) 715655808 mx el ee)&&(el.all (fun a=>ds.contains a)))&&((X (Y 0x716653) lq kh du du)&&(X (Y 0x7186d840c3cc8cb84a7897c7) oc yi ed ed)))&&((X (Y vc) tc oc ed ed)&&([4032,gc,ft,fq].all (fun r=>(gc::[4032,ft,fq]).contains r))))&&(([4032,ft,fq].all (fun r=>(4032::[ft,fq]).contains r))&&([ft,fq].all (fun r=>(ft::[fq]).contains r)))))&&(((((X (Y 0x71b40f103) vk xe ds ds)&&(X (Y rk) kt iz dt dt))&&((X (Y 0x5d6450705744682641) pd um ed ed)&&(X (Y 0x59371365349060d3867441c45041422025c1281681440) 391906775 ac9 ev ed)))&&((h8 kk 11 14 ev)&&(X (Y zu) ju kc ei eu)))&&((X (Y 0x8df2c73454043c3) oh jp ei ee)&&(X (Y 0x4043c3341) rd jp ei ee)))))&&((((((((X (Y 0x89e718286100) ja ib eu ei)&&(h8 ja 10 14 eu))&&((X (Y sd) gy ja fb eu)&&(h8 gy 10 14 fb)))&&((X (Y s5) pm ox dw dw)&&(eo.all (fun a=>du.contains a))))&&((X (Y 0x71a5c5504543582) s9 ln a3 a3)&&(X (Y 0x6d8552) ad4 jr dw dv)))&&(((((X (Y 0x6987185c5484582) vg ad4 dr dw)&&(X (Y 0x718100) ae2 vg dw dr))&&((X (Y 0x6d80c0) ad6 ae2 dv dw)&&(X (Y rk) kt iz dw dv)))&&((X (Y 0x5d370a688747606141) tq kt dw dw)&&(X (Y 0x404382341300) mb tq dw dw)))&&((X (Y 0x89578f4ca7c9484404181341300) 20406076627 vm a3 a3)&&(X (Y uw) 52626197617 20406076627 a3 a3))))&&(((((X (Y 0x8d189078c) wo 52626197617 a3 a3)&&(X (Y 0x38d44c48b58a5494c85075c6) rx vm a3 a3))&&((X (Y 0x5d65524503cc2852c4202240) aa9 rx a3 a3)&&(X (Y 0x5523cc0c0) 15974460 aa9 a3 a3)))&&((X (Y 0x5514913cc50b74b6883866c65857022824000c0) 14114165 ab5 du dv)&&(X (Y 0x44c48b58a5495c6) aa7 ah1 a3 a3)))&&((X (Y 0x6d771675544f2c9) rm aa7 a3 a3)&&(X (Y 0x6d98d18907cf247) xv rm a3 a3))))&&(((((X (Y 0x89f8de6567137521c42812c0) 20406075411 xv a3 a3)&&(X (Y 0x5d37d189078c141) wp 20406075411 a3 a3))&&((h8 aa8 11 14 eo)&&(X (Y uv) oo rc er ee)))&&((X (Y 0x8578d581444f) oo oo eg er)&&(X (Y uv) rc oo eg eg)))&&((X (Y 0x8158cf5ce74b40b70a889688588) xq rx ea dx)&&(X (Y 0x6da5548d189080f84e) kl xq dv ea)))))=AB:=by decide +kernel
lemma c0:(((((((((((eg.all (fun a=>du.contains a))&&(eg.all (fun a=>dv.contains a)))&&((X (Y s4) ja gr fd eg)&&(h8 ja 10 14 fd)))&&((X (Y 0x74b70a688606) ab0 kt ec dt)&&(fa.all (fun a=>ec.contains a))))&&((fa.all (fun a=>dw.contains a))&&(h8 kk 11 14 fa)))&&(((((X (Y 0x8cf88c2c72472868453457847c3) oh rg en eo)&&(X (Y 0x5523cc74b70a6886c6) tu 14114112 ef ef))&&((X (Y 0x71969944b38a3c94075c5504543581) ve tu eh ef)&&(X (Y 0x71b8cb84a889103) lp kv a3 a3)))&&((X (Y 0x7191c4281) os os dr ds)&&([63,4032,fq,fr].all (fun r=>(4032::[63,fq,fr]).contains r))))&&((dr.all (fun a=>a==63||ei.contains a))&&([63,fq,fr].all (fun r=>(63::[fq,fr]).contains r)))))&&((((([fq,fr].all (fun r=>(fr::[fq]).contains r))&&(X (Y ag5) gy ib dw dr))&&((X (Y 0x5c5543480) px ko a3 a3)&&(X (Y uw) nh mh a3 a3)))&&((X (Y 0x8a02885c5504543582480) xz nh a3 a3)&&(X (Y 0x40c286100) oa ox dr dw)))&&((X (Y 0x2852c41811c0) 2275 1235 a3 a3)&&(X (Y 0x75244c3cc54b58a70a5c66c6) sc mx a3 a3))))&&((((([gp,fs].all (fun r=>(fs::[gp]).contains r))&&(a3.all (fun a=>a==gp||dw.contains a)))&&(([gp].all (fun r=>(gp::[]).contains r))&&(X (Y 0x6936cd54c4497472852055c5185403582601100500480) wy ke a3 a3)))&&((X (Y 0x71a2885c5504543582480) lx wy a3 a3)&&(X (Y 0x8d275151168e80c54b6c88464c51c3342) mg kf a3 a3)))&&((X (Y rh) js mg a3 a3)&&(X (Y sd) ja gy dw dw))))&&((((((((X (Y 0x89f719593) ud jf a3 a3)&&(X (Y 0x71b8cb84a7c75c55444c1) ju ud a3 a3))&&((X (Y zu) kc ju a3 a3)&&(X (Y s5) jz kc a3 a3)))&&((X (Y 0x5546936d389158e70d8cb8485c87c7747185304483601) xl jo a3 a3)&&(X (Y 0x8a071a5c55045435824c1480) 51266715695 xk a3 a3)))&&((X (Y 0x4043c3341) vw rp dt dt)&&(X (Y 0x69958a5494c8507081) tb vw dt dt)))&&(((((X (Y zy) af1 tb dt dt)&&(X (Y 0x89d8576d678b60a489) zd s7 dt dr))&&((X (Y 0x6586d87187d579088f48f84d58d) yy zd dt dt)&&(X (Y 0x89e71840c) zn yy dt dt)))&&((X (Y 0x71b6998567d479240f38d) 357912576 zn dt dt)&&(X (Y 0x81f69938d58a549507) yq sx dt dt)))&&((X (Y ag3) iy iy dx du)&&(fb.all (fun a=>dx.contains a)))))&&(((((X (Y 0x8df89f81e5d359351234a3c9447386) km ky dz dz)&&(fd.all (fun a=>dz.contains a)))&&((dw.all (fun a=>a==4032||fa.contains a))&&([4032,gc,ft,fr].all (fun r=>(4032::[gc,ft,fr]).contains r))))&&((dw.all (fun a=>a==gc||eo.contains a))&&(dw.all (fun a=>a==fr||fd.contains a))))&&(([ft,fr].all (fun r=>(fr::[ft]).contains r))&&(X (Y 0x4043c3382341300) 33814218719 nm dw dw))))&&(((((X (Y 0x8df5d32c73454043c3382300) po iy dw dw)&&([63,4032,ft,fq,fr].all (fun r=>(4032::[63,ft,fq,fr]).contains r)))&&(([63,ft,fq,fr].all (fun r=>(ft::[63,fq,fr]).contains r))&&([63,fq,fr].all (fun r=>(fq::[63,fr]).contains r))))&&((h8 iv 13 14 dw)&&(X (Y 0x69985754f6ce4ce8cb449807747185483602) yc ad8 ew em)))&&((ew.all (fun a=>dt.contains a))&&(h8 xh 11 14 ew)))))&&((((((((X (Y 0x8157cf4ce8c95c8447) np ky dv dz)&&(X (Y ag1) jh gl et eg))&&((h8 jh 10 14 et)&&(X (Y 0x8158cf5ce40b8895883451c47c34c2) tv oj dv dz)))&&((h8 tv 11 14 ez)&&(ez.all (fun a=>dv.contains a))))&&((h8 gl 10 14 eg)&&(h8 tv 11 14 fl)))&&(((((fl.all (fun a=>dv.contains a))&&(X (Y 0x89f71959344b34a3c9388407) 67628437376 ik fh eg))&&((h8 67628437376 11 14 fh)&&(h8 tv 11 14 dv)))&&((X (Y 0x5506cd5ca449747205504681) ms oa dx dr)&&(ey.all (fun a=>dx.contains a))))&&((ey.all (fun a=>ea.contains a))&&(X (Y vb) ac7 wz ei ey))))&&(((((X (Y tg) si ac7 en ei)&&(X (Y va) js kf en eo))&&((en.all (fun a=>dr.contains a))&&(X (Y tg) ic ic ei en)))&&((h8 ic 10 14 ei)&&(X (Y 0x69354b70a58a6c85c8747507385404443342) iz kd fj ed)))&&((X (Y 0x71a5c5504543582) iz iz ej fj)&&(h8 iz 9 14 ej))))&&(((((X (Y ri) gj gj dr ds)&&(X (Y 0x6d771675544f8458848c3) kl ac6 ee ee))&&((ee.all (fun a=>dr.contains a))&&(ee.all (fun a=>du.contains a))))&&((h8 iw 11 14 ee)&&(h8 ic 10 14 en)))&&((h8 kd 9 14 eh)&&(X (Y 0x74b70a) s8 nx dr dr)))))&&((((((((X (Y 0x5d32c7345404382) te kg ep ed)&&(X (Y 0x5d370a688747345404382) my kg ep ed))&&((X (Y 0x75168e5ce40b5883456451c44c2) 647498150 um ep ed)&&(X (Y 0x5d32c7345404) nx kh eb du)))&&((X (Y 0x747285701) ju ju eb dr)&&(ep.all (fun a=>eb.contains a))))&&((X (Y 0x6935c8747285582701) io io eh ep)&&(X (Y 0x5cd2882c74c5504404582382) te kg ej ef)))&&(((((X (Y 0x5d359340b2853451c4202382) te kg eh ed)&&(X (Y 0x5d359375068e70d2851c4202) my kg ek ed))&&(([63,4032,ft,fq].all (fun r=>(fq::[63,4032,ft]).contains r))&&([63,4032,ft].all (fun r=>(4032::[63,ft]).contains r))))&&(([63,ft].all (fun r=>(ft::[63]).contains r))&&(en.all (fun a=>dz.contains a))))&&((X (Y vd) 7866270 ku a3 a3)&&(X (Y zw) uk 7866270 a3 a3))))&&(((((X (Y 0x8d574b50b809688585883282702) sl uk a3 a3)&&(X (Y 0x7dd89170d8453c46c1) kv lm dy dz))&&((X (Y 0x5d370a688747606345404382300) kt mb dy ds)&&(X (Y rk) iz kt dy dy)))&&((ex.all (fun a=>dy.contains a))&&(X (Y 0x89f81e54f58d50c1c4243182) 30072111132 rg ey eo)))&&((X (Y va) js kf ej ed)&&(X (Y rh) js mg ez et))))&&(((((dx.all (fun a=>a==fx||ez.contains a))&&([fu,fx,fs,fp].all (fun r=>(fx::[fu,fs,fp]).contains r)))&&((dx.all (fun a=>a==fs||ej.contains a))&&([fu,fs,fp].all (fun r=>(fs::[fu,fp]).contains r))))&&((dx.all (fun a=>a==fu||ey.contains a))&&([fu,fp].all (fun r=>(fu::[fp]).contains r))))&&((dx.all (fun a=>a==fp||ex.contains a))&&([fp].all (fun r=>(fp::[]).contains r))))))=AB:=by decide +kernel
lemma c4:(((((((((((X (Y rh) gg gg eb dx)&&(ei.all (fun a=>eb.contains a)))&&(([63,4032,ft,fq].all (fun r=>(ft::[63,4032,fq]).contains r))&&([63,4032,fq].all (fun r=>(fq::[63,4032]).contains r))))&&(([63,4032].all (fun r=>(4032::[63]).contains r))&&(X (Y zz) af7 xg a3 a3)))&&((X (Y ab9) ad2 af7 a3 a3)&&(X (Y 0x7135ca747205504681) vf ad2 a3 a3)))&&(((((h8 ig 12 14 dr)&&(fk.all (fun a=>dt.contains a)))&&((fk.all (fun a=>ea.contains a))&&(h8 iz 9 14 fj)))&&((X (Y 0x8a071a2885c55045435824c1) ig ig ea dr)&&(h8 ig 12 14 ey)))&&((X (Y 0x6da55489084e) nd kz dr dr)&&(X (Y 0x8568d581440f44f6ca749688) yd L0 a3 a3))))&&(((((X (Y 0x81f69938d) yl yd a3 a3)&&(X (Y 0x71b40f8cb84a7c7) vj yl a3 a3))&&((X (Y th) kd mb dy dw)&&(X (Y zv) vh vf a3 a3)))&&((X (Y 0x71969859351244b34a407386) pd vh a3 a3)&&([fw,fs,fp].all (fun r=>(fw::[fs,fp]).contains r))))&&(([fs,fp].all (fun r=>(fp::[fs]).contains r))&&([fs].all (fun r=>(fs::[]).contains r)))))&&(((((X (Y ag7) jw ss dy dv)&&(er.all (fun a=>dy.contains a)))&&((er.all (fun a=>du.contains a))&&(X (Y 0x6d85528cb789846) pf ko a3 a3)))&&((X (Y wr) 15445690 ac5 a3 a3)&&(X (Y 0x7176d675569340f44f38d8078452858c42448832c3201) sg 15445690 a3 a3)))&&((X (Y ag4) ua sg a3 a3)&&(X (Y 0x81558e5c83452851c42c44444047c32438c33c3883) 66572251008 xn er ee))))&&((((((((X (Y 0x6995c55434c2) ly ad6 dv dv)&&(X (Y rj) tc od dv du))&&((X (Y 0x75448b7085c65862864445443c36c2400240) od 7604061 a3 a3)&&(X (Y ri) ad9 od a3 a3)))&&((X (Y rj) oc ad9 a3 a3)&&(dv.all (fun a=>a==fq||ew.contains a))))&&(([gc,fq,fw,fs].all (fun r=>(fq::[gc,fw,fs]).contains r))&&(dv.all (fun a=>a==fw||fm.contains a))))&&((((([gc,fw,fs].all (fun r=>(fw::[gc,fs]).contains r))&&([gc,fs].all (fun r=>(gc::[fs]).contains r)))&&((dv.all (fun a=>a==fs||(B 2559).contains a))&&(X (Y vc) gj gj dy dv)))&&((X (Y 0x8158cf5ce40b5883451c47c34c2) 40812308864 15974460 a3 a3)&&(X (Y 0x89f59344b34a388407) 55848422656 40812308864 a3 a3)))&&((X (Y 0x5548d189080f84e74b70a6c8) kl 55848422656 a3 a3)&&(X (Y 0x6d97188d17907cf84d88c247286) ty yh du dz))))&&(((((X (Y 0x6567505cd3cb6ca547) gj gj ec dv)&&(X (Y ri) gj gj du ec))&&((du.all (fun a=>a==fx||eg.contains a))&&([fw,fx,fs,fp].all (fun r=>(fx::[fw,fs,fp]).contains r))))&&((du.all (fun a=>a==fp||er.contains a))&&([fw,fs,fp].all (fun r=>(fp::[fw,fs]).contains r))))&&((du.all (fun a=>a==fw||ed.contains a))&&([fw,fs].all (fun r=>(fw::[fs]).contains r)))))&&(((((du.all (fun a=>a==fs||ee.contains a))&&(X (Y uv) ra la du du))&&((X (Y 0x81588f58e34a7c94c8) np yp du dr)&&(X (Y 0x81f58a5494c85074043c3342381) rb ug ea ds)))&&((X (Y 0x8568d58147d23cb6ca409749388688307646) 50163878784 ag9 fg ef)&&(fg.all (fun a=>ea.contains a))))&&((fg.all (fun a=>ec.contains a))&&(X (Y ag4) pn pn ef fg)))))&&((((((((X (Y 0x85689581440f) s2 la du du)&&(X (Y 0x70a688) nd me du du))&&((X (Y th) kd mb ea ds)&&(X (Y 0x69344f8cf50f54f5ce84e88b70a64a4097497c95886c8348) ob tx du dy)))&&((X (Y 0x59344b34a3c9388407) wq rx a3 a3)&&([fw,fu,fx,fs,fp].all (fun r=>(fx::[fw,fu,fs,fp]).contains r))))&&(([fw,fu,fs,fp].all (fun r=>(fs::[fw,fu,fp]).contains r))&&([fw,fu,fp].all (fun r=>(fw::[fu,fp]).contains r))))&&((((([fu,fp].all (fun r=>(fp::[fu]).contains r))&&(du.all (fun a=>a==fu||ef.contains a)))&&(([fu].all (fun r=>(fu::[]).contains r))&&(X (Y 0x8d579474f60e6cd2c72472068454c57c3800) yn np dy dv)))&&((X (Y 0x5c5543480) ym yn dy dy)&&(X (Y 0x81e698512206) ya ym dy dy)))&&((X (Y zx) nl ya dy dy)&&(X (Y 0x81e698512) ub ko a3 a3))))&&((((([ft,fq,fu,fx,fs,fp].all (fun r=>(fu::[ft,fq,fx,fs,fp]).contains r))&&([ft,fq,fx,fs,fp].all (fun r=>(ft::[fq,fx,fs,fp]).contains r)))&&((a3.all (fun a=>a==fq||dt.contains a))&&([fq,fx,fs,fp].all (fun r=>(fq::[fx,fs,fp]).contains r))))&&(([fx,fs,fp].all (fun r=>(fp::[fx,fs]).contains r))&&([fx,fs].all (fun r=>(fx::[fs]).contains r))))&&((X (Y 0x89f81e71969859351244b34a3c9407386) ik lh ea dw)&&([fw,fu,fs,fp].all (fun r=>(fw::[fu,fs,fp]).contains r)))))&&(((((h8 gu 12 14 ef)&&(h8 oj 11 14 (B 3807)))&&(((B 3807).all (fun a=>dz.contains a))&&(h8 ig 12 14 fg)))&&((h8 ig 12 14 ea)&&(X (Y 0x6561855c56051c47012c0480740) jv kc fc eu)))&&((X (Y rk) ln jv fc fc)&&(X (Y 0x71b8cb84a889103) lp kv dy dy)))))&&((((((((X (Y zu) vn lp dy dy)&&(X (Y 0x5c5543480) pf vn dy dy))&&((fc.all (fun a=>dt.contains a))&&(fc.all (fun a=>dy.contains a))))&&((h8 lx 10 14 fc)&&(h8 io 10 14 ep)))&&((X (Y 0x7186d88cb84a7895c5544483) lp ko ep ex)&&(X (Y vb) gq gq ex ep)))&&(((((h8 gq 10 14 ex)&&(h8 gu 12 14 er))&&((h8 oj 11 14 (B 2015))&&((B 2015).all (fun a=>dz.contains a))))&&((X (Y uw) nh mh fo el)&&(h8 nh 10 14 fo)))&&((X (Y 0x75448b6084c56421c0) jy jy dy dx)&&(X (Y rj) gj gj dt ds))))&&(((((X (Y 0x89f81f71969938a4ca3c9549588407) yx sv dt dt)&&(X (Y 0x89f71959334a3c9407) 28360417280 yx dt dt))&&((X (Y 0x89e71840c286) 11995755200 sx dt dt)&&(X (Y wr) 460175040 ac4 dt ds)))&&((X (Y 0x4043c3341300) yw yv dt dt)&&(X (Y zy) oq yq dt dt)))&&((X (Y 0x8d189075084e5ce3cb6ca58a68a549509) si tu ex ef)&&(X (Y 0x8a08df58e5cd2882c74c55045433c3) 60144225848 np dx du))))&&((((([fx,fs,fp].all (fun r=>(fs::[fx,fp]).contains r))&&([fx,fp].all (fun r=>(fx::[fp]).contains r)))&&((X (Y tg) ic ic dt dx)&&(X (Y 0x8a071a44b38a3c95c5504543582) 47994552364 ic dt dt)))&&((X (Y 0x79180b74b7cb5096886483866063468455c55436c24c23c0480) 49073544045 iq dt ds)&&(X (Y 0x8e0716754385404) 52344913968 la eb du)))&&((X (Y 0x8a071a44b38a3c95c5504543) xm nl eb dx)&&(X (Y ag2) 47994374956 ic eb dx)))))=AB:=by decide +kernel
lemma e5:((((((((((X (Y 0x5cd2882c74c55044045433c3582382) uk ku ez eg)&&(X (Y vb) gq gq eb dx))&&(X (Y zy) yu sw a3 a3))&&(eb.all (fun a=>a==fx||et.contains a)))&&((((eb.all (fun a=>a==fs||ei.contains a))&&(eb.all (fun a=>a==fu||fj.contains a)))&&(eb.all (fun a=>a==fp||ep.contains a)))&&((h8 jd 11 14 eb)&&(X (Y 0x6567505cd3cb6ca547) gj gj dx ds))))&&((((X (Y 0x75449160e585702400) ad0 kt dx dy)&&(X (Y 0x4496c53452857441c44032c3701) oa lp eh ep))&&([63,4032,gc,fr].all (fun r=>(4032::[63,gc,fr]).contains r)))&&(([63,gc,fr].all (fun r=>(gc::[63,fr]).contains r))&&([63,fr].all (fun r=>(fr::[63]).contains r)))))&&((((X (Y 0x8cf40b30b8897892863457c31c0100) yk je ec dr)&&(X (Y sd) yj yk ec ec))&&(X (Y zt) 48330365760 yj dx ec))&&((h8 gu 12 14 du)&&(h8 oj 11 14 dz))))&&(((((((X (Y 0x5937138926ca3c95474078467444435c18c0) 7079643 kl ec dv)&&(X (Y 0x65660a4877445c12c0) ir ir ec dw))&&(X (Y 0x6d88cb7898460c0) px vn dy dy))&&(X (Y 0x8957135ca8c9747185484783601) 53448278065 7079643 dy ec))&&((((X (Y 0x89e2863c3382341400) 16106128335 rb dz dz)&&(X (Y 0x8a08df2882c75435825c1480) ni 16106128335 dz dz))&&(X (Y 0x89f71959344b3c9388407) xx gr a3 a3))&&((X (Y 0x81e698512206) gy xx a3 a3)&&(X (Y ag5) ib gy a3 a3))))&&((((X (Y ab9) vi vh a3 a3)&&(X (Y s4) ja gr a3 a3))&&([63,4032,ft,fq,fr,gp,fw,fx,fs,fp].all (fun r=>(fr::[63,4032,ft,fq,gp,fw,fx,fs,fp]).contains r)))&&(([63,4032,ft,fq,gp,fw,fx,fs,fp].all (fun r=>(fs::[63,4032,ft,fq,gp,fw,fx,fp]).contains r))&&([63,4032,ft,fq,gp,fw,fx,fp].all (fun r=>(fw::[63,4032,ft,fq,gp,fx,fp]).contains r)))))&&(((([63,4032,ft,fq,gp,fx,fp].all (fun r=>(gp::[63,4032,ft,fq,fx,fp]).contains r))&&([63,4032,ft,fq,fx,fp].all (fun r=>(fx::[63,4032,ft,fq,fp]).contains r)))&&([63,4032,ft,fq,fp].all (fun r=>(fp::[63,4032,ft,fq]).contains r)))&&(([63,4032,ft,fq].all (fun r=>(4032::[63,ft,fq]).contains r))&&([63,ft,fq].all (fun r=>(63::[ft,fq]).contains r))))))&&(((((((X (Y 0x40f8cb84a7c7103) oa lm ec dz)&&(X (Y tf) jy ir a3 a3))&&(X (Y 0x8a071a2885c55045435824c1480) 51266718703 gm a3 a3))&&(X (Y rh) gg gg ea dr))&&((((X (Y 0x5d370a688747141) my vp a3 a3)&&([63,ft,fq,fr,fu,fx,fs,fp].all (fun r=>(ft::[63,fq,fr,fu,fx,fs,fp]).contains r)))&&([63,fq,fr,fu,fx,fs,fp].all (fun r=>(fp::[63,fq,fr,fu,fx,fs]).contains r)))&&(([63,fq,fr,fu,fx,fs].all (fun r=>(fx::[63,fq,fr,fu,fs]).contains r))&&([63,fq,fr,fu,fs].all (fun r=>(fu::[63,fq,fr,fs]).contains r)))))&&(((([63,fq,fr,fs].all (fun r=>(fs::[63,fq,fr]).contains r))&&(X (Y 0x71959344b34a3c9388407) gi gi ec du))&&(X (Y zx) ms jw dy dy))&&(([4032,gc,ft,fq,fw,fu,fx,fs,fp].all (fun r=>(fx::[4032,gc,ft,fq,fw,fu,fs,fp]).contains r))&&([4032,gc,ft,fq,fw,fu,fs,fp].all (fun r=>(ft::[4032,gc,fq,fw,fu,fs,fp]).contains r)))))&&(((([4032,gc,fq,fw,fu,fs,fp].all (fun r=>(fs::[4032,gc,fq,fw,fu,fp]).contains r))&&([4032,gc,fq,fw,fu,fp].all (fun r=>(fw::[4032,gc,fq,fu,fp]).contains r)))&&([4032,gc,fq,fu,fp].all (fun r=>(fu::[4032,gc,fq,fp]).contains r)))&&(([4032,gc,fq,fp].all (fun r=>(fp::[4032,gc,fq]).contains r))&&([4032,gc,fq].all (fun r=>(gc::[4032,fq]).contains r))))))&&((((((([4032,fq].all (fun r=>(4032::[fq]).contains r))&&(et.all (fun a=>eb.contains a)))&&(dv.all (fun a=>a==63||et.contains a)))&&(([63,fu,fs,fp].all (fun r=>(63::[fu,fs,fp]).contains r))&&(X (Y 0x6998cb4497478078452853c31037026c1381) ve yc ff ew)))&&((((ds.all (fun a=>a==63||ff.contains a))&&(X (Y 0x6935c8747285582701) io io eb dr))&&([63,fw,fu,fx,fs,fp].all (fun r=>(63::[fw,fu,fx,fs,fp]).contains r)))&&(([fw,fu,fx,fs,fp].all (fun r=>(fw::[fu,fx,fs,fp]).contains r))&&([4032,gc,ft,fq,fw,fu,fp].all (fun r=>(gc::[4032,ft,fq,fw,fu,fp]).contains r)))))&&(((([63,4032,gc,ft,fq,gp,fw,fu,fs,fp].all (fun r=>(gc::[63,4032,ft,fq,gp,fw,fu,fs,fp]).contains r))&&([63,4032,ft,fq,gp,fw,fu,fs,fp].all (fun r=>(fs::[63,4032,ft,fq,gp,fw,fu,fp]).contains r)))&&([63,4032,ft,fq,gp,fw,fu,fp].all (fun r=>(63::[4032,ft,fq,gp,fw,fu,fp]).contains r)))&&(([4032,ft,fq,gp,fw,fu,fp].all (fun r=>(gp::[4032,ft,fq,fw,fu,fp]).contains r))&&([4032,ft,fq,fw,fu,fp].all (fun r=>(fp::[4032,ft,fq,fw,fu]).contains r)))))&&(((([4032,ft,fq,fw,fu].all (fun r=>(fw::[4032,ft,fq,fu]).contains r))&&([4032,ft,fq,fu].all (fun r=>(fu::[4032,ft,fq]).contains r)))&&([4032,ft,fq].all (fun r=>(fq::[4032,ft]).contains r)))&&(([4032,ft].all (fun r=>(ft::[4032]).contains r))&&([4032].all (fun r=>(4032::[]).contains r))))))=AB:=by decide +kernel
lemma j7:((((((((d8 ah2 4718598 1048592 255 0 0 4 bW)&&(d8 mr 549184 1314944 lw 32 33 6 aC))&&((d8 jr 415236096 538968064 255 0 0 3 aD)&&(d8 s7 af6 538970624 lw 32 33 5 aE)))&&((d8 vl 268436512 536872976 511 0 0 3 aG)&&(d8 af8 318768194 145 s6 32 32 4 aH)))&&((d8 pc af5 539232768 gz 2080 2209 7 aI)&&(d8 jq 12600576 1247232 lw 32 34 6 aK)))&&(((((d8 mf 4719682 262289 lw 0 0 7 aO)&&(d8 pw 8598323236 38657851400 lw 0 0 5 aQ))&&((d8 lv 4727872 331904 lw 0 0 5 aR)&&(d8 ze 8589935680 18253611520 511 0 0 4 aS)))&&((d8 wx 260596032 540449408 gf 32 32 10 aU)&&(d8 wn 12600612 1247248 gz ie 0x8618e3 8 aV)))&&((d8 nq af0 vr ny ia 0x24924920 9 aW)&&(d8 ab3 516448294 ae4 ij 32 32 10 aX))))&&(((((d8 zf 8589935616 17179968000 255 0 0 4 aY)&&(d8 rg 8589942848 3221262976 s6 32 34 7 Ja))&&((d8 kr 8594129984 18255970816 lw 32 33 6 Jc)&&(d8 km aa6 zg gz jl 0x23861 8 Jd)))&&((d8 zo 8757706754 2147483656 255 0 0 4 Je)&&(d8 oq 9063890948 21477982232 jj 32 35 8 Jg)))&&((d8 kg vv 1114240 s6 jl wf 7 Jt)&&(d8 um 13131814 1245200 ab7 32 34 7 Ju))))&&(((((d8 nq af0 vr ny jl 0x24864 9 Jv)&&(d8 kd 13133056 1247360 gz jk 0x9218a4924 9 Jx))&&((d8 pv 8589959462 40802355848 ga ie 0x8a28a2 9 Kb)&&(d8 oj 8598872358 40805501576 fz it 0x218a28a49a2 11 Kc)))&&((d8 mh 8594654274 20403454617 gv jl wf 10 Kd)&&(d8 sf 9072280832 56374594048 gh ie 0x862864 9 Kf)))&&((d8 km aa6 zg gz 2080 2145 7 Kh)&&(d8 ag9 4212032 3510784 gz 2080 2210 7 Ki))))=AB:=by decide +kernel
lemma j8:((((((((d8 ad7 193470528 539400832 ga jl 0x238e2 8 Kl)&&(d8 po 8602518884 56911727129 ij 32 32 10 Kv))&&((d8 lf aa3 xt ij 32 34 10 Kz)&&(d8 lf aa3 xt ij 32 32 10 La)))&&((d8 kg vv 1114240 s6 0 0 5 Lh)&&(d8 ae0 167772194 536873608 lw 0 0 4 Li)))&&((d8 174762 8226 166536 s6 0 0 3 Ln)&&(d8 vm 4727872 2462336 gz jl 0x22860 6 Lo)))&&(((((d8 nr 482346240 540019200 gz 32 32 6 Lt)&&(d8 ry 13133094 1247376 gv it 0x218a18a28a2 8 Lu))&&((d8 mb 4744512 1380480 gz jk 0x8638e38e1 8 Lw)&&(d8 sc 12584000 464896 lw 0 0 5 Ma)))&&((d8 ac9 382230566 538116112 jc ia 0x24923861 9 Mf)&&(d8 iz 482344996 vr gz ie 0x8a1862 7 Mj)))&&((d8 ab5 482361380 ae4 gh jl 0x22821 8 Mk)&&(d8 aa8 13133158 1513617 fz jx 0x8649659229239a2 11 Mm))))&&(((((d8 rx 12600576 3377664 gz 32 32 7 Mn)&&(d8 xo vx 59593984145 fv 32 32 12 Mu))&&((d8 14114112 12600640 1513472 jj jl 0x23863 8 Mz)&&(d8 rz 13116450 198800 gz jl 0x228a0 7 Nd)))&&((d8 ng aa2 xw ga ia 0x228a48a0 8 Nh)&&(d8 xk 9056026658 55300063257 gf 2080 2080 9 Nj)))&&((d8 sx 9026151424 19327451776 jj 32 33 7 Nk)&&(d8 su 9080685888 22552089088 gf iu 0x8a28a29248a2 10 Nl))))&&(((((d8 nm aa0 ot fv 32 32 11 Nm)&&(d8 nm aa0 ot fv 32 32 11 Nq))&&((d8 ad8 193462336 539232896 jj ie 0x8e18e3 8 Ns)&&(d8 xh 9072295972 56374820888 fz ie 0x8a2922 11 Nt)))&&((d8 wz 209715492 540019208 jj 2080 2273 8 Ny)&&(d8 ac6 415236128 ae7 gz 32 33 7 Oa)))&&((d8 xp pk 58519980176 fz 32 32 11 Oh)&&(d8 mg 8799649828 39194722312 jj 32 32 8 Ot))))=AB:=by decide +kernel
lemma n2:(((((((d8 xg 323494976 331904 ab7 32 32 6 Pd)&&(d8 od af6 539200000 gz jl 0x228a1 6 Pk))&&(d8 ob 482362624 540248576 gh ia 0x228a58e3 9 Pl))&&((d8 ac5 af5 539466240 ga jk 0x8228638a3 7 Pm)&&(d8 xn 8602518560 51541936664 ny 0 0 8 Pn)))&&((((d8 7604061 4195652 3408409 gz 32 32 5 Pt)&&(d8 tx 9039257600 54226288640 gh ia 0x248e18a2 8 Pv))&&(d8 yh 8774492224 38118005376 gv 0 0 8 Pw))&&((d8 pn 9093276928 58519161472 fz ie 0x962962 10 Qb)&&(d8 16510848 13133056 3377792 lr 32 32 10 Qd))))&&((((d8 ab4 516448256 540246016 0x3fffffffffffff ia ac1 9 Rd)&&(d8 lx af4 ae5 gh ia 0x238e2962 10 Rh))&&(d8 ko 8749318144 35972710400 lw 0 0 7 Ri))&&((d8 lx af4 ae5 gh jk 0x8a28a28a2 9 Rk)&&(d8 ac4 449323042 ae7 ga jl 0x208a2 8 Rm))))&&((((d8 yv 9047647296 nn gf iu 0x8628a28a48a3 10 Rn)&&((d8 ab6 466093154 539232921 fz ia 0x208a1924 10 Sk)&&(d8 ng aa2 xw ga jk 0x8e18a2921 9 Sm)))&&(d8 pb af2 ae6 gf 32 33 10 Hy))&&((d8 pb af2 ae6 gf 32 32 10 Hz)&&(d8 ww 382231846 538118288 ks 32 32 10 Ib))))=AB:=by decide +kernel
lemma b7:((((((((i9 jo wd vs ga)&&(i9 kf 8937792 1448064 jj))&&((i9 gy wh ue ga)&&(i9 gr nf mv ga)))&&((i9 lh aa1 xu gf)&&(i9 lc af3 ae8 gz)))&&((i9 d0 jm kx fy)&&(i9 ir vz vu gv)))&&(((((i9 kk vx ae9 ks)&&(i9 ji aa5 zh gz))&&((i9 iq ru py fz)&&(i9 gn mq li gb)))&&((i9 gl pe ou ga)&&(i9 ku vv 3244672 jj)))&&((i9 im rv nn gv)&&(i9 gj nv nt gh))))&&(((((i9 ib rt pu ga)&&(i9 ke ab2 465041 gh))&&((i9 iv rq pp gx)&&(i9 iy aa4 ot ij)))&&((i9 ik ti sk gf)&&(i9 ic tn sr lr)))&&((i9 iw tm sp fz)&&(i9 ig rr pt fv))))&&(((((i9 io pk ta jc)&&(i9 gg mm lj gh))&&((i9 gq ol oi ga)&&(i9 ix vy vt gv)))&&((i9 gu ml md fv)&&(i9 gi ma lz fz)))&&((i9 jb tj sn fz)&&(i9 jd tk so gf))))=AB:=by decide +kernel
lemma j2:((((i9 je tp sq jc)&&(i9 gm mo lk fv))&&(i9 ii ph pg gb))&&(i9 gw mu mt gk))=AB:=by decide +kernel
lemma f1:((((((((((a7 jo jl 0x218a4 9 aJ)&&(a7 kf ie 0x8618e3 8 aL))&&(a7 jo 32 32 9 aM))&&(a7 jo 32 33 9 aP))&&((((a7 jo it 0x248649238e2 9 aT)&&(a7 gy 32 33 9 Jb))&&(a7 gr iu 0x8a2924924825 9 Jf))&&(a7 gy 32 32 9 Jh)))&&((((a7 gy 32 33 9 Ji)&&(a7 gy ie 0x924924 9 Jj))&&(a7 lh 32 32 10 Jk))&&(a7 lc 2080 2209 7 Jl)))&&((((a7 lc 2080 2273 7 Jm)&&(a7 lc 2080 2273 7 Jn))&&(a7 d0 jx 0xa669a49649a38e3 14 Jo))&&(a7 ir 32 33 9 Jp)))&&(((((((a7 ir 2080 2210 9 Jq)&&(a7 ir 32 33 9 Jr))&&(a7 ir iu 0x8a49248e38e2 9 Js))&&(a7 kk jk 0x9219a3921 11 Jw))&&((((a7 ji 32 32 8 Jy)&&(a7 ji 32 32 8 Jz))&&(a7 ji 32 33 8 Ka))&&(a7 iq 32 33 10 Ke)))&&((((a7 iq 32 32 10 Kg)&&(a7 iq it 0x258a58a2922 10 Kj))&&(a7 iq 0 0 10 Kk))&&(a7 iq it 0x218a58a5922 10 Km)))&&((((a7 iq iu 0x862962965922 10 Kn)&&(a7 gn 2080 2210 11 Ko))&&(a7 gl 32 33 9 Kp))&&(a7 ku 32 32 8 Kq))))&&(((((((a7 gl 32 32 9 Kr)&&(a7 gl 32 32 9 Ks))&&(a7 gl 32 33 9 Kt))&&(a7 gl jk 0x8649248e3 9 Ku))&&((((a7 gn 2080 2144 11 Kw)&&(a7 gn 2080 2146 11 Kx))&&(a7 gn 2080 2145 11 Ky))&&(a7 gn 32 32 11 Lb)))&&((((a7 gn 32 33 11 Lc)&&(a7 gn 32 33 11 Ld))&&(a7 gn 32 33 11 Le))&&(a7 gn 32 34 11 Lf)))&&((((a7 gn 32 33 11 Lg)&&(a7 ku ie 0x861860 6 Lj))&&(a7 gl it 0x218a28a28a2 8 Lk))&&(a7 im 32 33 8 Ll))))&&(((((((a7 im 2080 2210 8 Lm)&&(a7 im ie 0x8e28a1 8 Lp))&&(a7 im 32 33 8 Lq))&&(a7 im 32 34 8 Lr))&&((((a7 im ia 0x228a2862 8 Ls)&&(a7 gn mj 0x8a29659658a28a2965 11 Lv))&&(a7 kf ie 0x861861 7 Lx))&&(a7 gj ie 0x861924 9 Ly)))&&((((a7 gj ie 0x924861 9 Lz)&&(a7 gj jl 0x23924 9 Mb))&&(a7 gj ia ac1 9 Mc))&&(a7 gj ie 0x8e1924 9 Md)))&&((((a7 d0 ld af9 14 Me)&&(a7 kk it 0x21862924921 11 Mg))&&(a7 ib jl wf 10 Mh))&&(a7 kf ie 0x8e2863 8 Mi))))=AB:=by decide +kernel
lemma f2:((((((((((a7 ke ia 0x229628e2 9 Ml)&&(a7 gr ia 0x228a5922 10 Mo))&&(a7 kk lu 0x258a18649269a2 11 Mp))&&(a7 iv 32 34 13 Mq))&&((((a7 iv 32 34 13 Mr)&&(a7 iv 32 33 13 Ms))&&(a7 iv 32 34 13 Mt))&&(a7 iv 32 32 13 Mv)))&&((((a7 ib 32 32 9 Mw)&&(a7 ib 32 33 9 Mx))&&(a7 ib 32 33 9 My))&&(a7 ib 32 32 9 Na)))&&((((a7 ib ia 0x249238a3 9 Nb)&&(a7 ke 2080 2145 8 Nc))&&(a7 ke 32 32 8 Nf))&&(a7 ke jg 0x248e18628a48a28a2 8 Ng)))&&(((((((a7 jo ie 0x8228a2 8 Ni)&&(a7 iy 32 33 10 Nn))&&(a7 iy 32 33 10 No))&&(a7 iy iu 0x965961864922 10 Np))&&((((a7 iv uy ux 13 Nr)&&(a7 ku 32 35 8 Nu))&&(a7 gl ie 0x8618a2 10 Nv))&&(a7 ik 32 32 11 Nw)))&&((((a7 d0 mj 0xa699a69a68e4925965 14 Nx)&&(a7 ic ie 0x8618a5 10 Nz))&&(a7 iw it 0x268e3866965 11 Ob))&&(a7 ig 32 33 12 Oc)))&&((((a7 ig 32 33 12 Od)&&(a7 ig ac3 ac2 12 Oe))&&(a7 ig 32 34 12 Of))&&(a7 io jk 0x9a39628a2 10 Og))))&&(((((((a7 ig 32 32 12 Oi)&&(a7 io 32 33 9 Oj))&&(a7 io 32 33 9 Ok))&&(a7 io 32 33 9 Ol))&&((((a7 io 32 33 9 Om)&&(a7 io ia 0x22924924 9 On))&&(a7 gg 32 32 9 Oo))&&(a7 gg ie 0x8218a2 9 Op)))&&((((a7 gg 32 33 9 Oq)&&(a7 gg 32 32 9 Os))&&(a7 gg 32 32 9 Ou))&&(a7 gg jk 0x8a18e4924 9 Ov)))&&((((a7 gg 32 32 9 Ow)&&(a7 gg jk 0x9249238a1 9 Ox))&&(a7 gq 32 32 9 Oy))&&(a7 gq 32 33 9 Oz))))&&(((((((a7 gq 32 33 9 Pa)&&(a7 gq 32 31 9 Pb))&&(a7 gq ia 0x219248e4 9 Pc))&&(a7 ig wj wi 12 Pe))&&((((a7 d0 jg 0x289a69a69a78e4965 14 Pf)&&(a7 ix ie 0x8e3862 8 Pg))&&(a7 ix jl 0x208e2 8 Ph))&&(a7 ix ia 0x238e28a1 8 Pi)))&&((((a7 ix iu 0x8618a38a28a2 8 Pj)&&(a7 iw 32 32 10 Po))&&(a7 gj 0 0 8 Pp))&&(a7 gj it 0x238648638e3 8 Pq)))&&((((a7 gj 0 0 8 Pr)&&(a7 gj 32 32 8 Ps))&&(a7 gj ia 0x228638e3 8 Pu))&&(a7 iw ia 0x218e4861 10 Px))))=AB:=by decide +kernel
lemma f3:((((((((((a7 iw 32 34 10 Py)&&(a7 iw it 0x24925865863 10 Pz))&&(a7 gu mj 0x9a79e18e49248a59a3 12 Qa))&&(a7 gu jx 0x9e78658e49e4966 12 Qc))&&((((a7 gu 32 33 12 Qe)&&(a7 gu 32 32 12 Qf))&&(a7 gu 32 32 12 Qg))&&(a7 ix ie 0x8228a4 9 Qh)))&&((((a7 gi 32 32 10 Qi)&&(a7 gi 32 32 10 Qj))&&(a7 gi 32 32 10 Qk))&&(a7 gi 32 32 10 Ql)))&&((((a7 gi 32 33 10 Qm)&&(a7 gi mw zr 10 Qn))&&(a7 jb 2080 2145 10 Qo))&&(a7 jb 32 33 10 Qp)))&&(((((((a7 jb 32 34 10 Qq)&&(a7 jb 32 31 10 Qr))&&(a7 gr jl 0x238e1 8 Qs))&&(a7 gr 32 32 8 Qt))&&((((a7 gr 32 33 8 Qu)&&(a7 gr 0 0 8 Qv))&&(a7 gr 32 34 8 Qw))&&(a7 gr 32 32 8 Qx)))&&((((a7 gr ia 0x238a28a2 8 Qy)&&(a7 jb jx 0x8639659659218a1 10 Qz))&&(a7 ik 32 33 10 Ra))&&(a7 lh 32 32 10 Rb)))&&((((a7 ik 32 34 10 Rc)&&(a7 ik 32 32 10 Re))&&(a7 ik lu 0x25965964864925 10 Rf))&&(a7 gu ip se 12 Rg))))&&(((((((a7 gq jl wf 10 Rj)&&(a7 d0 it 0x24965965924 14 Rl))&&(a7 ic 32 32 9 Ro))&&(a7 ic 32 32 9 Rp))&&((((a7 ic 32 32 9 Rq)&&(a7 ic ie 0x8648a4 9 Rr))&&(a7 d0 jg 0x238e39269a68e59a4 14 Rs))&&(a7 jd 32 32 11 Rt)))&&((((a7 jd 32 33 11 Ru)&&(a7 jd 32 32 11 Rv))&&(a7 jd 32 32 11 Rw))&&(a7 gq 32 32 9 Rx)))&&((((a7 gq 32 32 9 Ry)&&(a7 gq ia 0x248a28e4 9 Rz))&&(a7 jd jg 0x258618669658a19a3 11 Sa))&&(a7 je 32 33 9 Sb))))&&(((((((a7 je 32 33 9 Sc)&&(a7 je 32 33 9 Sd))&&(a7 je 32 33 9 Se))&&(a7 je ie 0x922924 9 Sf))&&((((a7 d0 iu 0x924965924925 14 Sg)&&(a7 gm 2080 2081 11 Sh))&&(a7 gm 2080 2145 11 Si))&&(a7 gm 2080 2209 11 Sj)))&&((((a7 gm 32 32 11 Sl)&&(a7 gm 32 33 11 Sn))&&(a7 gm 32 34 11 So))&&(a7 gm 32 32 11 Sp)))&&((((a7 gm 32 32 11 Sq)&&(a7 gm 32 33 11 Sr))&&(a7 lh 2080 2145 10 Ss))&&(a7 gm 32 32 11 Su))))=AB:=by decide +kernel
lemma j3:((((((((a7 ir ah6 ah5 8 Sv)&&(a7 gm wg we 11 Sw))&&((a7 d0 iu 0x9259659249e2 14 Sx)&&(a7 gg ie 0x8608a4 9 Sy)))&&((a7 gg lu 0x239249238638e1 9 Sz)&&(a7 gg ld ag0 9 Ta)))&&((a7 gu 2080 2210 11 Tb)&&((a7 gi ia 0x208a2961 10 Tc)&&(a7 gi iu 0x9218a3863924 10 Td))))&&(((((a7 gi 32 32 10 Te)&&(a7 gi 32 32 10 Tf))&&((a7 gi 32 32 10 Tg)&&(a7 gi ld ag6 10 Th)))&&((a7 gi jg 0x248e58e4864923923 10 Ti)&&(a7 gu 32 32 11 Hs)))&&((a7 ii 2080 2146 11 Ht)&&((a7 ii 2080 2082 11 Hu)&&(a7 ii 2080 2145 11 Hv)))))&&(((((a7 ii 32 33 11 Hw)&&(a7 ii 32 32 11 Hx))&&((a7 ii 32 32 11 Ia)&&(a7 ii 32 32 11 Ic)))&&((a7 ii 32 32 11 Id)&&(a7 gw 2080 2210 11 Ie)))&&((a7 gw 2080 2146 11 If)&&((a7 gw 32 32 11 Ig)&&(a7 gw 2080 2210 11 Ih)))))&&(((((a7 gw lu 0x269259628a18a2 11 Ii)&&(a7 gw jx 0x9a79a58e58a18a2 11 Ij))&&((a7 gw 32 31 11 Ik)&&(a7 gw 32 33 11 Il)))&&((a7 gw 32 32 11 Im)&&(a7 gw mw zq 11 In)))&&((a7 gw wv wu 11 Io)&&((a7 gw jg 0x249259658a28a28a3 11 Ip)&&(a7 d0 il nz 14 Iq)))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 ah2 4718598 1048592 255 0 0 4 [] bW dx)&&(a5 mr 549184 1314944 lw 32 33 6 [] aC ef))&&(a5 jr 415236096 538968064 255 0 0 3 [] aD a3))&&(a5 s7 af6 538970624 lw 32 33 5 [] aE dr))&&((((a5 vl 268436512 536872976 511 0 0 3 [] aG a3)&&(a5 af8 318768194 145 s6 32 32 4 [] aH a3))&&(a5 pc af5 539232768 gz 2080 2209 7 [] aI dr))&&(a5 jo wd vs ga jl 0x218a4 9 [] aJ es)))&&((((a5 jq 12600576 1247232 lw 32 34 6 [] aK dx)&&(a5 kf 8937792 1448064 jj ie 0x8618e3 8 [] aL ef))&&(a5 jo wd vs ga 32 32 9 [fq] aM ed))&&(a5 mf 4719682 262289 lw 0 0 7 [] aO el)))&&((((a5 jo wd vs ga 32 33 9 [gc,fq] aP el)&&(a5 pw 8598323236 38657851400 lw 0 0 5 [] aQ a3))&&(a5 lv 4727872 331904 lw 0 0 5 [] aR a3))&&(a5 ze 8589935680 18253611520 511 0 0 4 [] aS dv)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 wx 260596032 540449408 gf 32 32 10 [] aU ds)&&(a5 ab3 516448294 ae4 ij 32 32 10 [] aX dt))&&(a5 zf 8589935616 17179968000 255 0 0 4 [] aY ec))&&(a5 rg 8589942848 3221262976 s6 32 34 7 [] Ja eo))&&((((a5 gy wh ue ga 32 33 9 [] Jb fe)&&(a5 kr 8594129984 18255970816 lw 32 33 6 [] Jc dv))&&(a5 zo 8757706754 2147483656 255 0 0 4 [] Je dz))&&(a5 gr nf mv ga iu 0x8a2924924825 9 [] Jf dx)))&&((((a5 oq 9063890948 21477982232 jj 32 35 8 [] Jg ew)&&(a5 gy wh ue ga 32 32 9 [ft,fr] Jh es))&&(a5 gy wh ue ga 32 33 9 [ft,fq,fr] Ji el))&&(a5 lh aa1 xu gf 32 32 10 [] Jk ds)))&&((((a5 lc af3 ae8 gz 2080 2209 7 [] Jl ej)&&(a5 lc af3 ae8 gz 2080 2273 7 [ft] Jm ek))&&(a5 lc af3 ae8 gz 2080 2273 7 [ft,fq] Jn dr))&&(a5 ir vz vu gv 32 33 9 [] Jp eu)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((a5 ir vz vu gv 2080 2210 9 [63] Jq ev)&&((a5 ir vz vu gv 32 33 9 [63,fq] Jr fb)&&(a5 kg vv 1114240 s6 jl wf 7 [] Jt ef)))&&((((a5 um 13131814 1245200 ab7 32 34 7 [] Ju ed)&&(a5 ji aa5 zh gz 32 32 8 [fr] Jy eg))&&(a5 ji aa5 zh gz 32 32 8 [gc,fr] Jz fh))&&(a5 pv 8589959462 40802355848 ga ie 0x8a28a2 9 [] Kb dv)))&&((((a5 mh 8594654274 20403454617 gv jl wf 10 [] Kd el)&&(a5 iq ru py fz 32 33 10 [] Ke fe))&&(a5 sf 9072280832 56374594048 gh ie 0x862864 9 [] Kf ek))&&(a5 iq ru py fz 32 32 10 [fr] Kg es)))&&((((a5 km aa6 zg gz 2080 2145 7 [] Kh dr)&&(a5 ag9 4212032 3510784 gz 2080 2210 7 [] Ki ef))&&(a5 iq ru py fz it 0x258a58a2922 10 [fq,fr] Kj ed))&&(a5 iq ru py fz 0 0 10 [gc,fq,fr] Kk fm)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 ad7 193470528 539400832 ga jl 0x238e2 8 [] Kl ds)&&(a5 iq ru py fz it 0x218a58a5922 10 [gc,fq,fr,fx] Km em))&&(a5 gn mq li gb 2080 2210 11 [] Ko dz))&&(a5 gl pe ou ga 32 33 9 [] Kp en))&&((((a5 ku vv 3244672 jj 32 32 8 [] Kq ef)&&(a5 gl pe ou ga 32 32 9 [fr] Kr ej))&&(a5 gl pe ou ga 32 32 9 [ft,fr] Ks eh))&&(a5 gl pe ou ga 32 33 9 [4032,ft,fr] Kt ee)))&&((((a5 po 8602518884 56911727129 ij 32 32 10 [] Kv dr)&&(a5 gn mq li gb 2080 2144 11 [fr] Kw eb))&&(a5 gn mq li gb 2080 2146 11 [63,fr] Kx dx))&&(a5 gn mq li gb 2080 2145 11 [63,ft,fr] Ky ec)))&&((((a5 lf aa3 xt ij 32 34 10 [] Kz ee)&&(a5 lf aa3 xt ij 32 32 10 [gc] La dr))&&(a5 gn mq li gb 32 32 11 [63,4032,ft,fr] Lb du))&&(a5 gn mq li gb 32 33 11 [63,4032,gc,ft,fr] Lc dy)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((a5 gn mq li gb 32 33 11 [63,4032,gc,ft,fr,fp] Ld ds)&&((a5 gn mq li gb 32 33 11 [63,4032,gc,ft,fr,fw,fp] Le dr)&&(a5 gn mq li gb 32 34 11 [63,4032,gc,ft,fr,fw,fs,fp] Lf dv)))&&((((a5 gn mq li gb 32 33 11 [63,4032,gc,ft,fr,fw,fx,fs,fp] Lg ea)&&(a5 kg vv 1114240 s6 0 0 5 [] Lh a3))&&(a5 ae0 167772194 536873608 lw 0 0 4 [] Li a3))&&(a5 ku vv 3244672 jj ie 0x861860 6 [] Lj a3)))&&((a5 gl pe ou ga it 0x218a28a28a2 8 [] Lk a3)&&((a5 im rv nn gv 32 33 8 [] Ll dz)&&(a5 im rv nn gv 2080 2210 8 [fr] Lm dx))))&&((((a5 174762 8226 166536 s6 0 0 3 [] Ln a3)&&(a5 vm 4727872 2462336 gz jl 0x22860 6 [] Lo a3))&&(a5 im rv nn gv ie 0x8e28a1 8 [ft,fr] Lp du))&&(a5 im rv nn gv 32 33 8 [gc,ft,fr] Lq ds)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma G8:((((a5 im rv nn gv 32 34 8 [gc,ft,fr,fw] Lr ec)&&((a5 im rv nn gv ia 0x228a2862 8 [4032,gc,ft,fr,fw] Ls a3)&&(a5 nr 482346240 540019200 gz 32 32 6 [] Lt a3)))&&(a5 mb 4744512 1380480 gz jk 0x8638e38e1 8 [] Lw ds))&&((a5 kf 8937792 1448064 jj ie 0x861861 7 [] Lx a3)&&(a5 sc 12584000 464896 lw 0 0 5 [] Ma ee)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma C7:((((a5 gj nv nt gh ia ac1 9 [4032,ft,fq] Mc ed)&&((a5 kk vx ae9 ks it 0x21862924921 11 [] Mg ev)&&(a5 ib rt pu ga jl wf 10 [] Mh ei)))&&((a5 kf 8937792 1448064 jj ie 0x8e2863 8 [] Mi eo)&&(a5 iz 482344996 vr gz ie 0x8a1862 7 [] Mj dv)))&&((a5 ab5 482361380 ae4 gh jl 0x22821 8 [] Mk dv)&&(a5 rx 12600576 3377664 gz 32 32 7 [] Mn dx)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 kk vx ae9 ks lu 0x258a18649269a2 11 [] Mp fa)&&(a5 iv rq pp gx 32 34 13 [] Mq fd))&&(a5 iv rq pp gx 32 34 13 [fr] Mr eu))&&(a5 iv rq pp gx 32 33 13 [63,fr] Ms ev))&&((((a5 iv rq pp gx 32 34 13 [63,fq,fr] Mt fb)&&(a5 xo vx 59593984145 fv 32 32 12 [] Mu fa))&&(a5 iv rq pp gx 32 32 13 [63,ft,fq,fr] Mv fa))&&(a5 ib rt pu ga 32 32 9 [] Mw ek)))&&((((a5 ib rt pu ga 32 33 9 [fq] Mx en)&&(a5 ib rt pu ga 32 33 9 [fq,fr] My ei))&&(a5 14114112 12600640 1513472 jj jl 0x23863 8 [] Mz ef))&&(a5 ib rt pu ga 32 32 9 [63,fq,fr] Na eh)))&&((((a5 ke ab2 465041 gh 2080 2145 8 [] Nc dw)&&(a5 rz 13116450 198800 gz jl 0x228a0 7 [] Nd dr))&&(a5 ke ab2 465041 gh 32 32 8 [gp] Nf dr))&&(a5 ke ab2 465041 gh jg 0x248e18628a48a28a2 8 [gp,fs] Ng a3)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v7:(((((a5 ng aa2 xw ga ia 0x228a48a0 8 [] Nh a3)&&((a5 jo wd vs ga ie 0x8228a2 8 [] Ni a3)&&(a5 xk 9056026658 55300063257 gf 2080 2080 9 [] Nj a3)))&&((a5 sx 9026151424 19327451776 jj 32 33 7 [] Nk dt)&&((a5 nm aa0 ot fv 32 32 11 [] Nm ev)&&(a5 iy aa4 ot ij 32 33 10 [ft] Nn fd))))&&((a5 iy aa4 ot ij 32 33 10 [gc,ft,fr] No fa)&&((a5 nm aa0 ot fv 32 32 11 [fq] Nq dw)&&(a5 ad8 193462336 539232896 jj ie 0x8e18e3 8 [] Ns em))))&&((a5 xh 9072295972 56374820888 fz ie 0x8a2922 11 [] Nt ew)&&((a5 gl pe ou ga ie 0x8618a2 10 [] Nv eg)&&(a5 ik ti sk gf 32 32 11 [] Nw eg))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 wz 209715492 540019208 jj 2080 2273 8 [] Ny ey)&&(a5 ic tn sr lr ie 0x8618a5 10 [] Nz en))&&(a5 ac6 415236128 ae7 gz 32 33 7 [] Oa ee))&&(a5 ig rr pt fv 32 33 12 [] Oc en))&&((((a5 ig rr pt fv 32 33 12 [fr] Od ei)&&(a5 ig rr pt fv 32 34 12 [63,fq,fr] Of ej))&&(a5 xp pk 58519980176 fz 32 32 11 [] Oh eh))&&(a5 ig rr pt fv 32 32 12 [63,ft,fq,fr] Oi eh)))&&((((a5 io pk ta jc 32 33 9 [] Oj ei)&&(a5 io pk ta jc 32 33 9 [63] Ok ej))&&(a5 io pk ta jc 32 33 9 [63,ft] Ol eh))&&(a5 io pk ta jc 32 33 9 [63,4032,ft] Om ek)))&&((((a5 io pk ta jc ia 0x22924924 9 [63,4032,ft,fq] On dr)&&(a5 gg mm lj gh 32 32 9 [] Oo dz))&&(a5 gg mm lj gh ie 0x8218a2 9 [] Op dy))&&(a5 gg mm lj gh 32 33 9 [fp] Oq ey)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 gg mm lj gh 32 32 9 [fu,fp] Os ej)&&(a5 mg 8799649828 39194722312 jj 32 32 8 [] Ot et))&&(a5 gg mm lj gh 32 32 9 [fu,fs,fp] Ou ez))&&(a5 gg mm lj gh jk 0x8a18e4924 9 [fu,fx,fs,fp] Ov dx))&&((((a5 gg mm lj gh 32 32 9 [] Ow dt)&&(a5 gq ol oi ga 32 32 9 [] Oy ei))&&(a5 gq ol oi ga 32 33 9 [63] Oz eh))&&(a5 gq ol oi ga 32 33 9 [63,4032] Pa ek)))&&((((a5 gq ol oi ga 32 31 9 [63,4032,fq] Pb ej)&&(a5 xg 323494976 331904 ab7 32 32 6 [] Pd a3))&&(a5 ix vy vt gv ie 0x8e3862 8 [] Pg dr))&&(a5 ix vy vt gv jl 0x208e2 8 [fs] Ph dy)))&&((((a5 ix vy vt gv ia 0x238e28a1 8 [fs,fp] Pi ds)&&(a5 ix vy vt gv iu 0x8618a38a28a2 8 [fw,fs,fp] Pj a3))&&(a5 od af6 539200000 gz jl 0x228a1 6 [] Pk du))&&(a5 ac5 af5 539466240 ga jk 0x8228638a3 7 [] Pm a3)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 xn 8602518560 51541936664 ny 0 0 8 [] Pn ee)&&(a5 iw tm sp fz 32 32 10 [fs] Po ed))&&(a5 gj nv nt gh 0 0 8 [] Pp (B 2559)))&&(a5 gj nv nt gh it 0x238648638e3 8 [fs] Pq eg))&&((((a5 gj nv nt gh 0 0 8 [gc,fs] Pr fm)&&(a5 gj nv nt gh 32 32 8 [gc,fw,fs] Ps ew))&&(a5 7604061 4195652 3408409 gz 32 32 5 [] Pt a3))&&(a5 tx 9039257600 54226288640 gh ia 0x248e18a2 8 [] Pv dy)))&&((((a5 iw tm sp fz 32 34 10 [fw,fs,fp] Py eg)&&(a5 16510848 13133056 3377792 lr 32 32 10 [] Qd ed))&&(a5 gu ml md fv 32 33 12 [fu,fp] Qe ed))&&(a5 gu ml md fv 32 32 12 [fw,fu,fp] Qf ee)))&&((((a5 gu ml md fv 32 32 12 [fw,fu,fs,fp] Qg eg)&&(a5 gi ma lz fz 32 32 10 [] Qi ea))&&(a5 gi ma lz fz 32 32 10 [fu] Qj er))&&(a5 gi ma lz fz 32 32 10 [fu,fp] Qk ed)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 gi ma lz fz 32 32 10 [fw,fu,fp] Ql ee)&&(a5 gi ma lz fz 32 33 10 [fw,fu,fs,fp] Qm eg))&&(a5 jb tj sn fz 2080 2145 10 [] Qo dy))&&(a5 jb tj sn fz 32 33 10 [fp] Qp ef))&&((((a5 jb tj sn fz 32 34 10 [fu,fp] Qq ee)&&(a5 jb tj sn fz 32 31 10 [fu,fs,fp] Qr eg))&&(a5 gr nf mv ga jl 0x238e1 8 [] Qs dr))&&(a5 gr nf mv ga 32 32 8 [fs] Qt dv)))&&((((a5 gr nf mv ga 32 33 8 [fx,fs] Qu dy)&&(a5 gr nf mv ga 0 0 8 [fx,fs,fp] Qv dt))&&(a5 gr nf mv ga 32 34 8 [fq,fx,fs,fp] Qw dx))&&(a5 gr nf mv ga 32 32 8 [ft,fq,fx,fs,fp] Qx ea)))&&((((a5 gr nf mv ga ia 0x238a28a2 8 [ft,fq,fu,fx,fs,fp] Qy a3)&&(a5 ik ti sk gf 32 33 10 [] Ra dy))&&(a5 lh aa1 xu gf 32 32 10 [] Rb dw))&&(a5 ik ti sk gf 32 34 10 [fu,fp] Rc ee)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 ik ti sk gf 32 32 10 [fu,fs,fp] Re ed)&&(a5 lx af4 ae5 gh ia 0x238e2962 10 [] Rh fc))&&(a5 ko 8749318144 35972710400 lw 0 0 7 [] Ri ex))&&(a5 gq ol oi ga jl wf 10 [] Rj ep))&&((((a5 lx af4 ae5 gh jk 0x8a28a28a2 9 [] Rk dy)&&(a5 ac4 449323042 ae7 ga jl 0x208a2 8 [] Rm ds))&&(a5 yv 9047647296 nn gf iu 0x8628a28a48a3 10 [] Rn dt))&&(a5 ic tn sr lr 32 32 9 [] Ro ex)))&&((((a5 ic tn sr lr 32 32 9 [fp] Rp ez)&&(a5 ic tn sr lr 32 32 9 [fx,fp] Rq ej))&&(a5 jd tk so gf 32 32 11 [] Rt ep))&&(a5 jd tk so gf 32 33 11 [fp] Ru fj)))&&((((a5 jd tk so gf 32 32 11 [fu,fp] Rv ei)&&(a5 jd tk so gf 32 32 11 [fu,fs,fp] Rw et))&&(a5 gq ol oi ga 32 32 9 [fp] Rx ey))&&(a5 gq ol oi ga 32 32 9 [fu,fs,fp] Ry ez)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 je tp sq jc 32 33 9 [] Sb ei)&&(a5 je tp sq jc 32 33 9 [63] Sc en))&&(a5 je tp sq jc 32 33 9 [63,fr] Sd ee))&&(a5 je tp sq jc 32 33 9 [63,gc,fr] Se eh))&&((((a5 gm mo lk fv 2080 2081 11 [] Sh dt)&&(a5 gm mo lk fv 2080 2145 11 [fq] Si dx))&&(a5 gm mo lk fv 2080 2209 11 [ft,fq] Sj eb))&&(a5 gm mo lk fv 32 32 11 [63,ft,fq] Sl ec)))&&((((a5 ng aa2 xw ga jk 0x8e18a2921 9 [] Sm dy)&&(a5 gm mo lk fv 32 33 11 [63,4032,ft,fq] Sn dy))&&(a5 gm mo lk fv 32 34 11 [63,4032,ft,fq,fp] So dv))&&(a5 gm mo lk fv 32 32 11 [63,4032,ft,fq,fx,fp] Sp dw)))&&((((a5 gm mo lk fv 32 32 11 [63,4032,ft,fq,gp,fx,fp] Sq ds)&&(a5 gm mo lk fv 32 33 11 [63,4032,ft,fq,gp,fw,fx,fp] Sr dr))&&(a5 lh aa1 xu gf 2080 2145 10 [] Ss dz))&&(a5 gm mo lk fv 32 32 11 [63,4032,ft,fq,gp,fw,fx,fs,fp] Su dz)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 ir vz vu gv ah6 ah5 8 [] Sv a3)&&(a5 gg mm lj gh ie 0x8608a4 9 [] Sy dv))&&(a5 gg mm lj gh lu 0x239249238638e1 9 [63,fq,fr,fu,fx,fs,fp] Sz dx))&&(a5 gu ml md fv 2080 2210 11 [] Tb dz))&&((((a5 gi ma lz fz ia 0x208a2961 10 [] Tc dt)&&(a5 gi ma lz fz 32 32 10 [] Te ds))&&(a5 gi ma lz fz 32 32 10 [] Tf dr))&&(a5 gi ma lz fz 32 32 10 [4032,gc,fq,fw,fu,fs,fp] Tg dx)))&&((((a5 gu ml md fv 32 32 11 [fr] Hs a3)&&(a5 ii ph pg gb 2080 2146 11 [] Ht ea))&&(a5 ii ph pg gb 2080 2082 11 [fu] Hu dy))&&(a5 ii ph pg gb 2080 2145 11 [fu,fp] Hv dr)))&&((((a5 ii ph pg gb 32 33 11 [fu,fs,fp] Hw et)&&(a5 ii ph pg gb 32 32 11 [63,fu,fs,fp] Hx dv))&&(a5 pb af2 ae6 gf 32 33 10 [] Hy ff))&&(a5 pb af2 ae6 gf 32 32 10 [63] Hz ds)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t9:(((((a5 ii ph pg gb 32 32 11 [fu,fx,fs,fp] Ia ds)&&((a5 ww 382231846 538118288 ks 32 32 10 [] Ib eb)&&(a5 ii ph pg gb 32 32 11 [fw,fu,fx,fs,fp] Ic eb)))&&((a5 ii ph pg gb 32 32 11 [63,fw,fu,fx,fs,fp] Id a3)&&((a5 gw mu mt gk 2080 2210 11 [] Ie ec)&&(a5 gw mu mt gk 2080 2146 11 [4032] If dx))))&&((a5 gw mu mt gk 32 32 11 [4032,ft] Ig dt)&&((a5 gw mu mt gk 2080 2210 11 [4032,ft,fq] Ih ea)&&(a5 gw mu mt gk lu 0x269259628a18a2 11 [4032,ft,fq,fu] Ii ds))))&&((((a5 gw mu mt gk jx 0x9a79a58e58a18a2 11 [4032,ft,fq,fw,fu] Ij dy)&&(a5 gw mu mt gk 32 31 11 [4032,ft,fq,fw,fu,fp] Ik eo))&&(a5 gw mu mt gk 32 33 11 [4032,gc,ft,fq,fw,fu,fp] Il dw))&&(a5 gw mu mt gk 32 32 11 [4032,ft,fq,gp,fw,fu,fp] Im eb)))=AB:=by decide +kernel
lemma s0:U ah2 dx 4:=d7 (O (F (F j7))) a4 (F (F q1))
lemma s1:U mi dv 4:=Z (O (F (F (F b5)))) s0
lemma i1:U uq dv 4:=Z (N (F (F (F b5)))) s1
lemma D1:U pl dr 4:=Z (O (G (F (F b5)))) i1
lemma O4:U kz dr 4:=Z (N (G (F (F b5)))) D1
lemma H9:U mi dr 4:=Z (O (I (F (F b5)))) O4
lemma q4p:U 9814671936 dw 4:=Z (N (I (F (F b5)))) H9
lemma Fp:U nj dw 4:=Z (O (E (F (F b5)))) q4p
lemma I0:U nj ds 4:=Z (N (E (F (F b5)))) Fp
lemma Y5:U wm ds 4:=Z (O (F (G (F b5)))) I0
lemma aZ:U 13631540 dx 4:=Z (N (F (G (F b5)))) D1
lemma H0:U rn dx 4:=Z (O (G (G (F b5)))) aZ
lemma X6:U oe dt 4:=Z (N (G (G (F b5)))) H0
lemma y9:U pa du 4:=Z (O (I (G (F b5)))) X6
lemma B3:U sj du 4:=Z (N (I (G (F b5)))) y9
lemma H1:U ow du 4:=Z (O (E (G (F b5)))) B3
lemma N3:U 29120 du 4:=Z (N (E (G (F b5)))) H1
lemma X7:U mr ef 6:=d7 (N (F (F j7))) (H (b6 (O (F (I (F b5)))) N3) a4) (G (F q1))
lemma q48:U kn es 6:=Z (N (F (I (F b5)))) X7
lemma N4:c8 jr 3:=m9 (O (G (F j7))) a4 (I (F q1))
lemma H2:U s7 dr 5:=d7 (N (G (F j7))) (H (a6 3071 N4) a4) (E (F q1))
lemma Ey:c8 vl 3:=m9 (O (I (F j7))) a4 (F (G q1))
lemma bA:c8 ae3 3:=d5 (Z (O (G (I (F b5)))) (a9 Ey))
lemma X8:c8 vq 3:=d5 (Z (N (G (I (F b5)))) (a9 bA))
lemma Ez:c8 ab1 3:=d5 (Z (O (I (I (F b5)))) (a9 X8))
lemma bB:c8 79040 3:=d5 (Z (N (I (I (F b5)))) (a9 Ez))
lemma Fa:c8 1235 3:=d5 (Z (O (E (I (F b5)))) (a9 bB))
lemma q49:c8 af8 4:=m9 (N (I (F j7))) (H Fa a4) (G (G q1))
lemma q4a:c8 27262977600 4:=d5 (Z (N (E (I (F b5)))) (a9 q49))
lemma q4b:c8 834931776 4:=d5 (Z (O (F (E (F b5)))) (a9 q4a))
lemma bC:U pc dr 7:=d7 (O (E (F j7))) (H H2 (H (a6 3071 q4b) a4)) (I (G q1))
lemma Fb:U nr dr 7:=Z (N (F (E (F b5)))) bC
lemma N5:U mz ds 7:=Z (O (G (E (F b5)))) Fb
lemma H3:U ro ds 7:=Z (N (G (E (F b5)))) N5
lemma q4c:V jo es 9 []:=b8 (a8 (O (F (F b7))) (F (F (F f1)))) (H (b6 (O (I (E (F b5)))) Y5) (H q48 (H (b6 (O (I (E (F b5)))) H3) a4))) (E (G q1))
lemma bD:U jq dx 6:=d7 (N (E (F j7))) (H (a6 4087 Ez) a4) (F (I q1))
lemma bE:U jn dx 6:=Z (N (I (E (F b5)))) bD
lemma X9:U jf dx 6:=Z (O (E (E (F b5)))) bE
lemma Fc:U jf dv 6:=Z (N (E (E (F b5)))) X9
lemma Fd:U jn ea 6:=Z (O (F (F (G b5)))) Fc
lemma Y0:U kn ea 6:=Z (N (F (F (G b5)))) Fd
lemma bF:U oz ea 6:=Z (O (G (F (G b5)))) Y0
lemma q4d:U kf ef 8:=d7 (a8 (N (F (F b7))) (G (F (F f1)))) (H (b6 (O (F (I (F b5)))) y9) (H (b6 (O (F (I (F b5)))) N3) (H X7 (H (b6 (N (G (F (G b5)))) bF) a4)))) (G (I q1))
lemma bG:U kf ed 8:=Z (O (I (F (G b5)))) q4d
lemma q4e:V jo ed 9 [fq]:=b8 (a8 (O (F (F b7))) (I (F (F f1)))) (H bG a4) (I (I q1))
lemma Fe:U mf el 7:=d7 (O (F (G j7))) a4 (E (I q1))
lemma q4f:U mr el 7:=Z (N (I (F (G b5)))) Fe
lemma q4g:V jo el 9 [gc,fq]:=b8 (a8 (O (F (F b7))) (E (F (F f1)))) (H q4f a4) (F (E q1))
lemma H4:U jz dw 6:=Z (O (E (F (G b5)))) Y0
lemma H5:U kc dw 6:=Z (N (E (F (G b5)))) H4
lemma N6:U ju dr 6:=Z (O (F (G (G b5)))) H5
lemma Ff:U mf ds 6:=Z (N (F (G (G b5)))) N6
lemma Fg:U lv ds 6:=Z (O (G (G (G b5)))) Ff
lemma bH:U mr ds 6:=Z (N (G (G (G b5)))) Fg
lemma Y1:c8 pw 5:=m9 (N (F (G j7))) a4 (G (E q1))
lemma bI:c8 lm 5:=d5 (Z (O (I (G (G b5)))) (a9 Y1))
lemma H6:c8 ox 5:=d5 (Z (N (I (G (G b5)))) (a9 bI))
lemma N7:c8 pm 5:=d5 (Z (O (E (G (G b5)))) (a9 H6))
lemma v8:c8 lv 5:=m9 (O (G (G j7))) a4 (I (E q1))
lemma H7:c8 mf 5:=d5 (Z (N (E (G (G b5)))) (a9 v8))
lemma N8:c8 oy 5:=d5 (Z (O (F (I (G b5)))) (a9 H7))
lemma C8:c8 jv 5:=d5 (Z (N (F (I (G b5)))) (a9 N8))
lemma N9:c8 ln 5:=d5 (Z (O (G (I (G b5)))) (a9 C8))
lemma O0:c8 jf 5:=d5 (Z (N (G (I (G b5)))) (a9 N9))
lemma v9:c8 jn 5:=d5 (Z (O (I (I (G b5)))) (a9 O0))
lemma C9:c8 kn 5:=d5 (Z (N (I (I (G b5)))) (a9 v9))
lemma q4h:U ze dv 4:=d7 (N (G (G j7))) a4 (E (E q1))
lemma bJ:U ae1 dt 4:=Z (O (E (I (G b5)))) q4h
lemma bK:U zp dz 4:=Z (N (E (I (G b5)))) bJ
lemma Y2:U 3250 dr 4:=Z (O (F (E (G b5)))) bK
lemma O1:U wk dw 4:=Z (N (F (E (G b5)))) Y2
lemma bM:U 1835456 ds 4:=Z (O (G (E (G b5)))) O1
set_option maxHeartbeats 0 in
lemma q45:a5 jo wd vs ga it 0x248649238e2 9 [4032,gc,fq] aT ds=AB:=by decide +kernel
lemma q4i:V jo ds 9 [4032,gc,fq]:=b8 (a8 (O (F (F b7))) (F (G (F f1)))) (H bH (H (a6 3967 N7) (H (a6 3967 C9) (H Y5 (H I0 (H H3 (H bM a4))))))) q45
lemma q4j:V jo ds 9 [gc,fq]:=c6 4032 (N (G (E (G b5)))) q4g (c5 (O (I (E (G b5)))) q4i)
lemma q4k:V jo ds 9 [fq]:=c6 gc (N (I (E (G b5)))) q4e (c5 (O (E (E (G b5)))) q4j)
lemma q4l:V jo ds 9 []:=c6 fq (N (E (E (G b5)))) q4c (c5 (O (F (F (I b5)))) q4k)
lemma bN:U jo ds 9:=i5 q4l
lemma bO:U wx ds 10:=d7 (O (I (G j7))) (H bN a4) (F (F q2))
lemma Fh:U tw dt 10:=Z (N (F (F (I b5)))) bO
lemma Fi:U ow ec 4:=Z (O (G (F (I b5)))) H1
lemma B4:U kh dr 4:=Z (N (G (F (I b5)))) Fi
lemma bP:U 4719762 dr 4:=Z (O (I (F (I b5)))) B4
lemma H8:U nx dr 4:=Z (N (I (F (I b5)))) bP
lemma bQ:U 9439524 ea 4:=Z (O (E (F (I b5)))) H8
lemma Y3:U me ea 4:=Z (N (E (F (I b5)))) B3
lemma Y4:U jq ea 6:=Z (O (F (G (I b5)))) Fd
lemma q4m:U td ea 6:=Z (N (F (G (I b5)))) Y4
set_option maxHeartbeats 0 in
lemma q46:a5 wn 12600612 1247248 gz ie 0x8618e3 8 [] aV ea=AB:=by decide +kernel
lemma Fj:U wn ea 8:=d7 (N (I (G j7))) (H bQ (H Y3 (H Y4 (H q4m a4)))) q46
lemma O2:U mb ec 8:=Z (O (G (G (I b5)))) Fj
lemma Fk:U tq ec 8:=Z (N (G (G (I b5)))) O2
lemma D0:U iz dt 8:=Z (O (I (G (I b5)))) Fk
lemma Fl:U xf dt 4:=Z (N (I (G (I b5)))) X6
lemma bS:U ly dt 4:=Z (O (E (G (I b5)))) Fl
lemma bT:U ad3 dt 4:=Z (N (E (G (I b5)))) Fl
set_option maxHeartbeats 0 in
lemma q47:a5 nq af0 vr ny ia 0x24924920 9 [] aW dt=AB:=by decide +kernel
lemma Fm:U nq dt 9:=d7 (O (E (G j7))) (H D0 (H X6 (H bS (H Fl (H bT a4))))) q47
lemma q4n:U ab3 dt 10:=d7 (N (E (G j7))) (H Fm a4) (G (F q2))
lemma bU:U ac8 dt 10:=Z (O (F (I (I b5)))) q4n
lemma q4o:U zf ec 4:=d7 (O (F (I j7))) a4 (I (F q2))
lemma bV:U 145600 dw 4:=Z (N (F (I (I b5)))) q4o
lemma Fn:U ui dv 4:=Z (O (G (I (I b5)))) bV
lemma nT:U 47256174592 dv 4:=Z (N (G (I (I b5)))) Fn
lemma A9:U la du 4:=Z (O (I (I (I b5)))) nT
lemma Bn:U ah3 ea 4:=Z (N (I (I (I b5)))) A9
lemma Tj:U yo dy 4:=Z (O (E (I (I b5)))) Bn
lemma S4:U s3 ds 4:=Z (N (E (I (I b5)))) Tj
lemma Bo:U ur ds 4:=Z (O (F (E (I b5)))) S4
lemma Bp:U 45760 dw 4:=Z (N (F (E (I b5)))) Bo
lemma S5:U rg eo 7:=d7 (N (F (I j7))) (H (b6 (O (G (E (I b5)))) Bp) a4) (E (F q2))
lemma x6:U jp ee 7:=Z (N (G (E (I b5)))) S5
lemma nU:U rf fe 7:=Z (O (I (E (I b5)))) x6
lemma nV:V gy fe 9 []:=b8 (a8 (O (G (F b7))) (G (G (F f1)))) (H nU a4) (F (G q2))
lemma Bq:U kr dv 6:=d7 (O (G (I j7))) (H Fn a4) (G (G q2))
lemma S6:U kq dv 6:=Z (N (I (E (I b5)))) Bq
lemma lA:a5 km aa6 zg gz jl 0x23861 8 [] Jd dv=AB:=by decide +kernel
lemma Br:U km dv 8:=d7 (N (G (I j7))) (H Bq (H S6 (H Fn a4))) lA
lemma nW:U ni dv 8:=Z (O (E (E (I b5)))) Br
lemma Tk:U lg dv 8:=Z (N (E (E (I b5)))) nW
lemma Tl:U yf dz 8:=Z (O (F (F (E b5)))) Tk
lemma Bs:U uc dz 8:=Z (N (F (F (E b5)))) Tl
lemma Bt:U nl dx 8:=Z (O (G (F (E b5)))) Bs
lemma F0:U jr dx 4:=Z (N (G (F (E b5)))) H0
lemma nX:U la dx 4:=Z (O (I (F (E b5)))) A9
lemma nY:U zo dz 4:=d7 (O (I (I j7))) a4 (I (G q2))
lemma Tm:U zl ec 4:=Z (N (I (F (E b5)))) nY
lemma K8:U re du 4:=Z (O (E (F (E b5)))) Tm
lemma S7:U kz dx 4:=Z (N (E (F (E b5)))) K8
lemma nZ:U gr dx 9:=d7 (a8 (N (G (F b7))) (I (G (F f1)))) (H (a6 4087 Ez) (H Bt (H H0 (H F0 (H nX (H S7 (H X9 (H bE a4)))))))) (E (G q2))
lemma Tn:U ja eb 9:=Z (O (F (G (E b5)))) nZ
lemma To:U gy dx 9:=Z (N (F (G (E b5)))) Tn
lemma oA:V gy em 9 [fr]:=l4 [fr] (b6 (O (G (G (E b5)))) To)
lemma Tp:U oq ew 8:=d7 (N (I (I j7))) (H (b6 (N (G (G (E b5)))) i1) a4) (F (I q2))
lemma S8:U sy ek 8:=Z (O (I (G (E b5)))) Tp
lemma Tq:U zm es 8:=Z (N (I (G (E b5)))) S8
lemma oB:V gy es 9 [ft,fr]:=b8 (a8 (O (G (F b7))) (E (G (F f1)))) (H Tq a4) (G (I q2))
lemma Tr:U rf el 7:=Z (O (E (G (E b5)))) S5
lemma oC:V gy el 9 [ft,fq,fr]:=b8 (a8 (O (G (F b7))) (F (I (F f1)))) (H Tr a4) (I (I q2))
lemma Bu:U ut ds 4:=Z (N (E (G (E b5)))) O4
lemma S9:U ah4 dr 4:=Z (O (F (I (E b5)))) Bp
lemma Ts:U ts dw 4:=Z (N (F (I (E b5)))) S9
lemma Bv:U ts ds 4:=Z (O (G (I (E b5)))) Ts
set_option maxHeartbeats 0 in
lemma lB:a5 gy wh ue ga ie 0x924924 9 [4032,ft,fq,fr] Jj ds=AB:=by decide +kernel
lemma oD:V gy ds 9 [4032,ft,fq,fr]:=b8 (a8 (O (G (F b7))) (G (I (F f1)))) (H Bu (H S4 (H I0 (H Bv a4)))) lB
lemma oE:V gy ds 9 [ft,fq,fr]:=c6 4032 (N (G (E (G b5)))) oC (c5 (N (G (I (E b5)))) oD)
lemma oF:V gy ds 9 [ft,fr]:=c6 fq (N (E (E (G b5)))) oB (c5 (O (I (I (E b5)))) oE)
lemma oG:V gy ds 9 [fr]:=c6 ft (N (I (I (E b5)))) oA (c5 (O (E (I (E b5)))) oF)
lemma oH:V gy ds 9 []:=c6 fr (N (E (I (E b5)))) nV (c5 (O (F (E (E b5)))) oG)
lemma Tt:U gy ds 9:=i5 oH
lemma Tu:U lh ds 10:=d7 (a8 (O (I (F b7))) (I (I (F f1)))) (H Tt a4) (E (I q2))
lemma Bw:U uh dt 7:=Z (N (F (E (E b5)))) bC
lemma Bx:U ul dt 7:=Z (O (G (E (E b5)))) Bw
lemma Tv:U zi dt 7:=Z (N (G (E (E b5)))) Bx
lemma Tw:U ja ds 9:=Z (O (I (E (E b5)))) Tt
lemma oI:V lc ej 7 []:=b8 (a8 (N (I (F b7))) (E (I (F f1)))) (H (b6 (N (I (E (E b5)))) H2) (H (b6 (O (E (E (E b5)))) F0) a4)) (F (E q2))
lemma oJ:V lc ek 7 [ft]:=b8 (a8 (N (I (F b7))) (F (E (F f1)))) (H (b6 (N (E (E (E b5)))) H2) (H (a6 3055 N4) a4)) (G (E q2))
lemma oK:V lc dr 7 [ft,fq]:=b8 (a8 (N (I (F b7))) (G (E (F f1)))) (H H2 (H (a6 3071 N4) a4)) (I (E q2))
lemma oL:V lc dr 7 [ft]:=c6 fq (O (F (F (F b3)))) oJ (c5 (N (F (F (F b3)))) oK)
lemma oM:V lc dr 7 []:=c6 ft (O (G (F (F b3)))) oI (c5 (N (G (F (F b3)))) oL)
lemma By:U lc dr 7:=i5 oM
lemma Tx:U ad1 dx 7:=Z (O (I (F (F b3)))) By
lemma F1:U rp dt 7:=Z (N (I (F (F b3)))) Tx
lemma T0:U wc dt 7:=Z (O (E (F (F b3)))) F1
abbrev Is:=l8 d0 jm Jo es
abbrev kP:=w9 d0 jm kx fy jx
abbrev nL:CZ g8:=[⟨0,BT 0xa669a49649a38e3 (f8 Is),Is⟩]
lemma lC:nL.all (kP 14)=AB:=by decide +kernel
lemma oN:V d0 es 14 es:=y0 (a8 (O (E (F b7))) (I (E (F f1)))) (H (b6 (N (E (F (F b3)))) Fh) (H (b6 (N (E (F (F b3)))) bU) (H (b6 (O (I (E (F b5)))) Tu) (H (b6 (N (E (F (F b3)))) Tv) (H (b6 (O (I (E (F b5)))) Tw) (H Tq (H (b6 (N (E (F (F b3)))) Fm) (H (b6 (N (E (F (F b3)))) T0) (H (b6 (N (E (F (F b3)))) F1) (H (b6 (O (I (E (F b5)))) I0) a4)))))))))) lC
lemma Ty:U ye et 7:=Z (O (F (G (F b3)))) Fe
lemma T1:U kc eu 7:=Z (N (F (G (F b3)))) Ty
lemma oO:V ir eu 9 []:=b8 (a8 (N (E (F b7))) (E (E (F f1)))) (H T1 a4) (E (E q2))
lemma Tz:U oy dy 6:=Z (O (G (G (F b3)))) Ff
lemma Bz:U ln dy 6:=Z (N (G (G (F b3)))) Tz
lemma Ua:U jv dy 6:=Z (O (I (G (F b3)))) Bz
lemma Ub:U jv dt 6:=Z (N (I (G (F b3)))) Ua
lemma oP:V ir ev 9 [63]:=b8 (a8 (N (E (F b7))) (F (F (G f1)))) (H (b6 (O (E (G (F b3)))) Ub) (H (b6 (N (E (G (F b3)))) H5) a4)) (O (F r3))
lemma oQ:U jz fb 7:=Z (O (F (I (F b3)))) T1
lemma oR:V ir fb 9 [63,fq]:=b8 (a8 (N (E (F b7))) (G (F (G f1)))) (H oQ a4) (O (N (F r3)))
lemma Ca:U 2275 dw 4:=Z (N (F (I (F b3)))) O1
set_option maxHeartbeats 0 in
lemma lD:a5 ir vz vu gv iu 0x8a49248e38e2 9 [63,ft,fq] Js dw=AB:=by decide +kernel
lemma oS:V ir dw 9 [63,ft,fq]:=b8 (a8 (N (E (F b7))) (I (F (G f1)))) (H H4 (H (a6 4031 H7) (H (a6 4031 C8) (H (a6 4031 N8) (H O1 (H Fp (H Ca (H H5 a4)))))))) lD
lemma oT:V ir dw 9 [63,fq]:=c6 ft (O (G (I (F b3)))) oR (c5 (N (G (I (F b3)))) oS)
lemma oU:V ir dw 9 [63]:=c6 fq (O (I (I (F b3)))) oP (c5 (N (I (I (F b3)))) oT)
lemma oV:V ir dw 9 []:=c6 63 (O (E (I (F b3)))) oO (c5 (N (E (I (F b3)))) oU)
lemma F2:U ir dw 9:=i5 oV
lemma T2:U jy dw 9:=Z (O (F (E (F b3)))) F2
lemma T3:U jy dx 9:=Z (N (F (E (F b3)))) T2
lemma Uc:U jz dx 6:=Z (O (G (E (F b3)))) H4
lemma T4:U kg ef 7:=d7 (O (E (I j7))) (H (b6 (O (F (I (F b5)))) B3) (H (b6 (N (G (F (G b5)))) Y3) (H (b6 (O (F (I (F b5)))) H1) a4))) (N (N (F r3)))
lemma F3:U kg ed 7:=Z (N (G (E (F b3)))) T4
lemma oW:U vp em 7:=Z (O (I (E (F b3)))) F3
lemma Cb:U ly dx 4:=Z (N (I (E (F b3)))) F0
lemma T5:U um ed 7:=d7 (N (E (I j7))) (H (b6 (O (E (E (F b3)))) y9) a4) (F (G r3))
lemma oX:U 783810606 em 7:=Z (N (E (E (F b3)))) T5
set_option maxHeartbeats 0 in
lemma lE:a5 nq af0 vr ny jl 0x24864 9 [] Jv em=AB:=by decide +kernel
lemma oY:U nq em 9:=d7 (O (F (E j7))) (H (b6 (O (G (G (E b5)))) Cb) (H oX (H (b6 (O (G (G (E b5)))) s0) a4))) lE
lemma oZ:U 937164855 em 9:=Z (O (F (F (G b3)))) oY
set_option maxHeartbeats 0 in
lemma lF:a5 kk vx ae9 ks jk 0x9219a3921 11 [] Jw em=AB:=by decide +kernel
lemma Ud:U kk em 11:=d7 (a8 (O (F (G b7))) (E (F (G f1)))) (H (b6 (O (G (G (E b5)))) T3) (H (b6 (O (G (G (E b5)))) Uc) (H oW (H (b6 (N (F (F (G b3)))) bM) (H oZ (H (b6 (N (F (F (G b3)))) Ff) a4)))))) lF
lemma pA:U kk ff 11:=Z (O (G (F (G b3)))) Ud
lemma pB:V d0 ff 14 ff:=i2 h9 i3 (N (G (F (G b3)))) pA
lemma pC:V d0 em 14 em:=i2 h9 i3 (O (I (F (G b3)))) Ud
lemma Cc:U me dr 4:=Z (N (I (F (G b3)))) Y3
lemma pD:U jq eh 6:=Z (O (E (F (G b3)))) X7
lemma pE:U kg eh 7:=Z (N (E (F (G b3)))) F3
lemma Ue:U 208000 dr 4:=Z (O (F (G (G b3)))) S9
set_option maxHeartbeats 0 in
lemma lG:a5 kd 13133056 1247360 gz jk 0x9218a4924 9 [] Jx eh=AB:=by decide +kernel
lemma Uf:U kd eh 9:=d7 (N (F (E j7))) (H (b6 (N (F (G (G b3)))) Cc) (H (b6 (O (G (G (G b3)))) Fi) (H (b6 (N (F (G (G b3)))) B4) (H pD (H pE (H (b6 (N (F (G (G b3)))) Ue) a4)))))) lG
lemma Cd:U kd ed 9:=Z (N (G (G (G b3)))) Uf
lemma pF:V d0 ed 14 ed:=i2 h9 i3 (O (I (G (G b3)))) Cd
lemma Ug:U jt dz 6:=Z (N (I (G (G b3)))) Bq
lemma Ce:U lm dz 6:=Z (O (E (G (G b3)))) Ug
lemma pG:U 15036056462 dz 8:=Z (N (E (G (G b3)))) Bs
lemma Uh:U ji dz 8:=Z (O (F (I (G b3)))) Br
lemma pH:V ji fl 8 []:=l4 [] (b6 (N (F (I (G b3)))) Uh)
lemma T6:U jp eg 7:=Z (O (G (I (G b3)))) x6
lemma pI:V ji eg 8 [fr]:=b8 (a8 (N (F (G b7))) (F (G (G f1)))) (H T6 a4) (G (G r3))
lemma pJ:U jp fh 7:=Z (N (G (I (G b3)))) T6
lemma pK:V ji fh 8 [gc,fr]:=b8 (a8 (N (F (G b7))) (G (G (G f1)))) (H pJ a4) (I (G r3))
set_option maxHeartbeats 0 in
lemma lH:a5 ji aa5 zh gz 32 33 8 [4032,gc,fr] Ka dv=AB:=by decide +kernel
lemma pL:V ji dv 8 [4032,gc,fr]:=b8 (a8 (N (F (G b7))) (I (G (G f1)))) (H S6 a4) lH
lemma pM:V ji dv 8 [gc,fr]:=c6 4032 (O (I (I (G b3)))) pK (c5 (N (I (I (G b3)))) pL)
lemma pN:V ji dv 8 [fr]:=c6 gc (O (E (I (G b3)))) pI (c5 (N (E (I (G b3)))) pM)
lemma pO:V ji dv 8 []:=c6 fr (O (F (E (G b3)))) pH (c5 (O (F (E (E b5)))) pN)
lemma Ui:U ji dv 8:=i5 pO
lemma pP:U 30072227584 dv 8:=Z (N (F (E (G b3)))) Ui
lemma Uj:U rb dz 8:=Z (O (G (E (G b3)))) pP
lemma Cf:U uf dz 8:=Z (N (G (E (G b3)))) Uj
lemma K9:U ky dz 8:=Z (O (I (E (G b3)))) Cf
lemma pQ:U ov dv 6:=Z (N (I (E (G b3)))) S6
lemma pR:U ll dv 6:=Z (O (E (E (G b3)))) S6
lemma F4:U ox dw 6:=Z (N (E (E (G b3)))) pR
lemma T7:U ss dv 6:=Z (O (F (F (I b3)))) F4
lemma pS:U 15032386446 dv 6:=Z (N (F (F (I b3)))) T7
lemma pT:U lm dv 6:=Z (O (G (F (I b3)))) T7
lemma pU:U pv dv 9:=d7 (O (G (E j7))) (H pQ (H pS (H pT (H T7 a4)))) (E (G r3))
lemma pV:U pv dz 9:=Z (N (G (F (I b3)))) pU
set_option maxHeartbeats 0 in
lemma lI:a5 oj 8598872358 40805501576 fz it 0x218a28a49a2 11 [] Kc dz=AB:=by decide +kernel
lemma L1:U oj dz 11:=d7 (N (G (E j7))) (H Tl (H bK (H Ce (H Bs (H pG (H K9 (H pV a4))))))) lI
lemma pW:V d0 fe 14 fe:=i2 h9 i3 (O (I (F (I b3)))) (b6 (N (I (F (I b3)))) L1)
lemma pX:U rd el 7:=Z (O (E (F (I b3)))) x6
lemma Uk:U mh el 10:=d7 (O (I (E j7))) (H pX (H Tr (H Fe a4))) (F (I r3))
lemma pY:V d0 el 14 el:=i2 h9 i3 (N (E (F (I b3)))) Uk
lemma pZ:V iq fe 10 []:=b8 (a8 (O (G (G b7))) (E (G (G f1)))) (H (b6 (N (I (F (I b3)))) K9) a4) (G (I r3))
lemma Cg:U uo dt 7:=Z (O (F (G (I b3)))) Bx
lemma T8:U sv dt 7:=Z (N (F (G (I b3)))) Cg
lemma Ul:U yr dt 7:=Z (O (G (G (I b3)))) T8
lemma Um:U jf ek 6:=Z (N (G (G (I b3)))) X7
lemma Ch:U sf ek 9:=d7 (N (I (E j7))) (H (b6 (N (E (E (E b5)))) H9) (H (b6 (O (I (G (I b3)))) Ul) (H Um (H (b6 (N (E (E (E b5)))) Fb) a4)))) (I (I r3))
lemma Un:U xi fk 9:=Z (N (I (G (I b3)))) Ch
lemma qA:U 62174531136 ek 9:=Z (O (E (G (I b3)))) Un
lemma qB:U 50176122880 es 9:=Z (N (E (G (I b3)))) qA
lemma qC:V iq es 10 [fr]:=b8 (a8 (O (G (G b7))) (F (I (G f1)))) (H qB a4) (E (I r3))
lemma C3:c8 ll 5:=d5 (Z (O (F (I (I b3)))) (a9 bI))
lemma x0:c8 jt 5:=d5 (Z (N (F (I (I b3)))) (a9 C3))
lemma Uo:c8 yz 5:=d5 (Z (O (G (I (I b3)))) (a9 x0))
lemma F5:c8 og 5:=d5 (Z (N (G (I (I b3)))) (a9 Uo))
lemma qD:c8 60144225792 5:=d5 (Z (O (I (I (I b3)))) (a9 F5))
lemma F6:c8 kr 5:=d5 (Z (N (I (I (I b3)))) (a9 qD))
lemma F7:c8 kq 5:=d5 (Z (O (E (I (I b3)))) (a9 F6))
lemma Up:U km dr 7:=d7 (O (E (E j7))) (H (a6 3071 F7) (H (a6 3071 F6) a4)) (F (E r3))
lemma qE:U ni dr 7:=Z (N (E (I (I b3)))) Up
lemma Uq:U lg dy 7:=Z (O (F (E (I b3)))) qE
lemma Ci:U ug ds 7:=Z (N (F (E (I b3)))) Uq
lemma T9:U ky ds 7:=Z (O (G (E (I b3)))) Ci
lemma Cj:U uu du 4:=Z (N (G (E (I b3)))) K8
lemma Ur:U ow dr 4:=Z (O (I (E (I b3)))) Cj
lemma Us:U ow ds 4:=Z (N (I (E (I b3)))) Ur
lemma Ut:U 5768576 ds 4:=Z (O (E (E (I b3)))) Us
lemma Uu:U tr ds 4:=Z (N (E (E (I b3)))) Ut
lemma Ck:U tr dw 4:=Z (O (F (F (E b3)))) Uu
lemma F8:U jr dv 4:=Z (N (F (F (E b3)))) Ck
lemma Uv:U oe ea 4:=Z (O (G (F (E b3)))) F8
lemma qF:U 613416996 dt 4:=Z (N (G (F (E b3)))) Uv
lemma Uw:U 9584676 du 4:=Z (O (I (F (E b3)))) qF
lemma F9:U me du 4:=Z (N (I (F (E b3)))) Uw
lemma Ux:U ag9 ef 7:=d7 (N (E (E j7))) (H (b6 (O (F (I (F b5)))) F9) (H (b6 (N (G (F (G b5)))) Bn) a4)) (G (E r3))
lemma Uy:U yi ed 7:=Z (O (E (F (E b3)))) Ux
lemma qG:V iq ed 10 [fq,fr]:=b8 (a8 (O (G (G b7))) (G (I (G f1)))) (H (b6 (N (E (F (E b3)))) H3) (H (a6 3963 C3) (H (b6 (N (E (F (E b3)))) N5) (H (b6 (N (E (F (E b3)))) T9) (H (b6 (O (E (E (F b3)))) Cj) (H Uy (H (b6 (N (E (F (E b3)))) Bo) a4))))))) (I (E r3))
lemma qH:V iq fm 10 [gc,fq,fr]:=b8 (a8 (O (G (G b7))) (I (I (G f1)))) a4 (E (E r3))
lemma Uz:U ad5 ea 5:=Z (O (F (G (E b3)))) H2
lemma Cl:U xe ds 5:=Z (N (F (G (E b3)))) Uz
lemma Cm:U xd ds 5:=Z (O (G (G (E b3)))) Cl
lemma qI:U ad7 ds 8:=d7 (O (F (F j8))) (H (a6 3967 N7) (H I0 (H Y5 a4))) (F (F q3))
lemma Va:U yg ds 8:=Z (N (G (G (E b3)))) qI
lemma qJ:V iq em 10 [gc,fq,fr,fx]:=b8 (a8 (O (G (G b7))) (E (I (G f1)))) (H (b6 (N (F (F (G b3)))) H3) (H (b6 (N (F (F (G b3)))) Cm) (H (b6 (N (F (F (G b3)))) S4) (H (b6 (N (F (F (G b3)))) T9) (H (b6 (N (F (F (G b3)))) Bu) (H (b6 (N (F (F (G b3)))) N5) (H (b6 (N (F (F (G b3)))) Va) a4))))))) (G (F q3))
set_option maxHeartbeats 0 in
lemma lJ:a5 iq ru py fz iu 0x862962965922 10 [gc,ft,fq,fr,fx] Kn ds=AB:=by decide +kernel
lemma qK:V iq ds 10 [gc,ft,fq,fr,fx]:=b8 (a8 (O (G (G b7))) (F (E (G f1)))) (H H3 (H Cm (H Bo (H S4 (H T9 (H Bu (H N5 (H Va a4)))))))) lJ
lemma qL:V iq ds 10 [gc,fq,fr,fx]:=c6 ft (N (I (I (E b5)))) qJ (c5 (O (I (G (E b3)))) qK)
lemma qM:V iq ds 10 [gc,fq,fr]:=c6 fx (N (I (G (E b3)))) qH (c5 (O (E (G (E b3)))) qL)
lemma qN:V iq ds 10 [fq,fr]:=c6 gc (N (I (E (G b5)))) qG (c5 (N (E (G (E b3)))) qM)
lemma qO:V iq ds 10 [fr]:=c6 fq (N (E (E (G b5)))) qC (c5 (O (F (I (E b3)))) qN)
lemma qP:V iq ds 10 []:=c6 fr (N (E (I (E b5)))) pZ (c5 (O (F (E (E b5)))) qO)
lemma Vb:U iq ds 10:=i5 qP
lemma Vc:U lg dz 8:=Z (N (F (I (E b3)))) Cf
lemma qQ:V gn dz 11 []:=b8 (a8 (N (G (G b7))) (G (E (G f1)))) (H Vc (H Uh a4)) (I (F q3))
lemma Vd:U jp en 7:=Z (O (G (I (E b3)))) x6
lemma qR:V gl en 9 []:=b8 (a8 (O (I (G b7))) (I (E (G f1)))) (H Vd a4) (E (F q3))
lemma Ve:U ku ef 8:=d7 (a8 (N (I (G b7))) (E (E (G f1)))) (H T4 a4) (F (G q3))
lemma qS:U ku ej 8:=Z (N (G (I (E b3)))) Ve
lemma qT:V gl ej 9 [fr]:=b8 (a8 (O (I (G b7))) (F (F (I f1)))) (H qS a4) (G (G q3))
lemma qU:U 23628178816 eh 8:=Z (O (I (I (E b3)))) Ve
lemma qV:V gl eh 9 [ft,fr]:=b8 (a8 (O (I (G b7))) (G (F (I f1)))) (H qU a4) (I (G q3))
lemma qW:V gl ee 9 [4032,ft,fr]:=b8 (a8 (O (I (G b7))) (I (F (I f1)))) (H x6 a4) (E (G q3))
lemma Cn:c8 ov 5:=d5 (Z (N (I (I (E b3)))) (a9 F7))
lemma Vf:c8 zk 5:=d5 (Z (O (E (I (E b3)))) (a9 Cn))
lemma U0:c8 sw 5:=d5 (Z (N (E (I (E b3)))) (a9 Vf))
lemma Vg:U yp dr 7:=Z (O (F (E (E b3)))) Up
set_option maxHeartbeats 0 in
lemma lK:a5 gl pe ou ga jk 0x8649248e3 9 [4032,gc,ft,fr] Ku dr=AB:=by decide +kernel
lemma qX:V gl dr 9 [4032,gc,ft,fr]:=b8 (a8 (O (I (G b7))) (E (F (I f1)))) (H (a6 3071 x0) (H (a6 3071 U0) (H S9 (H B4 (H Cc (H Vg a4)))))) lK
lemma qY:V gl dr 9 [4032,ft,fr]:=c6 gc (N (F (E (E b3)))) qW (c5 (O (G (E (E b3)))) qX)
lemma qZ:V gl dr 9 [ft,fr]:=c6 4032 (N (G (E (E b3)))) qV (c5 (O (I (E (E b3)))) qY)
lemma rA:V gl dr 9 [fr]:=c6 ft (O (G (F (F b3)))) qT (c5 (O (E (I (E b5)))) qZ)
lemma rB:V gl dr 9 []:=c6 fr (N (I (E (E b3)))) qR (c5 (O (F (E (E b5)))) rA)
lemma Vh:U gl dr 9:=i5 rB
lemma Vi:U kp dr 9:=Z (O (E (E (E b3)))) Vh
lemma L2:U jh dr 9:=Z (N (E (E (E b3)))) Vi
lemma rC:U po dr 10:=d7 (N (F (F j8))) (H L2 a4) (F (I q3))
lemma rD:U lf eb 10:=Z (O (F (F (F b9)))) rC
lemma Co:U jh dy 9:=Z (N (F (F (F b9)))) L2
lemma Cp:U jh eb 9:=Z (O (G (F (F b9)))) Co
lemma Cq:U gl du 9:=Z (N (G (F (F b9)))) Cp
lemma rE:U kp eb 9:=Z (O (I (F (F b9)))) Cq
lemma rF:V gn eb 11 [fr]:=b8 (a8 (N (G (G b7))) (F (G (I f1)))) (H rD (H rE a4)) (G (I q3))
lemma Vj:U kd dx 8:=Z (N (I (F (F b9)))) O2
lemma Cr:U gl dx 9:=Z (O (E (F (F b9)))) Cq
lemma rG:V gn dx 11 [63,fr]:=b8 (a8 (N (G (G b7))) (G (G (I f1)))) (H Vj (H Cr a4)) (I (I q3))
lemma Vk:U gl ec 9:=Z (N (E (F (F b9)))) Cr
lemma Vl:U jh ec 9:=Z (O (F (G (F b9)))) Cp
lemma rH:V gn ec 11 [63,ft,fr]:=b8 (a8 (N (G (G b7))) (I (G (I f1)))) (H Vk (H Vl a4)) (E (I q3))
lemma U1:U rc ee 7:=Z (N (F (G (F b9)))) x6
lemma rI:V lf ee 10 []:=b8 (O (G (F j8))) (H U1 a4) (F (E q3))
lemma rJ:V lf dr 10 [gc]:=b8 (N (G (F j8))) (H L2 a4) (G (E q3))
lemma rK:V lf dr 10 []:=c6 gc (N (F (E (E b3)))) rI (c5 (O (G (G (F b9)))) rJ)
lemma rL:U lf dr 10:=i5 rK
lemma rM:U 33294125023 eb 10:=Z (N (G (G (F b9)))) rL
lemma Cs:U iy du 10:=Z (O (I (G (F b9)))) rM
lemma rN:U 66588503936 du 10:=Z (N (I (G (F b9)))) Cs
lemma rO:V gn du 11 [63,4032,ft,fr]:=b8 (a8 (N (G (G b7))) (E (G (I f1)))) (H rN a4) (I (E q3))
lemma rP:V gn dy 11 [63,4032,gc,ft,fr]:=b8 (a8 (N (G (G b7))) (F (I (I f1)))) (H Co a4) (E (E q3))
lemma rQ:U gl ds 9:=Z (O (E (G (F b9)))) Vh
lemma rR:V gn ds 11 [63,4032,gc,ft,fr,fp]:=b8 (a8 (N (G (G b7))) (G (I (I f1)))) (H rQ a4) (O (F r7))
lemma rS:V gn dr 11 [63,4032,gc,ft,fr,fw,fp]:=b8 (a8 (N (G (G b7))) (I (I (I f1)))) (H L2 a4) (O (N (F r7)))
lemma rT:V gn dv 11 [63,4032,gc,ft,fr,fw,fs,fp]:=b8 (a8 (N (G (G b7))) (E (I (I f1)))) (H Ui a4) (N (N (F r7)))
lemma rU:U kp ea 9:=Z (N (E (G (F b9)))) Vk
lemma rV:V gn ea 11 [63,4032,gc,ft,fr,fw,fx,fs,fp]:=b8 (a8 (N (G (G b7))) (F (E (I f1)))) (H rU a4) (F (G r7))
lemma Ct:c8 td 5:=d5 (Z (O (F (I (F b9)))) (a9 v9))
lemma Cu:c8 oa 5:=d5 (Z (N (F (I (F b9)))) (a9 H6))
lemma Vm:c8 zj 5:=d5 (Z (O (G (I (F b9)))) (a9 x0))
lemma G0:c8 kg 5:=m9 (O (I (F j8))) a4 (G (G r7))
lemma rW:c8 ae0 4:=m9 (N (I (F j8))) a4 (I (G r7))
lemma L3:c8 mx 4:=d5 (Z (N (G (I (F b9)))) (a9 rW))
lemma Cv:c8 tz 4:=d5 (Z (O (I (I (F b9)))) (a9 L3))
lemma rX:c8 23628088704 4:=d5 (Z (N (I (I (F b9)))) (a9 Cv))
lemma rY:c8 23622411648 4:=d5 (Z (O (E (I (F b9)))) (a9 rX))
lemma Vn:c8 xr 4:=d5 (Z (N (E (I (F b9)))) (a9 rY))
lemma Cw:c8 ah0 4:=d5 (Z (O (F (E (F b9)))) (a9 Vn))
lemma U2:c8 L0 4:=d5 (Z (N (F (E (F b9)))) (a9 Cw))
lemma L4:c8 wl 4:=d5 (Z (O (G (E (F b9)))) (a9 U2))
lemma rZ:c8 3670926 4:=d5 (Z (N (G (E (F b9)))) (a9 Cw))
lemma U3:c8 St 4:=d5 (Z (O (I (E (F b9)))) (a9 rZ))
lemma L5:c8 ku 6:=m9 (a8 (N (I (G b7))) (G (E (I f1)))) (H G0 (H L4 (H U3 (H U2 a4)))) (E (G r7))
lemma Vo:c8 gl 8:=m9 (a8 (O (I (G b7))) (I (E (I f1)))) (H Vm (H Cn (H U0 (H F7 (H x0 (H G0 (H L5 a4))))))) (O (I r7))
lemma Vp:c8 kp 8:=d5 (Z (N (I (E (F b9)))) (a9 Vo))
lemma sA:V im dz 8 []:=b8 (a8 (O (E (G b7))) (E (E (I f1)))) (H Ug a4) (O (N (I r7)))
lemma sB:V im dx 8 [fr]:=b8 (a8 (O (E (G b7))) (F (F (E f1)))) (H (a6 4087 F6) (H (a6 4087 v8) a4)) (N (N (I r7)))
lemma sC:c8 174762 3:=m9 (O (E (F j8))) a4 (F (E r7))
lemma sD:c8 14909496 3:=d5 (Z (O (E (E (F b9)))) (a9 sC))
lemma Cx:c8 ah1 3:=d5 (Z (N (E (E (F b9)))) (a9 sD))
lemma L6:c8 vm 6:=m9 (N (E (F j8))) (H v8 (H L4 (H Cx a4))) (G (E r7))
lemma C4:U kh du 4:=Z (O (F (F (G b9)))) F9
lemma sE:V im du 8 [ft,fr]:=b8 (a8 (O (E (G b7))) (G (F (E f1)))) (H (a6 4091 L6) (H (a6 4091 v8) (H (a6 4091 x0) (H C4 a4)))) (I (E r7))
lemma sF:V im ds 8 [gc,ft,fr]:=b8 (a8 (O (E (G b7))) (I (F (E f1)))) (H (a6 3967 L6) a4) (E (E r7))
lemma sG:V im ec 8 [gc,ft,fr,fw]:=b8 (a8 (O (E (G b7))) (E (F (E f1)))) (H (a6 4093 v8) a4) (F G8)
lemma sH:V im a3 8 [4032,gc,ft,fr,fw]:=b8 (a8 (O (E (G b7))) (F (G (E f1)))) (H (a9 x0) (H (a9 L6) (H (a9 F7) (H (a9 v8) (H (a9 F6) a4))))) (O (G G8))
lemma sI:V im a3 8 [gc,ft,fr,fw]:=c6 4032 (N (F (F (G b9)))) sG (c5 (O (G (F (G b9)))) sH)
lemma sJ:V im a3 8 [gc,ft,fr]:=c6 fw (N (G (F (G b9)))) sF (c5 (O (I (F (G b9)))) sI)
lemma sK:V im a3 8 [ft,fr]:=c6 gc (N (I (F (G b9)))) sE (c5 (O (E (F (G b9)))) sJ)
lemma sL:V im a3 8 [fr]:=c6 ft (N (E (F (G b9)))) sB (c5 (O (E (I (E b5)))) sK)
lemma sM:V im a3 8 []:=c6 fr (O (F (G (G b9)))) sA (c5 (O (F (E (E b5)))) sL)
lemma U4:c8 im 8:=d5 (i5 sM)
lemma Cy:c8 uj 8:=d5 (Z (N (F (G (G b9)))) (a9 U4))
lemma Vq:c8 xy 8:=d5 (Z (O (G (G (G b9)))) (a9 Cy))
lemma Vr:c8 xj 8:=d5 (Z (N (G (G (G b9)))) (a9 Vq))
lemma U5:c8 sh 8:=d5 (Z (O (I (G (G b9)))) (a9 Vr))
lemma x7:c8 jq 5:=d5 (Z (N (I (G (G b9)))) (a9 v9))
lemma L7:c8 oz 5:=d5 (Z (O (E (G (G b9)))) (a9 x7))
lemma C5:c8 kv 5:=d5 (Z (N (E (G (G b9)))) (a9 F5))
lemma B0:c8 ko 5:=d5 (Z (O (F (I (G b9)))) (a9 C5))
lemma U6:c8 vo 5:=d5 (Z (N (F (I (G b9)))) (a9 B0))
lemma v6:c8 jw 5:=d5 (Z (O (G (I (G b9)))) (a9 U6))
lemma U7:c8 ms 5:=d5 (Z (N (G (I (G b9)))) (a9 v6))
lemma Vs:c8 nr 6:=m9 (O (F (G j8))) (H U7 a4) (N (G G8))
lemma Vt:c8 pc 6:=d5 (Z (O (I (I (G b9)))) (a9 Vs))
lemma Cz:c8 mz 6:=d5 (Z (N (I (I (G b9)))) (a9 Vt))
lemma Vu:c8 224694 6:=d5 (Z (O (E (I (G b9)))) (a9 Cz))
lemma Vv:c8 rz 6:=d5 (Z (N (E (I (G b9)))) (a9 Vu))
lemma Da:c8 vp 5:=d5 (Z (O (F (E (G b9)))) (a9 G0))
lemma lL:a5 ry 13133094 1247376 gv it 0x218a18a28a2 8 [] Lu a3=AB:=by decide +kernel
lemma G1:c8 ry 8:=m9 (N (F (G j8))) (H Ct (H L7 (H x7 (H G0 (H Vv (H Da (H Vu a4))))))) lL
set_option maxHeartbeats 0 in
lemma lM:a5 gn mq li gb mj 0x8a29659658a28a2965 11 [63,4032,gc,ft,fr,fw,fu,fx,fs,fp] Lv a3=AB:=by decide +kernel
lemma sN:V gn a3 11 [63,4032,gc,ft,fr,fw,fu,fx,fs,fp]:=b8 (a8 (N (G (G b7))) (G (G (E f1)))) (H (a9 Ct) (H (a9 Cu) (H (a9 Vo) (H (a9 Vp) (H (a9 U5) (H (a9 Vr) (H (a9 G0) (H (a9 x0) (H (a9 x7) (H (a9 L7) (H (a9 Vq) (H (a9 G1) a4)))))))))))) lM
lemma sO:V gn a3 11 [63,4032,gc,ft,fr,fw,fx,fs,fp]:=c6 fu (N (F (E (G b9)))) rV (c5 (O (G (E (G b9)))) sN)
lemma sP:V gn a3 11 [63,4032,gc,ft,fr,fw,fs,fp]:=c6 fx (N (G (E (G b9)))) rT (c5 (O (I (E (G b9)))) sO)
lemma sQ:V gn a3 11 [63,4032,gc,ft,fr,fw,fp]:=c6 fs (N (I (E (G b9)))) rS (c5 (O (E (E (G b9)))) sP)
lemma sR:V gn a3 11 [63,4032,gc,ft,fr,fp]:=c6 fw (N (G (F (G b9)))) rR (c5 (N (E (E (G b9)))) sQ)
lemma sS:V gn a3 11 [63,4032,gc,ft,fr]:=c6 fp (O (F (F (I b9)))) rP (c5 (N (F (F (I b9)))) sR)
lemma sT:V gn a3 11 [63,4032,ft,fr]:=c6 gc (N (I (F (G b9)))) rO (c5 (O (G (F (I b9)))) sS)
lemma sU:V gn a3 11 [63,ft,fr]:=c6 4032 (N (F (F (G b9)))) rH (c5 (N (G (F (I b9)))) sT)
lemma sV:V gn a3 11 [63,fr]:=c6 ft (N (E (F (G b9)))) rG (c5 (O (I (F (I b9)))) sU)
lemma sW:V gn a3 11 [fr]:=c6 63 (N (I (F (I b9)))) rF (c5 (O (E (F (I b9)))) sV)
lemma sX:V gn a3 11 []:=c6 fr (O (F (G (G b9)))) qQ (c5 (O (F (E (E b5)))) sW)
lemma Vw:c8 gn 11:=d5 (i5 sX)
lemma G2:U kh ds 4:=Z (N (E (F (I b9)))) B4
lemma U8:U mb ds 8:=d7 (O (G (G j8))) (H Fg (H Uu (H G2 (H Us (H Ut (H bH a4)))))) (I G8)
lemma Vx:c8 mr 5:=d5 (Z (O (F (G (I b9)))) (a9 v8))
lemma Db:c8 ag8 5:=d5 (Z (N (F (G (I b9)))) (a9 U6))
lemma G3:c8 kf 7:=m9 (a8 (N (F (F b7))) (I (G (E f1)))) (H L7 (H Vx (H Db (H N7 a4)))) (O (E G8))
lemma U9:c8 mh 8:=d5 (Z (O (G (G (I b9)))) (a9 U4))
lemma Dc:U os ds 4:=Z (N (G (G (I b9)))) Y5
lemma V0:U lq ds 4:=Z (O (I (G (I b9)))) Dc
lemma G4:U rl ds 7:=Z (N (I (G (I b9)))) By
set_option maxHeartbeats 0 in
lemma lN:a5 gj nv nt gh ie 0x861924 9 [] Ly es=AB:=by decide +kernel
lemma sY:V gj es 9 []:=b8 (a8 (N (E (G b7))) (E (G (E f1)))) (H (b6 (O (I (E (F b5)))) V0) (H (b6 (N (E (F (F b3)))) bS) (H (b6 (N (E (F (F b3)))) F1) (H (b6 (O (I (E (F b5)))) G4) a4)))) lN
set_option maxHeartbeats 0 in
lemma lO:a5 gj nv nt gh ie 0x924861 9 [fq] Lz em=AB:=by decide +kernel
lemma sZ:V gj em 9 [fq]:=b8 (a8 (N (E (G b7))) (F (I (E f1)))) (H (b6 (O (G (G (E b5)))) Tx) (H (b6 (N (F (F (G b3)))) G4) (H (b6 (N (F (F (G b3)))) G2) (H (b6 (O (G (G (E b5)))) Cb) a4)))) lO
lemma tA:U sc ee 5:=d7 (N (G (G j8))) a4 (N (E G8))
lemma tB:U 835129344 ee 5:=Z (O (E (G (I b9)))) tA
lemma Dd:U mx ee 5:=Z (N (E (G (I b9)))) tB
lemma tC:U 715655808 el 5:=Z (O (F (I (I b9)))) Dd
set_option maxHeartbeats 0 in
lemma lP:a5 gj nv nt gh jl 0x23924 9 [ft,fq] Mb el=AB:=by decide +kernel
lemma tD:V gj el 9 [ft,fq]:=b8 (a8 (N (E (G b7))) (G (I (E f1)))) (H (b6 (N (F (I (I b9)))) G2) (H (b6 (N (F (I (I b9)))) V0) (H tC a4))) lP
lemma C6:U lq du 4:=Z (O (G (I (I b9)))) C4
lemma Vy:U oc ed 7:=Z (N (G (I (I b9)))) Uy
lemma tE:U tc ed 7:=Z (O (I (I (I b9)))) Vy
lemma tF:V gj ed 9 [4032,ft,fq]:=b8 (a8 (N (E (G b7))) (I (I (E f1)))) (H (b6 (N (E (F (E b3)))) G4) (H (b6 (O (E (E (F b3)))) C6) (H (b6 (N (E (F (E b3)))) G2) (H tE (H Vy a4))))) (F C7)
set_option maxHeartbeats 0 in
lemma lQ:a5 gj nv nt gh ie 0x8e1924 9 [4032,gc,ft,fq] Md ds=AB:=by decide +kernel
lemma tG:V gj ds 9 [4032,gc,ft,fq]:=b8 (a8 (N (E (G b7))) (E (I (E f1)))) (H V0 (H G2 (H G4 (H Cm a4)))) lQ
lemma tH:V gj ds 9 [4032,ft,fq]:=c6 gc (N (I (E (G b5)))) tF (c5 (N (I (I (I b9)))) tG)
lemma tI:V gj ds 9 [ft,fq]:=c6 4032 (N (G (E (G b5)))) tD (c5 (O (E (I (I b9)))) tH)
lemma tJ:V gj ds 9 [fq]:=c6 ft (N (I (I (E b5)))) sZ (c5 (N (E (I (I b9)))) tI)
lemma tK:V gj ds 9 []:=c6 fq (N (E (E (G b5)))) sY (c5 (O (F (F (I b5)))) tJ)
lemma B1:U gj ds 9:=i5 tK
lemma V1:U vk ds 5:=Z (O (F (E (I b9)))) Cl
abbrev It:=l8 d0 jm Me ds
abbrev kQ:=w9 d0 jm kx fy ld
abbrev nM:CZ g8:=[⟨0,BT af9 (f8 It),It⟩]
set_option maxHeartbeats 0 in
lemma lR:nM.all (kQ 14)=AB:=by decide +kernel
lemma tL:V d0 ds 14 ds:=y0 (a8 (O (E (F b7))) (F (E (E f1)))) (H bO (H Vb (H (a6 3967 Vw) (H U8 (H (a6 3967 G3) (H T9 (H (a6 3967 U9) (H B1 (H Fg (H Ci (H H3 (H Tw (H Bv (H V1 a4)))))))))))))) lR
lemma L8:U kt dt 8:=Z (N (F (E (I b9)))) D0
lemma Vz:U pd ed 7:=Z (O (G (E (I b9)))) T5
set_option maxHeartbeats 0 in
lemma lS:a5 ac9 382230566 538116112 jc ia 0x24923861 9 [] Mf ed=AB:=by decide +kernel
lemma tM:U ac9 ed 9:=d7 (O (I (G j8))) (H T5 (H Vz (H (b6 (N (E (F (E b3)))) V1) (H (b6 (O (E (E (F b3)))) B3) (H (b6 (O (E (E (F b3)))) y9) a4))))) lS
lemma tN:U 391906775 ev 9:=Z (N (G (E (I b9)))) tM
lemma Wa:U kk ev 11:=d7 (a8 (O (F (G b7))) (G (E (E f1)))) (H (b6 (N (E (G (F b3)))) F2) (H (b6 (N (E (G (F b3)))) H5) (H (b6 (N (E (G (F b3)))) H4) (H (b6 (O (E (G (F b3)))) Ub) (H (b6 (O (E (G (F b3)))) L8) (H tN (H (b6 (N (E (G (F b3)))) T2) a4))))))) (O (G C7))
lemma tO:V d0 ev 14 ev:=i2 h9 i3 (O (I (E (I b9)))) Wa
lemma Wb:U ju ei 7:=Z (N (I (E (I b9)))) T1
lemma Wc:U oh ei 7:=Z (O (E (E (I b9)))) x6
lemma Wd:U rd ei 7:=Z (N (E (E (I b9)))) x6
lemma We:U ib ei 10:=d7 (a8 (O (F (I b7))) (I (E (E f1)))) (H Wb (H Wc (H Wd a4))) (N (G C7))
lemma De:U ja eu 10:=Z (O (F (F (E b9)))) We
lemma tP:V d0 eu 14 eu:=i2 h9 i3 (N (F (F (E b9)))) De
lemma Wf:U gy fb 10:=Z (O (G (F (E b9)))) De
lemma tQ:V d0 fb 14 fb:=i2 h9 i3 (N (G (F (E b9)))) Wf
lemma Df:U pm dw 6:=Z (O (I (F (E b9)))) F4
lemma Wg:U kf eo 8:=d7 (a8 (N (F (F b7))) (E (E (E f1)))) (H (b6 (O (G (E (I b5)))) bV) (H (b6 (O (G (E (I b5)))) Df) (H (a6 4027 Db) (H (b6 (N (I (F (E b9)))) N3) a4)))) (O (I C7))
lemma L9:c8 s9 5:=d5 (Z (O (E (F (E b9)))) (a9 N9))
lemma Wh:U ad4 dw 4:=Z (N (E (F (E b9)))) F8
lemma V2:U vg dr 4:=Z (O (F (G (E b9)))) Wh
lemma Wi:U ae2 dw 4:=Z (N (F (G (E b9)))) V2
lemma Wj:U ad6 dv 4:=Z (O (G (G (E b9)))) Wi
lemma Dg:U iz dv 7:=d7 (N (I (G j8))) (H F8 (H (a6 3583 N9) (H (a6 3583 L9) (H Wj a4)))) (N (I C7))
lemma Wk:U kt dw 7:=Z (N (G (G (E b9)))) Dg
lemma Wl:U tq dw 7:=Z (O (I (G (E b9)))) Wk
lemma Dh:U mb dw 7:=Z (N (I (G (E b9)))) Wl
lemma tR:c8 20406076627 6:=d5 (Z (O (E (G (E b9)))) (a9 L6))
lemma tS:c8 52626197617 6:=d5 (Z (N (E (G (E b9)))) (a9 tR))
lemma V3:c8 wo 6:=d5 (Z (O (F (I (E b9)))) (a9 tS))
lemma Di:c8 rx 6:=d5 (Z (N (F (I (E b9)))) (a9 L6))
lemma Dj:c8 aa9 6:=d5 (Z (O (G (I (E b9)))) (a9 Di))
lemma Wm:c8 15974460 6:=d5 (Z (N (G (I (E b9)))) (a9 Dj))
lemma tT:U ab5 dv 8:=d7 (O (E (G j8))) (H (a6 3583 Wm) (H Dg (H (a6 3583 v6) a4))) (O (E C7))
lemma Wn:U 14114165 du 8:=Z (O (I (I (E b9)))) tT
lemma Dk:c8 aa7 3:=d5 (Z (N (I (I (E b9)))) (a9 Cx))
lemma G5:c8 rm 3:=d5 (Z (O (E (I (E b9)))) (a9 Dk))
lemma Wo:c8 xv 3:=d5 (Z (N (E (I (E b9)))) (a9 G5))
lemma tU:c8 20406075411 3:=d5 (Z (O (F (E (E b9)))) (a9 Wo))
lemma V4:c8 wp 3:=d5 (Z (N (F (E (E b9)))) (a9 tU))
set_option maxHeartbeats 0 in
lemma lT:a5 ke ab2 465041 gh ia 0x229628e2 9 [] Ml eo=AB:=by decide +kernel
lemma tV:U ke eo 9:=d7 (a8 (N (F (I b7))) (F (F (F f2)))) (H (b6 (O (G (E (I b5)))) Df) (H (a6 4027 v8) (H (a6 4027 V3) (H (a6 4027 V4) (H (b6 (O (G (E (I b5)))) F4) a4))))) lT
set_option maxHeartbeats 0 in
lemma lU:a5 aa8 13133158 1513617 fz jx 0x8649659229239a2 11 [] Mm eo=AB:=by decide +kernel
lemma Wp:U aa8 eo 11:=d7 (N (E (G j8))) (H Wg (H (b6 (N (I (F (E b9)))) N3) (H (b6 (O (G (E (I b5)))) Dh) (H (a6 4027 V3) (H (b6 (N (I (F (E b9)))) Wn) (H (b6 (O (G (E (I b5)))) F4) (H (a6 4027 Db) (H (a6 4027 v8) (H (a6 4027 Dj) (H tV a4)))))))))) lU
lemma tW:V d0 eo 14 eo:=i2 h9 i3 (O (G (E (E b9)))) Wp
lemma Wq:U oo er 7:=Z (N (G (E (E b9)))) U1
lemma Wr:U oo eg 7:=Z (O (I (E (E b9)))) Wq
lemma Ws:U rc eg 7:=Z (N (I (E (E b9)))) Wr
lemma tX:U rx dx 7:=d7 (O (F (I j8))) (H bD a4) (N (E C7))
lemma Wt:U xq ea 7:=Z (O (E (E (E b9)))) tX
lemma Dl:U kl dv 7:=Z (N (E (E (E b9)))) Wt
set_option maxHeartbeats 0 in
lemma lV:a5 gr nf mv ga ia 0x228a5922 10 [] Mo eg=AB:=by decide +kernel
lemma Dm:U gr eg 10:=d7 (a8 (N (G (F b7))) (G (F (F f2)))) (H Ws (H (a6 3579 v6) (H (b6 (O (F (F (F c0)))) K8) (H (b6 (N (F (F (F c0)))) Dl) (H Wr a4))))) lV
lemma Wu:U ja fd 10:=Z (O (G (F (F c0)))) Dm
lemma tY:V d0 fd 14 fd:=i2 h9 i3 (N (G (F (F c0)))) Wu
lemma Dn:U ab0 ec 8:=Z (O (I (F (F c0)))) L8
lemma Wv:U kk fa 11:=d7 (a8 (O (F (G b7))) (I (F (F f2)))) (H (b6 (N (I (F (F c0)))) Fk) (H (b6 (O (E (F (F c0)))) Ca) (H (b6 (O (E (F (F c0)))) O1) (H (b6 (O (E (F (F c0)))) H4) (H (b6 (O (E (F (F c0)))) H5) (H (b6 (O (E (F (F c0)))) F2) (H (b6 (O (E (F (F c0)))) T2) (H (b6 (N (I (F (F c0)))) Dn) (H (a6 4029 N8) a4))))))))) (F (F q4))
lemma tZ:V d0 fa 14 fa:=i2 h9 i3 (N (E (F (F c0)))) Wv
lemma uA:V iv fd 13 []:=b8 (a8 (O (G (I b7))) (E (F (F f2)))) (H Wu a4) (G (F q4))
lemma uB:V iv eu 13 [fr]:=b8 (a8 (O (G (I b7))) (F (G (F f2)))) (H De a4) (I (F q4))
lemma uC:V iv ev 13 [63,fr]:=b8 (a8 (O (G (I b7))) (G (G (F f2)))) (H Wa a4) (E (F q4))
lemma uD:V iv fb 13 [63,fq,fr]:=b8 (a8 (O (G (I b7))) (I (G (F f2)))) (H Wf a4) (F (G q4))
lemma uE:U xo fa 12:=d7 (N (F (I j8))) (H Wv a4) (G (G q4))
lemma uF:V iv fa 13 [63,ft,fq,fr]:=b8 (a8 (O (G (I b7))) (E (G (F f2)))) (H uE a4) (I (G q4))
lemma uG:V ib ek 9 []:=b8 (a8 (O (F (I b7))) (F (I (F f2)))) (H S8 a4) (E (G q4))
lemma Ww:U oh en 7:=Z (O (F (G (F c0)))) S5
lemma uH:V ib en 9 [fq]:=b8 (a8 (O (F (I b7))) (G (I (F f2)))) (H Ww a4) (F (I q4))
lemma uI:V ib ei 9 [fq,fr]:=b8 (a8 (O (F (I b7))) (I (I (F f2)))) (H Wc a4) (G (I q4))
lemma uJ:U 14114112 ef 8:=d7 (O (G (I j8))) (H (b6 (N (G (F (G b5)))) Bn) (H (b6 (N (G (F (G b5)))) Y4) (H (b6 (N (G (F (G b5)))) Y3) a4))) (I (I q4))
lemma V5:U tu ef 8:=Z (N (F (G (F c0)))) uJ
lemma uK:U ve eh 8:=Z (O (G (G (F c0)))) V5
lemma uL:V ib eh 9 [63,fq,fr]:=b8 (a8 (O (F (I b7))) (E (I (F f2)))) (H uK a4) (E (I q4))
lemma M0:c8 lp 5:=d5 (Z (N (G (G (F c0)))) (a9 C5))
lemma Do:U os dr 4:=Z (O (I (G (F c0)))) Dc
set_option maxHeartbeats 0 in
lemma lW:a5 ib rt pu ga ia 0x249238a3 9 [63,4032,fq,fr] Nb dr=AB:=by decide +kernel
lemma uM:V ib dr 9 [63,4032,fq,fr]:=b8 (a8 (O (F (I b7))) (F (E (F f2)))) (H (a6 3071 M0) (H N6 (H (a6 3071 C5) (H Do (H Y2 a4))))) lW
lemma uN:V ib dr 9 [63,fq,fr]:=c6 4032 (N (G (E (E b3)))) uL (c5 (N (I (G (F c0)))) uM)
lemma uO:V ib dr 9 [fq,fr]:=c6 63 (O (E (G (F c0)))) uI (c5 (N (E (G (F c0)))) uN)
lemma uQ:V ib dr 9 [fq]:=c6 fr (N (I (E (E b3)))) uH (c5 (O (F (I (F c0)))) uO)
lemma uR:V ib dr 9 []:=c6 fq (O (F (F (F b3)))) uG (c5 (O (F (F (I b5)))) uQ)
lemma M1:U ib dr 9:=i5 uR
lemma Dp:U gy dw 9:=Z (N (F (I (F c0)))) M1
lemma Wx:c8 px 5:=d5 (Z (O (G (I (F c0)))) (a9 B0))
lemma V6:c8 nh 8:=d5 (Z (N (G (I (F c0)))) (a9 U9))
lemma Wy:c8 xz 8:=d5 (Z (O (I (I (F c0)))) (a9 V6))
lemma uS:V ke dw 8 []:=b8 (a8 (N (F (I b7))) (G (E (F f2)))) (H Df (H F4 a4)) (F (E q4))
lemma V7:U oa dr 6:=Z (N (I (I (F c0)))) F4
lemma Wz:U rz dr 7:=d7 (N (G (I j8))) (H V7 (H B4 (H H8 a4))) (G (E q4))
lemma uT:V ke dr 8 [gp]:=b8 (a8 (N (F (I b7))) (I (E (F f2)))) (H Wz a4) (I (E q4))
lemma uU:c8 2275 3:=d5 (Z (O (E (I (F c0)))) (a9 Fa))
lemma Dq:c8 sc 4:=d5 (Z (N (E (I (F c0)))) (a9 L3))
lemma uV:V ke a3 8 [gp,fs]:=b8 (a8 (N (F (I b7))) (E (E (F f2)))) (H (a9 N8) (H (a9 N7) (H (a9 H7) (H (a9 v8) (H (a9 uU) (H (a9 H6) (H (a9 Cu) (H (a9 Vv) (H (a9 V3) (H (a9 Dq) (H (a9 V4) a4))))))))))) (E (E q4))
lemma uW:V ke a3 8 [gp]:=c6 fs (N (I (E (G b9)))) uT (c5 (O (F (E (F c0)))) uV)
lemma uX:V ke a3 8 []:=c6 gp (N (F (E (F c0)))) uS (c5 (O (G (E (F c0)))) uW)
lemma G6:c8 ke 8:=d5 (i5 uX)
lemma Dr:c8 wy 8:=d5 (Z (N (G (E (F c0)))) (a9 G6))
lemma V8:c8 lx 8:=d5 (Z (O (I (E (F c0)))) (a9 Dr))
lemma M2:c8 mg 7:=d5 (Z (N (I (E (F c0)))) (a9 G3))
lemma B2:c8 js 7:=d5 (Z (O (E (E (F c0)))) (a9 M2))
lemma Xa:c8 ng 8:=m9 (O (I (I j8))) (H B2 (H C8 (H X8 (H Wx (H B0 a4))))) (O (F v7))
lemma uY:U ja dw 9:=Z (N (E (E (F c0)))) Dp
lemma Ds:c8 ud 5:=d5 (Z (O (F (F (G c0)))) (a9 O0))
lemma M3:c8 ju 5:=d5 (Z (N (F (F (G c0)))) (a9 Ds))
lemma V9:c8 kc 5:=d5 (Z (O (G (F (G c0)))) (a9 M3))
lemma Dt:c8 jz 5:=d5 (Z (N (G (F (G c0)))) (a9 V9))
lemma uZ:c8 jo 8:=m9 (a8 (O (F (F b7))) (F (F (G f2)))) (H C9 (H Dt (H U6 (H G3 a4)))) (O (N (F v7)))
lemma Xb:c8 xl 8:=d5 (Z (O (I (F (G c0)))) (a9 uZ))
lemma vA:c8 xk 9:=m9 (N (I (I j8))) (H Xb (H Xa a4)) (N (N (F v7)))
lemma vB:c8 51266715695 9:=d5 (Z (N (I (F (G c0)))) (a9 vA))
lemma W0:U vw dt 7:=Z (O (E (F (G c0)))) F1
lemma M4:U tb dt 7:=Z (N (E (F (G c0)))) W0
lemma Xc:U af1 dt 7:=Z (O (F (G (G c0)))) M4
lemma Xd:U zd dt 5:=Z (N (F (G (G c0)))) H2
lemma Xe:U yy dt 5:=Z (O (G (G (G c0)))) Xd
lemma Xf:U zn dt 5:=Z (N (G (G (G c0)))) Xe
lemma vC:U 357912576 dt 5:=Z (O (I (G (G c0)))) Xf
lemma Du:U sx dt 7:=d7 (O (E (I j8))) (H Xe a4) (O (G v7))
lemma Xg:U yq dt 7:=Z (N (I (G (G c0)))) Du
set_option maxHeartbeats 0 in
lemma lX:a5 su 9080685888 22552089088 gf iu 0x8a28a29248a2 10 [] Nl dt=AB:=by decide +kernel
lemma Dv:U su dt 10:=d7 (N (E (I j8))) (H Xc (H Bw (H Xd (H vC (H Xg (H Ul (H T8 (H Cg a4)))))))) lX
lemma vD:V nm ev 11 []:=b8 (O (F (E j8))) (H (b6 (O (E (G (F b3)))) Dv) a4) (O (N (G v7)))
lemma vE:U iy dx 10:=Z (O (E (G (G c0)))) Cs
lemma vF:V iy fb 10 []:=l4 [] (b6 (N (E (G (G c0)))) vE)
lemma Xh:U km dz 8:=Z (O (F (I (G c0)))) K9
lemma vG:V iy fd 10 [ft]:=b8 (a8 (N (G (I b7))) (G (F (G f2)))) (H (b6 (N (F (I (G c0)))) Xh) a4) (N (N (G v7)))
lemma vH:V iy eo 10 [ft,fr]:=l4 [ft,fr] (b6 (N (I (F (E b9)))) Cs)
lemma vI:V iy fa 10 [gc,ft,fr]:=b8 (a8 (N (G (I b7))) (I (F (G f2)))) (H (b6 (N (I (F (F c0)))) O2) a4) (O (I v7))
set_option maxHeartbeats 0 in
lemma lY:a5 iy aa4 ot ij iu 0x965961864922 10 [4032,gc,ft,fr] Np dw=AB:=by decide +kernel
lemma vJ:V iy dw 10 [4032,gc,ft,fr]:=b8 (a8 (N (G (I b7))) (E (F (G f2)))) (H Dh (H (a6 4031 F6) (H (a6 4031 Vf) (H (a6 4031 Cy) (H (a6 4031 U4) (H Ts (H Ck (H Bp a4)))))))) lY
lemma vK:V iy dw 10 [gc,ft,fr]:=c6 4032 (O (G (I (G c0)))) vI (c5 (N (G (I (G c0)))) vJ)
lemma vL:V iy dw 10 [ft,fr]:=c6 gc (O (I (I (G c0)))) vH (c5 (O (E (F (G b9)))) vK)
lemma vM:V iy dw 10 [ft]:=c6 fr (N (I (I (G c0)))) vG (c5 (O (E (I (G c0)))) vL)
lemma vN:V iy dw 10 []:=c6 ft (O (G (I (F b3)))) vF (c5 (N (G (F (F b3)))) vM)
lemma Xi:U iy dw 10:=i5 vN
lemma vO:V nm dw 11 [fq]:=b8 (N (F (E j8))) (H Xi a4) (O (N (I v7)))
lemma vQ:V nm dw 11 []:=c6 fq (O (I (I (F b3)))) vD (c5 (O (F (F (I b5)))) vO)
lemma vR:U nm dw 11:=i5 vQ
lemma vS:U 33814218719 dw 11:=Z (N (E (I (G c0)))) vR
lemma vT:U po dw 10:=Z (O (F (E (G c0)))) Xi
set_option maxHeartbeats 0 in
lemma lZ:a5 iv rq pp gx uy ux 13 [63,4032,ft,fq,fr] Nr dw=AB:=by decide +kernel
lemma vU:V iv dw 13 [63,4032,ft,fq,fr]:=b8 (a8 (O (G (I b7))) (F (G (G f2)))) (H Wi (H Wk (H T2 (H H4 (H H5 (H Dp (H (a6 4031 Wx) (H (a6 4031 B0) (H F2 (H (a6 4031 Wy) (H (a6 4031 Dr) (H (a6 4031 V8) (H (a6 4031 Xa) (H Ca (H Wh (H O1 (H Fp (H (a6 4031 V6) (H Ck (H Wl (H uY (H (a6 4031 vB) (H vS (H vT a4)))))))))))))))))))))))) lZ
lemma vV:V iv dw 13 [63,ft,fq,fr]:=c6 4032 (O (G (I (G c0)))) uF (c5 (N (F (E (G c0)))) vU)
lemma vW:V iv dw 13 [63,fq,fr]:=c6 ft (O (G (I (F b3)))) uD (c5 (O (G (E (G c0)))) vV)
lemma vX:V iv dw 13 [63,fr]:=c6 fq (O (I (I (F b3)))) uC (c5 (N (G (E (G c0)))) vW)
lemma vY:V iv dw 13 [fr]:=c6 63 (O (E (I (F b3)))) uB (c5 (O (E (F (I b9)))) vX)
lemma vZ:V iv dw 13 []:=c6 fr (N (I (I (G c0)))) uA (c5 (O (F (E (E b5)))) vY)
lemma wA:U iv dw 13:=i5 vZ
lemma wB:V d0 dw 14 dw:=i2 h9 i3 (O (I (E (G c0)))) wA
lemma wC:U ad8 em 8:=d7 (O (G (E j8))) (H (b6 (N (F (F (G b3)))) Bv) (H (b6 (O (G (G (E b5)))) Cb) (H (b6 (O (G (G (E b5)))) Uc) (H (b6 (N (F (F (G b3)))) I0) a4)))) (N (N (I v7)))
lemma Xj:U yc ew 8:=Z (N (I (E (G c0)))) wC
lemma wD:U xh ew 11:=d7 (N (G (E j8))) (H (b6 (O (E (E (G c0)))) D0) (H (b6 (N (G (G (E b5)))) Fc) (H Xj (H Tp a4)))) (O (E v7))
lemma wE:V d0 ew 14 ew:=i2 h9 i3 (N (E (E (G c0)))) wD
set_option maxHeartbeats 0 in
lemma mA:a5 ku vv 3244672 jj 32 35 8 [] Nu eg=AB:=by decide +kernel
lemma Dw:U ku eg 8:=d7 (a8 (N (I (G b7))) (G (G (G f2)))) (H (a6 3579 U3) a4) mA
lemma Xk:U np dv 8:=Z (O (F (F (I c0)))) K9
lemma Xl:U gl eg 10:=d7 (a8 (O (I (G b7))) (I (G (G f2)))) (H Ws (H T6 (H Dw (H (b6 (N (F (F (F c0)))) Xk) a4)))) (O (N (E v7)))
lemma Xm:U jh et 10:=Z (N (F (F (I c0)))) Xl
lemma wF:V d0 et 14 et:=i2 h9 i3 (O (G (F (I c0)))) Xm
lemma Dx:U tv dv 11:=Z (N (G (F (I c0)))) L1
lemma wG:V d0 ez 14 ez:=i2 h9 i3 (O (I (F (I c0)))) (b6 (N (I (F (I c0)))) Dx)
lemma wH:V d0 eg 14 eg:=i2 h9 i3 (O (E (F (I c0)))) Xl
lemma wI:V d0 fl 14 fl:=i2 h9 i3 (N (E (F (I c0)))) (b6 (O (F (G (I c0)))) Dx)
lemma Dy:U ik eg 11:=d7 (a8 (O (I (I b7))) (E (G (G f2)))) (H Dm a4) (N (N (E v7)))
lemma wJ:U 67628437376 fh 11:=Z (N (F (G (I c0)))) Dy
lemma wK:V d0 fh 14 fh:=i2 h9 i3 (O (G (G (I c0)))) wJ
lemma wL:V d0 dv 14 dv:=i2 h9 i3 (N (G (G (I c0)))) Dx
abbrev Iu:=l8 d0 jm Nx ek
abbrev kR:=w9 d0 jm kx fy mj
abbrev nN:CZ g8:=[⟨0,BT 0xa699a69a68e4925965 (f8 Iu),Iu⟩]
lemma mB:nN.all (kR 14)=AB:=by decide +kernel
lemma wM:V d0 ek 14 ek:=y0 (a8 (O (E (F b7))) (F (I (G f2)))) (H (b6 (O (I (G (I b3)))) D0) (H S8 (H (b6 (O (I (G (I b3)))) L8) (H Ch (H (b6 (N (E (E (E b5)))) M1) (H (b6 (O (I (G (I b3)))) Fh) (H (b6 (O (I (G (I b3)))) F1) (H (b6 (O (I (G (I b3)))) T8) (H (b6 (O (I (G (I b3)))) W0) (H (b6 (O (I (G (I b3)))) M4) (H (b6 (N (E (E (E b5)))) D1) (H (b6 (N (E (E (E b5)))) H9) a4)))))))))))) mB
lemma Xn:U ms dx 6:=Z (O (I (G (I c0)))) V7
lemma Xo:U wz ey 8:=d7 (O (I (E j8))) (H (b6 (N (I (G (I c0)))) Xn) (H (b6 (O (E (G (I c0)))) bQ) a4)) (F (F q5))
lemma Xp:U ac7 ei 8:=Z (N (E (G (I c0)))) Xo
lemma wN:U si en 8:=Z (O (F (I (I c0)))) Xp
lemma wO:U js en 8:=Z (N (F (I (I c0)))) Wg
lemma Dz:U ic en 10:=d7 (a8 (N (I (I b7))) (G (I (G f2)))) (H (b6 (O (G (I (I c0)))) H9) (H Ww (H wN (H wO a4)))) (G (F q5))
lemma Xq:U ic ei 10:=Z (N (G (I (I c0)))) Dz
lemma wP:V d0 ei 14 ei:=i2 h9 i3 (O (I (I (I c0)))) Xq
lemma Ea:U iz fj 9:=Z (N (I (I (I c0)))) Cd
lemma Eb:U iz ej 9:=Z (O (E (I (I c0)))) Ea
lemma wQ:V d0 ej 14 ej:=i2 h9 i3 (N (E (I (I c0)))) Eb
lemma W1:U gj dr 9:=Z (O (F (E (I c0)))) B1
lemma wR:U ac6 ee 7:=d7 (N (I (E j8))) (H Dd a4) (I (F q5))
lemma wS:U kl ee 7:=Z (N (F (E (I c0)))) wR
set_option maxHeartbeats 0 in
lemma mC:a5 iw tm sp fz it 0x268e3866965 11 [] Ob ee=AB:=by decide +kernel
lemma Ec:U iw ee 11:=d7 (a8 (O (E (I b7))) (I (I (G f2)))) (H (a6 3067 x0) (H Dd (H (b6 (O (G (E (I c0)))) B4) (H (b6 (O (G (E (I c0)))) W1) (H x6 (H wS (H (b6 (N (G (E (I c0)))) C6) a4))))))) mC
lemma wT:V d0 ee 14 ee:=i2 h9 i3 (O (I (E (I c0)))) Ec
lemma wU:V d0 en 14 en:=i2 h9 i3 (N (I (E (I c0)))) Dz
lemma wV:V d0 eh 14 eh:=i2 h9 i3 (O (E (E (I c0)))) Uf
lemma wW:V ig en 12 []:=b8 (a8 (N (E (I b7))) (E (I (G f2)))) (H Dz a4) (E (F q5))
lemma wX:V ig ei 12 [fr]:=b8 (a8 (N (E (I b7))) (F (E (G f2)))) (H We a4) (F (G q5))
lemma M5:U s8 dr 4:=Z (N (E (E (I c0)))) H8
set_option maxHeartbeats 0 in
lemma mD:a5 ig rr pt fv ac3 ac2 12 [63,fr] Oe ek=AB:=by decide +kernel
lemma wY:V ig ek 12 [63,fr]:=b8 (a8 (N (E (I b7))) (G (E (G f2)))) (H (b6 (O (I (G (I b3)))) Fm) (H Ch (H (b6 (O (I (G (I b3)))) D0) (H (b6 (N (E (E (E b5)))) M1) (H S8 (H (b6 (O (I (G (I b3)))) W0) (H (b6 (O (I (G (I b3)))) M4) (H Um (H (b6 (N (E (E (E b5)))) D1) (H (b6 (N (E (E (E b5)))) H9) (H (b6 (N (E (E (E b5)))) M5) (H (b6 (N (E (E (E b5)))) V2) (H (b6 (O (I (G (I b3)))) bT) (H (b6 (N (E (E (E b5)))) Do) (H (a6 3055 C5) a4))))))))))))))) mD
lemma wZ:V ig ej 12 [63,fq,fr]:=b8 (a8 (N (E (I b7))) (I (E (G f2)))) (H Eb a4) (G (G q5))
lemma Xr:U te ep 7:=Z (O (F (F (E c0)))) F3
lemma Xs:U my ep 7:=Z (N (F (F (E c0)))) F3
lemma xA:U 647498150 ep 7:=Z (O (G (F (E c0)))) T5
lemma Xt:U nx eb 4:=Z (N (G (F (E c0)))) C4
lemma xB:U ju eb 6:=Z (O (I (F (E c0)))) N6
set_option maxHeartbeats 0 in
lemma mE:a5 io pk ta jc jk 0x9a39628a2 10 [] Og ep=AB:=by decide +kernel
lemma Xu:U io ep 10:=d7 (a8 (O (F (E b7))) (E (E (G f2)))) (H Xr (H Xs (H xA (H (b6 (N (I (F (E c0)))) Xt) (H (b6 (N (I (F (E c0)))) xB) (H (a6 2046 Ey) a4)))))) mE
lemma xC:U io eh 10:=Z (O (E (F (E c0)))) Xu
lemma xD:U xp eh 11:=d7 (O (E (E j8))) (H xC a4) (I (G q5))
lemma xE:V ig eh 12 [63,ft,fq,fr]:=b8 (a8 (N (E (I b7))) (F (F (I f2)))) (H xD a4) (E (G q5))
lemma xF:V io ei 9 []:=b8 (a8 (O (F (E b7))) (G (F (I f2)))) (H Wb a4) (F (I q5))
lemma xG:U te ej 7:=Z (N (E (F (E c0)))) T4
lemma xH:V io ej 9 [63]:=b8 (a8 (O (F (E b7))) (I (F (I f2)))) (H xG a4) (G (I q5))
lemma Xv:U te eh 7:=Z (O (F (G (E c0)))) F3
lemma xI:V io eh 9 [63,ft]:=b8 (a8 (O (F (E b7))) (E (F (I f2)))) (H Xv a4) (I (I q5))
lemma Xw:U my ek 7:=Z (N (F (G (E c0)))) F3
lemma xJ:V io ek 9 [63,4032,ft]:=b8 (a8 (O (F (E b7))) (F (G (I f2)))) (H Xw a4) (E (I q5))
lemma xK:V io dr 9 [63,4032,ft,fq]:=b8 (a8 (O (F (E b7))) (G (G (I f2)))) (H M5 (H Do (H H8 (H V2 (H N6 a4))))) (F (E q5))
lemma xL:V io dr 9 [63,4032,ft]:=c6 fq (O (F (F (F b3)))) xJ (c5 (O (G (G (E c0)))) xK)
lemma xM:V io dr 9 [63,ft]:=c6 4032 (N (G (E (E b3)))) xI (c5 (N (G (G (E c0)))) xL)
lemma xN:V io dr 9 [63]:=c6 ft (O (G (F (F b3)))) xH (c5 (O (I (G (E c0)))) xM)
lemma xO:V io dr 9 []:=c6 63 (O (E (G (F c0)))) xF (c5 (N (E (I (F b3)))) xN)
lemma W2:U io dr 9:=i5 xO
lemma Xx:U gg dz 9:=d7 (a8 (N (F (E b7))) (I (G (I f2)))) (H Vc a4) (G (E q5))
lemma xP:V gg en 9 []:=l4 [] (b6 (N (I (G (E c0)))) Xx)
lemma Xy:c8 7866270 6:=d5 (Z (O (E (G (E c0)))) (a9 L5))
lemma Xz:c8 uk 6:=d5 (Z (N (E (G (E c0)))) (a9 Xy))
lemma W3:c8 sl 6:=d5 (Z (O (F (I (E c0)))) (a9 Xz))
lemma Ya:U kv dy 6:=Z (N (F (I (E c0)))) Ce
lemma W4:U kt dy 8:=Z (O (G (I (E c0)))) U8
lemma Ed:U iz dy 8:=Z (N (G (I (E c0)))) W4
lemma Yb:U gg dy 9:=d7 (a8 (N (F (E b7))) (E (G (I f2)))) (H (a6 2047 W3) (H Ya (H Uq (H Ed a4)))) (I (E q5))
lemma xQ:V gg ex 9 []:=l4 [] (b6 (O (I (I (E c0)))) Yb)
lemma xR:U 30072111132 ey 7:=Z (N (I (I (E c0)))) S5
lemma xS:V gg ey 9 [fp]:=b8 (a8 (N (F (E b7))) (F (I (I f2)))) (H xR a4) (E (E q5))
lemma Yc:U js ej 8:=Z (O (E (I (E c0)))) bG
lemma xT:V gg ej 9 [fu,fp]:=b8 (a8 (N (F (E b7))) (G (I (I f2)))) (H Yc a4) (F (F p5))
lemma xU:U mg et 8:=d7 (N (E (E j8))) (H Ty a4) (G (F p5))
lemma Yd:U js ez 8:=Z (N (E (I (E c0)))) xU
lemma xV:V gg ez 9 [fu,fs,fp]:=b8 (a8 (N (F (E b7))) (I (I (I f2)))) (H Yd a4) (I (F p5))
lemma xW:V gg dx 9 [fu,fx,fs,fp]:=b8 (a8 (N (F (E b7))) (E (I (I f2)))) (H H0 (H F0 (H S7 (H (a6 4087 Y1) (H (a6 4087 M2) (H X9 a4)))))) (E (F p5))
lemma xX:V gg dx 9 [fu,fs,fp]:=c6 fx (O (F (E (E c0)))) xV (c5 (N (F (E (E c0)))) xW)
lemma xY:V gg dx 9 [fu,fp]:=c6 fs (O (G (E (E c0)))) xT (c5 (N (G (E (E c0)))) xX)
lemma xZ:V gg dx 9 [fp]:=c6 fu (O (I (E (E c0)))) xS (c5 (N (I (E (E c0)))) xY)
lemma yA:V gg dx 9 []:=c6 fp (O (E (E (E c0)))) xQ (c5 (N (E (E (E c0)))) xZ)
lemma Ee:U gg dx 9:=i5 yA
lemma Ef:U gg eb 9:=Z (O (F (F (F c4)))) Ee
lemma yB:V gg ei 9 [fr]:=l4 [fr] (b6 (N (F (F (F c4)))) Ef)
lemma Ye:U gg dt 9:=d7 (a8 (N (F (E b7))) (F (E (I f2)))) (H D0 a4) (F (G p5))
lemma yC:V gg ek 9 [63,fr]:=l4 [63,fr] (b6 (O (I (G (I b3)))) Ye)
lemma yD:V gg ej 9 [63,fq,fr]:=l4 [63,fq,fr] (b6 (O (E (E (E b5)))) Ee)
set_option maxHeartbeats 0 in
lemma mF:a5 gg mm lj gh jk 0x9249238a1 9 [63,ft,fq,fr] Ox dr=AB:=by decide +kernel
lemma yE:V gg dr 9 [63,ft,fq,fr]:=b8 (a8 (N (F (E b7))) (G (E (I f2)))) (H (a6 3071 B2) (H (a6 3071 W3) (H (a6 3071 F5) (H O4 (H D1 (H M5 a4)))))) mF
lemma Yf:V gg dr 9 [63,fq,fr]:=c6 ft (O (G (F (F b3)))) yD (c5 (O (G (E (G c0)))) yE)
lemma yF:V gg dr 9 [63,fr]:=c6 fq (O (F (F (F b3)))) yC (c5 (N (G (E (G c0)))) Yf)
lemma yG:V gg dr 9 [fr]:=c6 63 (O (E (G (F c0)))) yB (c5 (O (E (F (I b9)))) yF)
lemma yH:V gg dr 9 []:=c6 fr (N (I (E (E b3)))) xP (c5 (O (F (E (E b5)))) yG)
lemma Yg:U gg dr 9:=i5 yH
lemma yI:V gq ei 9 []:=b8 (a8 (O (G (E b7))) (I (E (I f2)))) (H Xp a4) (G (G p5))
lemma yJ:V gq eh 9 [63]:=b8 (a8 (O (G (E b7))) (E (E (I f2)))) (H Xv a4) (I (G p5))
lemma yK:V gq ek 9 [63,4032]:=b8 (a8 (O (G (E b7))) (F (F (E f2)))) (H Xw a4) (E (G p5))
lemma yL:V gq ej 9 [63,4032,fq]:=b8 (a8 (O (G (E b7))) (G (F (E f2)))) (H Eb a4) (F (I p5))
set_option maxHeartbeats 0 in
lemma mG:a5 gq ol oi ga ia 0x219248e4 9 [63,4032,ft,fq] Pc dr=AB:=by decide +kernel
lemma yM:V gq dr 9 [63,4032,ft,fq]:=b8 (a8 (O (G (E b7))) (I (F (E f2)))) (H M5 (H (a6 3071 M0) (H D1 (H H8 (H Fb a4))))) mG
lemma yN:V gq dr 9 [63,4032,fq]:=c6 ft (O (G (F (F b3)))) yL (c5 (O (G (F (F c4)))) yM)
lemma yO:V gq dr 9 [63,4032]:=c6 fq (O (F (F (F b3)))) yK (c5 (N (G (F (F c4)))) yN)
lemma yP:V gq dr 9 [63]:=c6 4032 (N (G (E (E b3)))) yJ (c5 (O (I (F (F c4)))) yO)
lemma yQ:V gq dr 9 []:=c6 63 (O (E (G (F c0)))) yI (c5 (N (E (I (F b3)))) yP)
lemma Yh:U gq dr 9:=i5 yQ
lemma Yi:c8 xg 6:=m9 (F (F n2)) (H v8 a4) (G (I p5))
lemma Yj:c8 af7 6:=d5 (Z (N (I (F (F c4)))) (a9 Yi))
lemma Yk:c8 ad2 6:=d5 (Z (O (E (F (F c4)))) (a9 Yj))
lemma W5:c8 vf 6:=d5 (Z (N (E (F (F c4)))) (a9 Yk))
set_option maxHeartbeats 0 in
lemma mH:a5 ig rr pt fv wj wi 12 [63,4032,ft,fq,fr] Pe dr=AB:=by decide +kernel
lemma yR:V ig dr 12 [63,4032,ft,fq,fr]:=b8 (a8 (N (E (I b7))) (E (F (E f2)))) (H (a6 3071 F5) (H L2 (H (a6 3071 Xb) (H W2 (H M1 (H H9 (H Yg (H D1 (H (a6 3071 O0) (H (a6 3071 C5) (H Vi (H Yh (H By (H N6 (H (a6 3071 W5) (H Y2 (H (a6 3071 F7) (H bP (H H8 (H (a6 3071 Cv) (H (a6 3071 Wo) a4))))))))))))))))))))) mH
lemma yS:V ig dr 12 [63,ft,fq,fr]:=c6 4032 (N (G (E (E b3)))) xE (c5 (N (F (E (G c0)))) yR)
lemma yT:V ig dr 12 [63,fq,fr]:=c6 ft (O (G (F (F b3)))) wZ (c5 (O (G (E (G c0)))) yS)
lemma yU:V ig dr 12 [63,fr]:=c6 fq (O (F (F (F b3)))) wY (c5 (N (G (E (G c0)))) yT)
lemma yV:V ig dr 12 [fr]:=c6 63 (O (E (G (F c0)))) wX (c5 (O (E (F (I b9)))) yU)
lemma yW:V ig dr 12 []:=c6 fr (N (I (E (E b3)))) wW (c5 (O (F (E (E b5)))) yV)
lemma Yl:U ig dr 12:=i5 yW
lemma yX:V d0 dr 14 dr:=i2 h9 i3 (O (F (G (F c4)))) Yl
abbrev Iv:=l8 d0 jm Pf fk
abbrev kS:=w9 d0 jm kx fy jg
abbrev nO:CZ g8:=[⟨0,BT 0x289a69a69a78e4965 (f8 Iv),Iv⟩]
set_option maxHeartbeats 0 in
lemma mI:nO.all (kS 14)=AB:=by decide +kernel
lemma yY:V d0 fk 14 fk:=y0 (a8 (O (E (F b7))) (F (G (E f2)))) (H (b6 (N (F (G (F c4)))) D0) (H (b6 (N (F (G (F c4)))) L8) (H Un (H (b6 (N (F (G (F c4)))) Dv) (H (b6 (O (G (G (F c4)))) Y0) (H (b6 (N (F (G (F c4)))) Bx) (H (b6 (N (F (G (F c4)))) Tv) (H (b6 (N (F (G (F c4)))) T0) (H (b6 (N (F (G (F c4)))) Cg) (H (b6 (N (F (G (F c4)))) M4) (H (b6 (O (G (G (F c4)))) Uz) a4))))))))))) mI
lemma yZ:V d0 fj 14 fj:=i2 h9 i3 (N (G (G (F c4)))) Ea
lemma Eg:U ig ea 12:=Z (O (I (G (F c4)))) Yl
lemma zA:V d0 ey 14 ey:=i2 h9 i3 (N (I (G (F c4)))) (b6 (O (E (G (I c0)))) Eg)
lemma Eh:U nd dr 4:=Z (O (E (G (F c4)))) O4
lemma zB:V ix dr 8 []:=b8 (a8 (N (G (E b7))) (G (G (E f2)))) (H (a6 3071 x7) (H (a6 3071 W5) (H Eh (H B4 a4)))) (I (I p5))
lemma Ym:c8 yd 4:=d5 (Z (N (E (G (F c4)))) (a9 U2))
lemma Yn:c8 yl 4:=d5 (Z (O (F (I (F c4)))) (a9 Ym))
lemma W6:c8 vj 4:=d5 (Z (N (F (I (F c4)))) (a9 Yn))
lemma Ei:U kd dy 7:=Z (O (G (I (F c4)))) Dh
lemma zC:V ix dy 8 [fs]:=b8 (a8 (N (G (E b7))) (I (G (E f2)))) (H (a6 2047 C9) (H (a6 2047 W6) (H Ei a4))) (E (I p5))
lemma W7:c8 vh 6:=d5 (Z (N (G (I (F c4)))) (a9 W5))
lemma Ej:c8 pd 6:=d5 (Z (O (I (I (F c4)))) (a9 W7))
lemma zD:V ix ds 8 [fs,fp]:=b8 (a8 (N (G (E b7))) (E (G (E f2)))) (H (a6 3967 Ej) (H (a6 3967 L7) (H (a6 3967 C9) (H V0 (H G2 a4))))) (F (E p5))
lemma zE:V ix a3 8 [fw,fs,fp]:=b8 (a8 (N (G (E b7))) (F (I (E f2)))) (H (a9 C9) (H (a9 x7) (H (a9 L7) (H (a9 G0) (H (a9 W6) (H (a9 v9) (H (a9 W5) (H (a9 Ej) a4)))))))) (G (E p5))
lemma zF:V ix a3 8 [fs,fp]:=c6 fw (N (G (F (G b9)))) zD (c5 (N (I (I (F c4)))) zE)
lemma zG:V ix a3 8 [fs]:=c6 fp (O (F (F (I b9)))) zC (c5 (O (E (I (F c4)))) zF)
lemma zH:V ix a3 8 []:=c6 fs (N (I (E (G b9)))) zB (c5 (N (E (I (F c4)))) zG)
lemma x8:c8 ix 8:=d5 (i5 zH)
lemma M6:U jw dy 6:=Z (O (F (E (F c4)))) T7
lemma W8:U od du 6:=d7 (G (F n2)) (H (a6 4091 L3) (H (a6 4091 G5) (H (a6 4091 Dk) a4))) (I (E p5))
set_option maxHeartbeats 0 in
lemma mJ:a5 ob 482362624 540248576 gh ia 0x228a58e3 9 [] Pl er=AB:=by decide +kernel
lemma Yo:U ob er 9:=d7 (I (F n2)) (H (a6 2043 v9) (H (a6 2043 x7) (H (a6 2043 G5) (H (b6 (N (F (E (F c4)))) M6) (H (b6 (O (G (E (F c4)))) W8) a4))))) mJ
lemma Ek:c8 pf 5:=d5 (Z (N (G (E (F c4)))) (a9 B0))
lemma zI:c8 ac5 7:=m9 (O (E (F n2))) (H Cx (H Dq (H G5 (H Ek (H L3 (H Vt a4)))))) (E (E p5))
lemma zJ:c8 15445690 7:=d5 (Z (O (I (E (F c4)))) (a9 zI))
lemma W9:c8 sg 7:=d5 (Z (N (I (E (F c4)))) (a9 zJ))
lemma El:c8 ua 7:=d5 (Z (O (E (E (F c4)))) (a9 W9))
lemma zK:U xn ee 8:=d7 (N (E (F n2))) a4 (F (F p6))
lemma zL:U 66572251008 er 8:=Z (N (E (E (F c4)))) zK
lemma zM:V iw ee 10 []:=l4 [] (Fo (by decide) (Ec))
lemma zN:V iw ed 10 [fs]:=b8 (a8 (O (E (I b7))) (G (I (E f2)))) (H (b6 (N (E (F (E b3)))) B1) a4) (G (F p6))
lemma zO:V gj (B 2559) 8 []:=b8 (a8 (N (E (G b7))) (I (I (E f2)))) a4 (I (F p6))
lemma Em:U ly dv 4:=Z (O (F (F (G c4)))) Wj
lemma En:U tc dv 6:=Z (N (F (F (G c4)))) W8
lemma zP:V gj eg 8 [fs]:=b8 (a8 (N (E (G b7))) (E (I (E f2)))) (H (b6 (N (F (F (F c0)))) F8) (H (a6 3579 L4) (H (b6 (N (F (F (F c0)))) Em) (H (b6 (N (F (F (F c0)))) En) (H (a6 3579 Dk) (H (b6 (O (F (F (F c0)))) W8) (H (b6 (O (F (F (F c0)))) C6) a4))))))) (E (F p6))
lemma zQ:V gj fm 8 [gc,fs]:=b8 (a8 (N (E (G b7))) (F (E (E f2)))) a4 (F (G p6))
lemma zR:V gj ew 8 [gc,fw,fs]:=b8 (a8 (N (E (G b7))) (G (E (E f2)))) (H (b6 (O (E (E (G c0)))) F1) a4) (G (G p6))
lemma zS:c8 7604061 5:=m9 (F (G n2)) (H Cw a4) (I (G p6))
lemma zT:c8 od 5:=d5 (Z (O (G (F (G c4)))) (a9 zS))
lemma Yp:c8 ad9 5:=d5 (Z (N (G (F (G c4)))) (a9 zT))
lemma X0:c8 oc 5:=d5 (Z (O (I (F (G c4)))) (a9 Yp))
set_option maxHeartbeats 0 in
lemma mK:a5 gj nv nt gh ia 0x228638e3 8 [gc,fq,fw,fs] Pu dv=AB:=by decide +kernel
lemma zU:V gj dv 8 [gc,fq,fw,fs]:=b8 (a8 (N (E (G b7))) (I (E (E f2)))) (H F8 (H (a6 3583 L4) (H Em (H En (H (a6 3583 X0) a4))))) mK
lemma zV:V gj dv 8 [gc,fw,fs]:=c6 fq (N (I (F (G c4)))) zR (c5 (O (E (F (G c4)))) zU)
lemma zW:V gj dv 8 [gc,fs]:=c6 fw (N (E (F (G c4)))) zQ (c5 (O (F (G (G c4)))) zV)
lemma zX:V gj dv 8 [fs]:=c6 gc (O (E (I (G b3)))) zP (c5 (N (F (G (G c4)))) zW)
lemma zY:V gj dv 8 []:=c6 fs (O (G (G (G c4)))) zO (c5 (N (E (I (F c4)))) zX)
lemma Eo:U gj dv 8:=i5 zY
lemma Yq:U gj dy 8:=Z (N (G (G (G c4)))) Eo
lemma zZ:c8 40812308864 6:=d5 (Z (O (I (G (G c4)))) (a9 Wm))
lemma qa:c8 55848422656 6:=d5 (Z (N (I (G (G c4)))) (a9 zZ))
lemma M7:c8 kl 6:=d5 (Z (O (E (G (G c4)))) (a9 qa))
lemma Yr:U tx dy 8:=d7 (G (G n2)) (H (a6 2047 Ds) (H (a6 2047 C3) (H (a6 2047 M7) (H (a6 2047 Yn) (H (a6 2047 N4) a4))))) (E (G p6))
set_option maxHeartbeats 0 in
lemma mL:a5 yh 8774492224 38118005376 gv 0 0 8 [] Pw dz=AB:=by decide +kernel
lemma qb:U yh dz 8:=d7 (I (G n2)) a4 mL
lemma Ep:U ty du 8:=Z (N (E (G (G c4)))) qb
set_option maxHeartbeats 0 in
lemma mM:a5 iw tm sp fz ia 0x218e4861 10 [fw,fs] Px er=AB:=by decide +kernel
lemma qc:V iw er 10 [fw,fs]:=b8 (a8 (O (E (I b7))) (E (E (E f2)))) (H (b6 (N (F (E (F c4)))) Yq) (H (b6 (N (F (E (F c4)))) Yr) (H (a6 2043 C3) (H (b6 (O (G (E (F c4)))) W8) (H (b6 (O (G (E (F c4)))) Ep) a4))))) mM
lemma qd:V iw eg 10 [fw,fs,fp]:=b8 (a8 (O (E (I b7))) (F (F (F f3)))) (H T6 a4) (F (I p6))
lemma qe:U gj ec 8:=Z (O (F (I (G c4)))) Eo
lemma Ys:U gj du 8:=Z (N (F (I (G c4)))) qe
set_option maxHeartbeats 0 in
lemma mN:a5 iw tm sp fz it 0x24925865863 10 [fw,fx,fs,fp] Pz du=AB:=by decide +kernel
lemma qf:V iw du 10 [fw,fx,fs,fp]:=b8 (a8 (O (E (I b7))) (G (F (F f3)))) (H (a6 4091 M7) (H Ys (H C4 (H Ep (H C6 (H (a6 4091 x0) (H (a6 4091 C3) a4))))))) mN
lemma qg:V iw du 10 [fw,fs,fp]:=c6 fx (O (G (I (G c4)))) qd (c5 (N (G (I (G c4)))) qf)
lemma qh:V iw du 10 [fw,fs]:=c6 fp (O (I (I (G c4)))) qc (c5 (N (I (I (G c4)))) qg)
lemma qi:V iw du 10 [fs]:=c6 fw (O (E (I (G c4)))) zN (c5 (N (E (I (G c4)))) qh)
lemma qj:V iw du 10 []:=c6 fs (O (F (E (G c4)))) zM (c5 (N (E (I (F c4)))) qi)
lemma Yt:U iw du 10:=i5 qj
lemma M8:U ra du 4:=Z (N (F (E (G c4)))) A9
set_option maxHeartbeats 0 in
lemma mO:a5 gu ml md fv mj 0x9a79e18e49248a59a3 12 [] Qa er=AB:=by decide +kernel
lemma qk:V gu er 12 []:=b8 (a8 (O (I (E b7))) (I (F (F f3)))) (H (a6 2043 x8) (H (a6 2043 v9) (H (b6 (N (F (E (F c4)))) M6) (H Yo (H (a6 2043 El) (H Wq (H (a6 2043 W9) (H zL (H (b6 (O (G (E (F c4)))) Yt) (H (b6 (O (G (E (F c4)))) M8) (H (b6 (O (G (E (F c4)))) y9) (H (a6 2043 X0) a4)))))))))))) mO
lemma Eq:U np du 7:=Z (O (G (E (G c4)))) Vg
lemma ql:U rb ea 7:=Z (N (G (E (G c4)))) Ci
lemma qm:U 50163878784 fg 7:=Z (O (I (E (G c4)))) Ux
set_option maxHeartbeats 0 in
lemma mP:a5 pn 9093276928 58519161472 fz ie 0x962962 10 [] Qb fg=AB:=by decide +kernel
lemma qn:U pn fg 10:=d7 (O (E (G n2))) (H (b6 (N (I (E (G c4)))) ql) (H (b6 (O (E (E (G c4)))) Fi) (H qm (H (b6 (O (E (E (G c4)))) Tm) a4)))) mP
lemma qo:U pn ef 10:=Z (N (E (E (G c4)))) qn
lemma X1:U s2 du 4:=Z (O (F (F (I c4)))) A9
set_option maxHeartbeats 0 in
lemma mQ:a5 gu ml md fv jx 0x9e78658e49e4966 12 [fp] Qc ef=AB:=by decide +kernel
lemma qp:V gu ef 12 [fp]:=b8 (a8 (O (I (E b7))) (E (F (F f3)))) (H (a6 3835 v6) (H (b6 (N (G (F (G b5)))) Y4) (H (b6 (O (F (I (F b5)))) Eq) (H (b6 (O (F (I (F b5)))) M8) (H T4 (H V5 (H (b6 (N (G (F (G b5)))) bF) (H qo (H (b6 (O (F (I (F b5)))) X1) (H (a6 3835 U3) a4)))))))))) mQ
lemma qq:U 16510848 ed 10:=d7 (N (E (G n2))) (H Cd a4) (G (I p6))
lemma qr:V gu ed 12 [fu,fp]:=b8 (a8 (O (I (E b7))) (F (G (F f3)))) (H qq a4) (I (I p6))
lemma qs:V gu ee 12 [fw,fu,fp]:=b8 (a8 (O (I (E b7))) (G (G (F f3)))) (H Ec a4) (E (I p6))
lemma qt:V gu eg 12 [fw,fu,fs,fp]:=b8 (a8 (O (I (E b7))) (I (G (F f3)))) (H Dy a4) (F (E p6))
lemma M9:U nd du 4:=Z (N (F (F (I c4)))) F9
lemma Yu:U kd ea 8:=Z (O (G (F (I c4)))) U8
lemma mR:a5 ix vy vt gv ie 0x8228a4 9 [] Qh ea=AB:=by decide +kernel
lemma Yv:U ix ea 9:=d7 (a8 (N (G (E b7))) (E (G (F f3)))) (H Uv (H Y0 (H Fd (H Yu a4)))) mR
lemma Yw:U gi ea 10:=d7 (a8 (N (I (E b7))) (F (I (F f3)))) (H Yv a4) (G (E p6))
lemma qu:V gi ef 10 []:=l4 [] (b6 (N (G (F (G b5)))) Yw)
lemma qv:V gi er 10 [fu]:=b8 (a8 (N (I (E b7))) (G (I (F f3)))) (H Yo a4) (I (E p6))
lemma qw:V gi ed 10 [fu,fp]:=b8 (a8 (N (I (E b7))) (I (I (F f3)))) (H (b6 (N (E (F (E b3)))) B1) a4) (E (E p6))
lemma qx:V gi ee 10 [fw,fu,fp]:=b8 (a8 (N (I (E b7))) (E (I (F f3)))) (H (b6 (O (G (E (I c0)))) W1) a4) (F (F p7))
lemma qy:V gi eg 10 [fw,fu,fs,fp]:=b8 (a8 (N (I (E b7))) (F (E (F f3)))) (H Dw a4) (G (F p7))
lemma Yx:U ob du 8:=Z (N (G (F (I c4)))) Yr
lemma X2:c8 wq 6:=d5 (Z (O (I (F (I c4)))) (a9 Di))
set_option maxHeartbeats 0 in
lemma mS:a5 gi ma lz fz mw zr 10 [fw,fu,fx,fs,fp] Qn du=AB:=by decide +kernel
lemma qz:V gi du 10 [fw,fu,fx,fs,fp]:=b8 (a8 (N (I (E b7))) (G (E (F f3)))) (H (a6 4091 x7) (H (a6 4091 v9) (H (a6 4091 x8) (H Yx (H Ys (H F9 (H C4 (H C6 (H M9 (H (a6 4091 Cz) (H (a6 4091 X2) (H (a6 4091 v6) (H (a6 4091 Yp) (H y9 (H B3 (H H1 (H (a6 4091 L3) (H (a6 4091 G5) a4)))))))))))))))))) mS
lemma q10:V gi du 10 [fw,fu,fs,fp]:=c6 fx (O (G (I (G c4)))) qy (c5 (N (I (F (I c4)))) qz)
lemma q11:V gi du 10 [fw,fu,fp]:=c6 fs (O (F (E (G c4)))) qx (c5 (O (E (F (I c4)))) q10)
lemma q12:V gi du 10 [fu,fp]:=c6 fw (O (E (I (G c4)))) qw (c5 (N (E (F (I c4)))) q11)
lemma q13:V gi du 10 [fu]:=c6 fp (O (I (I (G c4)))) qv (c5 (O (F (G (I c4)))) q12)
lemma q14:V gi du 10 []:=c6 fu (N (F (G (I c4)))) qu (c5 (O (G (G (I c4)))) q13)
lemma Er:U gi du 10:=i5 q14
lemma Yy:U yn dy 8:=Z (N (G (G (I c4)))) Xk
lemma Yz:U ym dy 8:=Z (O (I (G (I c4)))) Yy
lemma Za:U ya dy 8:=Z (N (I (G (I c4)))) Yz
lemma Zb:U nl dy 8:=Z (O (E (G (I c4)))) Za
lemma q15:U jb dy 10:=d7 (a8 (O (E (E b7))) (I (E (F f3)))) (H Zb (H Za a4)) (I (F p7))
lemma q16:V jb er 10 []:=l4 [] (b6 (N (F (E (F c4)))) q15)
lemma q17:V jb ef 10 [fp]:=b8 (a8 (O (E (E b7))) (E (E (F f3)))) (H V5 a4) (E (F p7))
lemma q18:V jb ee 10 [fu,fp]:=b8 (a8 (O (E (E b7))) (F (F (G f3)))) (H U1 a4) (F (G p7))
lemma q19:V jb eg 10 [fu,fs,fp]:=b8 (a8 (O (E (E b7))) (G (F (G f3)))) (H Dm a4) (G (G p7))
lemma q1a:V gr dr 8 []:=b8 (a8 (N (G (F b7))) (I (F (G f3)))) (H (a6 3071 M7) (H O4 (H Eh a4))) (I (G p7))
lemma q1b:V gr dv 8 [fs]:=b8 (a8 (N (G (F b7))) (E (F (G f3)))) (H Dl a4) (E (G p7))
lemma q1c:V gr dy 8 [fx,fs]:=b8 (a8 (N (G (F b7))) (F (G (G f3)))) (H M6 a4) (F (I p7))
lemma q1d:V gr dt 8 [fx,fs,fp]:=b8 (a8 (N (G (F b7))) (G (G (G f3)))) a4 (G (I p7))
lemma q1e:V gr dx 8 [fq,fx,fs,fp]:=b8 (a8 (N (G (F b7))) (I (G (G f3)))) (H (a6 4087 v6) a4) (I (I p7))
lemma q1f:V gr ea 8 [ft,fq,fx,fs,fp]:=b8 (a8 (N (G (F b7))) (E (G (G f3)))) (H Wt a4) (E (I p7))
lemma Es:c8 ub 5:=d5 (Z (N (E (G (I c4)))) (a9 B0))
lemma q1g:V gr a3 8 [ft,fq,fu,fx,fs,fp]:=b8 (a8 (N (G (F b7))) (F (I (G f3)))) (H (a9 O0) (H (a9 v6) (H (a9 Es) (H (a9 v9) (H (a9 Ym) a4))))) (F (E p7))
lemma q1h:V gr a3 8 [ft,fq,fx,fs,fp]:=c6 fu (N (F (E (G b9)))) q1f (c5 (O (F (I (I c4)))) q1g)
lemma q1i:V gr a3 8 [fq,fx,fs,fp]:=c6 ft (N (E (F (G b9)))) q1e (c5 (N (F (I (I c4)))) q1h)
lemma q1j:V gr a3 8 [fx,fs,fp]:=c6 fq (O (G (I (I c4)))) q1d (c5 (N (G (I (I c4)))) q1i)
lemma q1k:V gr a3 8 [fx,fs]:=c6 fp (O (F (F (I b9)))) q1c (c5 (O (I (I (I c4)))) q1j)
lemma q1l:V gr a3 8 [fs]:=c6 fx (N (G (E (G b9)))) q1b (c5 (N (I (I (I c4)))) q1k)
lemma q1m:V gr a3 8 []:=c6 fs (N (I (E (G b9)))) q1a (c5 (N (E (I (F c4)))) q1l)
lemma X3:c8 gr 8:=d5 (i5 q1m)
set_option maxHeartbeats 0 in
lemma mT:a5 jb tj sn fz jx 0x8639659659218a1 10 [fu,fx,fs,fp] Qz du=AB:=by decide +kernel
lemma q1n:V jb du 10 [fu,fx,fs,fp]:=b8 (a8 (O (E (E b7))) (G (I (G f3)))) (H (a6 4091 U5) (H (a6 4091 W9) (H Yx (H (a6 4091 v6) (H A9 (H M9 (H M8 (H X1 (H (a6 4091 M7) (H (a6 4091 X3) a4)))))))))) mT
lemma q1o:V jb du 10 [fu,fs,fp]:=c6 fx (O (G (I (G c4)))) q19 (c5 (N (F (E (E c0)))) q1n)
lemma q1p:V jb du 10 [fu,fp]:=c6 fs (O (F (E (G c4)))) q18 (c5 (N (G (E (E c0)))) q1o)
lemma q1q:V jb du 10 [fp]:=c6 fu (N (F (G (I c4)))) q17 (c5 (N (I (E (E c0)))) q1p)
lemma q1r:V jb du 10 []:=c6 fp (O (I (I (G c4)))) q16 (c5 (N (E (E (E c0)))) q1q)
lemma q1s:U jb du 10:=i5 q1r
lemma q1t:U ik dy 10:=d7 (a8 (O (I (I b7))) (I (I (G f3)))) (H Zb a4) (G (E p7))
lemma q1u:V ik er 10 []:=l4 [] (b6 (N (F (E (F c4)))) q1t)
lemma Zc:U lh dw 10:=d7 (a8 (O (I (F b7))) (E (I (G f3)))) (H Dp a4) (I (E p7))
lemma q1v:U ik ea 10:=Z (O (E (I (I c4)))) Zc
lemma q1w:V ik ef 10 [fp]:=l4 [fp] (b6 (N (G (F (G b5)))) q1v)
lemma q1x:V ik ee 10 [fu,fp]:=b8 (a8 (O (I (I b7))) (F (E (G f3)))) (H U1 a4) (E (E p7))
set_option maxHeartbeats 0 in
lemma mU:a5 ab4 516448256 540246016 0x3fffffffffffff ia ac1 9 [] Rd ed=AB:=by decide +kernel
lemma q1y:U ab4 ed 9:=d7 (F (I n2)) (H (b6 (N (E (F (E b3)))) G4) (H (b6 (O (E (E (F b3)))) y9) (H (b6 (O (E (E (F b3)))) B3) (H Vz (H (b6 (N (E (F (E b3)))) N5) a4))))) mU
lemma q1z:V ik ed 10 [fu,fs,fp]:=b8 (a8 (O (I (I b7))) (G (E (G f3)))) (H q1y a4) (F (F p8))
lemma q1A:V ik eg 10 [fw,fu,fs,fp]:=l4 [fw,fu,fs,fp] (Fo (by decide) (Dy))
set_option maxHeartbeats 0 in
lemma mV:a5 ik ti sk gf lu 0x25965964864925 10 [fw,fu,fx,fs,fp] Rf du=AB:=by decide +kernel
lemma q1B:V ik du 10 [fw,fu,fx,fs,fp]:=b8 (a8 (O (I (I b7))) (I (E (G f3)))) (H M8 (H (a6 4091 v6) (H (a6 4091 x0) (H (a6 4091 X3) (H (a6 4091 C3) (H A9 (H M9 (H X1 (H K8 a4))))))))) mV
lemma q1C:V ik du 10 [fw,fu,fs,fp]:=c6 fx (O (G (I (G c4)))) q1A (c5 (N (I (F (I c4)))) q1B)
lemma q1D:V ik du 10 [fu,fs,fp]:=c6 fw (O (E (I (G c4)))) q1z (c5 (N (E (I (I c4)))) q1C)
lemma q1E:V ik du 10 [fu,fp]:=c6 fs (O (F (E (G c4)))) q1x (c5 (N (G (E (E c0)))) q1D)
lemma q1F:V ik du 10 [fp]:=c6 fu (N (F (G (I c4)))) q1w (c5 (N (I (E (E c0)))) q1E)
lemma q1G:V ik du 10 []:=c6 fp (O (I (I (G c4)))) q1u (c5 (N (E (E (E c0)))) q1F)
lemma q1H:U ik du 10:=i5 q1G
abbrev kO:=l8 gu ml Rg du
abbrev kT:=w9 gu ml md fv ip
abbrev Bm:=u9 fv ip se 12 [fw,fu,fx,fs,fp] gu kO
abbrev Bl:=Bm.flatMap (fun s=>v3 gu fv ip 11 (AB,s))
abbrev Bi:=Hp gu ml md fv ip 11
set_option maxHeartbeats 0 in
lemma hJ:(Bl.take 17).all (Bi)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ:(Bl.drop 17).all (Bi)=AB:=by decide +kernel
lemma iE:Bl.all (Bi)=AB:=bX hJ hQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:Bm.all (kT 12)=AB:=Gb gu ml md fv ip 9 Bm (by decide +kernel) iE
lemma q1I:V gu du 12 [fw,fu,fx,fs,fp]:=b8 (a8 (O (I (E b7))) (E (E (G f3)))) (H (a6 4091 U0) (H Eq (H M9 (H (a6 4091 x8) (H Er (H M8 (H B3 (H y9 (H H1 (H C6 (H Ep (H (a6 4091 U5) (H Yt (H (a6 4091 v6) (H (a6 4091 L5) (H (a6 4091 x0) (H (a6 4091 C3) (H (a6 4091 Cn) (H (a6 4091 El) (H (a6 4091 M7) (H (a6 4091 W9) (H C4 (H F9 (H K8 (H X1 (H A9 (H Cj (H Cq (H q1s (H q1H (H (a6 4091 X2) a4))))))))))))))))))))))))))))))) mW
lemma q1J:V gu du 12 [fw,fu,fs,fp]:=c6 fx (O (G (I (G c4)))) qt (c5 (N (I (F (I c4)))) q1I)
lemma q1K:V gu du 12 [fw,fu,fp]:=c6 fs (O (F (E (G c4)))) qs (c5 (O (E (F (I c4)))) q1J)
lemma q1L:V gu du 12 [fu,fp]:=c6 fw (O (E (I (G c4)))) qr (c5 (N (E (F (I c4)))) q1K)
lemma q1M:V gu du 12 [fp]:=c6 fu (N (F (G (I c4)))) qp (c5 (N (I (E (E c0)))) q1L)
lemma q1N:V gu du 12 []:=c6 fp (O (I (I (G c4)))) qk (c5 (N (E (E (E c0)))) q1M)
lemma Et:U gu du 12:=i5 q1N
lemma q1O:V d0 ef 14 ef:=i2 h9 i3 (O (F (E (I c4)))) (b6 (O (F (I (F b5)))) Et)
lemma q1P:V d0 (B 3807) 14 (B 3807):=i2 h9 i3 (N (F (E (I c4)))) (b6 (O (G (E (I c4)))) L1)
lemma q1Q:V d0 fg 14 fg:=i2 h9 i3 (N (G (E (I c4)))) (b6 (N (I (E (G c4)))) Eg)
lemma q1R:V d0 ea 14 ea:=i2 h9 i3 (O (I (E (I c4)))) Eg
lemma Zd:U jv fc 7:=Z (N (I (E (I c4)))) T1
lemma q1S:U ln fc 7:=Z (O (E (E (I c4)))) Zd
lemma Ze:U lp dy 6:=Z (N (E (E (I c4)))) Ya
lemma X4:U vn dy 6:=Z (O (F (F (E c4)))) Ze
lemma Zf:U pf dy 6:=Z (N (F (F (E c4)))) X4
lemma q1T:U lx fc 10:=d7 (G (I n2)) (H q1S (H (b6 (O (G (F (E c4)))) bJ) (H Zd (H (b6 (N (G (F (E c4)))) X4) (H (b6 (N (G (F (E c4)))) Zf) a4))))) (G (F p8))
lemma q1U:V d0 fc 14 fc:=i2 h9 i3 (O (I (F (E c4)))) q1T
lemma q1V:V d0 ep 14 ep:=i2 h9 i3 (N (I (F (E c4)))) Xu
lemma q1W:U ko ex 7:=d7 (I (I n2)) a4 (I (F p8))
lemma Zg:U lp ep 7:=Z (O (E (F (E c4)))) q1W
lemma Zh:U gq ep 10:=d7 (a8 (O (G (E b7))) (F (F (I f3)))) (H Xs (H Zg (H Xr a4))) (E (F p8))
lemma Zi:U gq ex 10:=Z (N (E (F (E c4)))) Zh
lemma q1X:V d0 ex 14 ex:=i2 h9 i3 (O (F (G (E c4)))) Zi
lemma q1Y:V d0 er 14 er:=i2 h9 i3 (N (F (G (E c4)))) (b6 (O (G (E (F c4)))) Et)
lemma q1Z:V d0 (B 2015) 14 (B 2015):=i2 h9 i3 (O (G (G (E c4)))) (b6 (N (G (G (E c4)))) L1)
lemma q20:U nh fo 10:=Z (O (I (G (E c4)))) Uk
lemma q21:V d0 fo 14 fo:=i2 h9 i3 (N (I (G (E c4)))) q20
lemma Zj:U jy dy 9:=Z (O (E (G (E c4)))) T3
lemma q22:U lx dy 9:=d7 (O (E (I n2))) (H Bz (H X4 (H Tz (H Zf (H Ua (H Ze a4)))))) (F (G p8))
abbrev Iw:=l8 d0 jm Rl dy
abbrev kU:=w9 d0 jm kx fy it
abbrev nP:CZ g8:=[⟨0,BT 0x24965965924 (f8 Iw),Iw⟩]
lemma mX:nP.all (kU 14)=AB:=by decide +kernel
lemma q23:V d0 dy 14 dy:=y0 (a8 (O (E (F b7))) (G (F (I f3)))) (H Co (H Zj (H Ed (H W4 (H Yy (H Yz (H q22 a4))))))) mX
lemma Zk:U gj dt 9:=Z (N (E (G (E c4)))) B1
lemma Zl:U yx dt 7:=Z (O (F (I (E c4)))) T8
lemma q24:U 28360417280 dt 7:=Z (N (F (I (E c4)))) Zl
lemma q25:U 11995755200 dt 7:=Z (O (G (I (E c4)))) Du
lemma q26:U ac4 ds 8:=d7 (N (E (I n2))) (H V1 (H Cl (H G4 a4))) (G (G p8))
lemma q27:U 460175040 dt 8:=Z (N (G (I (E c4)))) q26
lemma q28:U yv dt 10:=d7 (F (E n2)) (H (a6 4079 Yi) (H Du (H Xf (H q24 (H q25 (H Bw (H Zl (H q27 a4)))))))) (I (G p8))
lemma Zm:U yw dt 10:=Z (O (I (I (E c4)))) q28
lemma q29:U oq dt 7:=Z (N (I (I (E c4)))) Xg
lemma q2a:U si ex 8:=Z (O (E (I (E c4)))) V5
lemma q2b:V ic ex 9 []:=b8 (a8 (N (I (I b7))) (I (F (I f3)))) (H q2a a4) (E (G p8))
lemma q2c:V ic ez 9 [fp]:=b8 (a8 (N (I (I b7))) (E (F (I f3)))) (H Yd a4) (F (I p8))
lemma q2d:V ic ej 9 [fx,fp]:=b8 (a8 (N (I (I b7))) (F (G (I f3)))) (H Yc a4) (G (I p8))
lemma q2e:U 60144225848 dx 7:=Z (N (E (I (E c4)))) Eq
set_option maxHeartbeats 0 in
lemma mY:a5 ic tn sr lr ie 0x8648a4 9 [fx,fs,fp] Rr dx=AB:=by decide +kernel
lemma q2f:V ic dx 9 [fx,fs,fp]:=b8 (a8 (N (I (I b7))) (G (G (I f3)))) (H F0 (H X9 (H S7 (H q2e a4)))) mY
lemma q2g:V ic dx 9 [fx,fp]:=c6 fs (O (G (E (E c0)))) q2d (c5 (O (F (E (E c4)))) q2f)
lemma q2h:V ic dx 9 [fp]:=c6 fx (O (F (E (E c0)))) q2c (c5 (N (F (E (E c4)))) q2g)
lemma q2i:V ic dx 9 []:=c6 fp (O (E (E (E c0)))) q2b (c5 (N (E (E (E c0)))) q2h)
lemma Eu:U ic dx 9:=i5 q2i
lemma Zn:U ic dt 9:=Z (O (G (E (E c4)))) Eu
lemma q2j:U 47994552364 dt 9:=Z (N (G (E (E c4)))) Zn
lemma q2k:U 49073544045 dt 10:=Z (O (I (E (E c4)))) Vb
abbrev Ix:=l8 d0 jm Rs dt
abbrev kV:=w9 d0 jm kx fy jg
abbrev nQ:CZ g8:=[⟨0,BT 0x238e39269a68e59a4 (f8 Ix),Ix⟩]
set_option maxHeartbeats 0 in
lemma mZ:nQ.all (kV 14)=AB:=by decide +kernel
lemma q2l:V d0 dt 14 dt:=y0 (a8 (O (E (F b7))) (I (G (I f3)))) (H Zk (H T0 (H L8 (H Zm (H q29 (H W0 (H M4 (H q2j (H Dv (H Fh (H q2k a4))))))))))) mZ
lemma q2m:V jd ep 11 []:=b8 (a8 (N (E (E b7))) (E (G (I f3)))) (H Zh a4) (I (I p8))
lemma q2n:V jd fj 11 [fp]:=b8 (a8 (N (E (E b7))) (F (I (I f3)))) (H Ea a4) (E (I p8))
lemma q2o:V jd ei 11 [fu,fp]:=b8 (a8 (N (E (E b7))) (G (I (I f3)))) (H Xq a4) (F (E p8))
lemma q2p:V jd et 11 [fu,fs,fp]:=b8 (a8 (N (E (E b7))) (I (I (I f3)))) (H Xm a4) (G (E p8))
lemma q2q:U 52344913968 eb 4:=Z (N (I (E (E c4)))) A9
lemma Zo:U xm eb 8:=Z (O (E (E (E c4)))) Bt
lemma q2r:U 47994374956 eb 9:=Z (N (E (E (E c4)))) Eu
lemma q2s:V gq ex 9 []:=l4 [] (Fo (by decide) (Zi))
lemma q2t:V gq ey 9 [fp]:=b8 (a8 (O (G (E b7))) (E (I (I f3)))) (H Xo a4) (I (E p8))
lemma q2u:V gq ej 9 [fu,fp]:=l4 [fu,fp] (b6 (N (I (E (E b5)))) Yh)
lemma q2v:U uk ez 8:=Z (F (F (F e5))) Dw
lemma q2w:V gq ez 9 [fu,fs,fp]:=b8 (a8 (O (G (E b7))) (F (E (I f3)))) (H q2v a4) (E (E p8))
set_option maxHeartbeats 0 in
lemma nA:a5 gq ol oi ga ia 0x248a28e4 9 [fu,fx,fs,fp] Rz dx=AB:=by decide +kernel
lemma q2x:V gq dx 9 [fu,fx,fs,fp]:=b8 (a8 (O (G (E b7))) (G (E (I f3)))) (H F0 (H (a6 4087 L9) (H (a6 4087 Xz) (H Xn (H H0 a4))))) nA
lemma q2y:V gq dx 9 [fu,fs,fp]:=c6 fx (O (F (E (E c0)))) q2w (c5 (N (F (E (E c0)))) q2x)
lemma q2z:V gq dx 9 [fu,fp]:=c6 fs (O (G (E (E c0)))) q2u (c5 (N (G (E (E c0)))) q2y)
lemma q2A:V gq dx 9 [fp]:=c6 fu (O (I (E (E c0)))) q2t (c5 (N (I (E (E c0)))) q2z)
lemma q2B:V gq dx 9 []:=c6 fp (O (E (E (E c0)))) q2s (c5 (N (E (E (E c0)))) q2A)
lemma q2C:U gq dx 9:=i5 q2B
lemma Zp:U gq eb 9:=Z (G (F (F e5))) q2C
lemma Zq:c8 yu 5:=d5 (Z (I (F (F e5))) (a9 U0))
set_option maxHeartbeats 0 in
lemma nB:a5 jd tk so gf jg 0x258618669658a19a3 11 [fu,fx,fs,fp] Sa eb=AB:=by decide +kernel
lemma q2D:V jd eb 11 [fu,fx,fs,fp]:=b8 (a8 (N (E (E b7))) (I (E (I f3)))) (H (a6 4094 B2) (H q2q (H Ef (H Zo (H (a6 4094 L9) (H (a6 4094 F5) (H Xt (H q2r (H Cp (H Zp (H (a6 4094 Zq) a4))))))))))) nB
lemma q2E:V jd eb 11 [fu,fs,fp]:=c6 fx (E (F (F e5))) q2p (c5 (N (F (E (E c0)))) q2D)
lemma q2F:V jd eb 11 [fu,fp]:=c6 fs (F (G (F e5))) q2o (c5 (N (G (E (E c0)))) q2E)
lemma q2G:V jd eb 11 [fp]:=c6 fu (G (G (F e5))) q2n (c5 (N (I (E (E c0)))) q2F)
lemma q2H:V jd eb 11 []:=c6 fp (I (G (F e5))) q2m (c5 (N (E (E (E c0)))) q2G)
lemma q2I:U jd eb 11:=i5 q2H
lemma q2J:V d0 eb 14 eb:=i2 h9 i3 (O (E (G (F e5)))) q2I
lemma Zr:U gj dx 9:=Z (N (E (G (F e5)))) B1
lemma Zs:U ad0 dx 8:=Z (F (I (F e5))) W4
lemma q2K:V je ei 9 []:=b8 (a8 (F j2) (E (E (I f3)))) (H Wd a4) (F (F p9))
lemma q2L:V je en 9 [63]:=b8 (a8 (F j2) (F (F (E f3)))) (H Vd a4) (G (F p9))
lemma q2M:V je ee 9 [63,fr]:=b8 (a8 (F j2) (G (F (E f3)))) (H x6 a4) (I (F p9))
lemma q2N:U oa eh 7:=Z (G (I (F e5))) Zg
lemma q2O:V je eh 9 [63,gc,fr]:=b8 (a8 (F j2) (I (F (E f3)))) (H q2N a4) (E (F p9))
set_option maxHeartbeats 0 in
lemma nC:a5 je tp sq jc ie 0x922924 9 [63,4032,gc,fr] Sf dr=AB:=by decide +kernel
lemma q2P:V je dr 9 [63,4032,gc,fr]:=b8 (a8 (F j2) (E (F (E f3)))) (H Y2 (H S9 (H V7 (H Ue a4)))) nC
lemma q2Q:V je dr 9 [63,gc,fr]:=c6 4032 (N (G (E (E b3)))) q2O (c5 (I (I (F e5))) q2P)
lemma q2R:V je dr 9 [63,fr]:=c6 gc (N (F (E (E b3)))) q2M (c5 (O (E (I (F e5)))) q2Q)
lemma q2S:V je dr 9 [63]:=c6 fr (N (I (E (E b3)))) q2L (c5 (N (E (I (F e5)))) q2R)
lemma q2T:V je dr 9 []:=c6 63 (O (E (G (F c0)))) q2K (c5 (N (E (I (F b3)))) q2S)
lemma q2U:U je dr 9:=i5 q2T
lemma Zt:U yk ec 9:=Z (F (E (F e5))) q2U
lemma Zu:U yj ec 9:=Z (G (E (F e5))) Zt
lemma q2V:U 48330365760 dx 9:=Z (I (E (F e5))) Zu
abbrev Iy:=l8 d0 jm Sg dx
abbrev kW:=w9 d0 jm kx fy iu
abbrev nR:CZ g8:=[⟨0,BT 0x924965924925 (f8 Iy),Iy⟩]
lemma nD:nR.all (kW 14)=AB:=by decide +kernel
lemma q2W:V d0 dx 14 dx:=y0 (a8 (O (E (F b7))) (F (G (E f3)))) (H Bt (H Ee (H Zr (H T3 (H Vj (H Zs (H Cr (H q2V a4)))))))) nD
lemma q2X:V d0 du 14 du:=i2 h9 i3 (O (E (E (F e5)))) Et
lemma q2Y:V d0 dz 14 dz:=i2 h9 i3 (N (E (E (F e5)))) L1
lemma q2Z:V gm dt 11 []:=b8 (a8 (G j2) (G (G (E f3)))) (H Zn (H Zm a4)) (F (G p9))
lemma q30:V gm dx 11 [fq]:=b8 (a8 (G j2) (I (G (E f3)))) (H Eu (H To a4)) (G (G p9))
lemma q31:V gm eb 11 [ft,fq]:=b8 (a8 (G j2) (E (G (E f3)))) (H Tn (H Zo a4)) (I (G p9))
lemma Zv:U 7079643 ec 7:=Z (F (F (G e5))) Dl
lemma q32:U ir ec 9:=Z (G (F (G e5))) F2
set_option maxHeartbeats 0 in
lemma nE:a5 ab6 466093154 539232921 fz ia 0x208a1924 10 [] Sk ec=AB:=by decide +kernel
lemma q33:U ab6 ec 10:=d7 (O (G (E n2))) (H (a6 4093 Ek) (H (a6 4093 M0) (H (a6 4093 V8) (H Zv (H q32 a4))))) nE
lemma q34:V gm ec 11 [63,ft,fq]:=b8 (a8 (G j2) (F (I (E f3)))) (H q33 a4) (E (G p9))
lemma q35:U px dy 6:=Z (I (F (G e5))) X4
lemma q36:U 53448278065 dy 7:=Z (E (F (G e5))) Zv
lemma q37:U ng dy 9:=d7 (N (G (E n2))) (H (a6 2047 B2) (H Tj (H Bz (H q35 (H q36 (H (a6 2047 B0) a4)))))) (F (I p9))
lemma q38:V gm dy 11 [63,4032,ft,fq]:=b8 (a8 (G j2) (G (I (E f3)))) (H q37 a4) (G (I p9))
lemma q39:V gm dv 11 [63,4032,ft,fq,fp]:=b8 (a8 (G j2) (I (I (E f3)))) (H Br a4) (I (I p9))
lemma q3a:V gm dw 11 [63,4032,ft,fq,fx,fp]:=b8 (a8 (G j2) (E (I (E f3)))) (H Zc a4) (E (I p9))
lemma q3b:V gm ds 11 [63,4032,ft,fq,gp,fx,fp]:=b8 (a8 (G j2) (F (E (E f3)))) (H Tu a4) (F (E p9))
lemma q3c:V gm dr 11 [63,4032,ft,fq,gp,fw,fx,fp]:=b8 (a8 (G j2) (G (E (E f3)))) (H M1 a4) (G (E p9))
lemma q3d:U 16106128335 dz 8:=Z (F (G (G e5))) Uj
lemma q3e:U ni dz 8:=Z (G (G (G e5))) q3d
lemma q3f:U lh dz 10:=d7 (a8 (O (I (F b7))) (I (E (E f3)))) (H Xh (H q3e a4)) (I (E p9))
lemma q3g:V gm dz 11 [63,4032,ft,fq,gp,fw,fx,fs,fp]:=b8 (a8 (G j2) (E (E (E f3)))) (H q3f a4) (E (E p9))
lemma Zw:c8 xx 8:=d5 (Z (I (G (G e5))) (a9 X3))
lemma Ev:c8 gy 8:=d5 (Z (O (E (G (G e5)))) (a9 Zw))
lemma Zx:c8 ib 8:=d5 (Z (N (E (G (G e5)))) (a9 Ev))
lemma X5:c8 vi 6:=d5 (Z (F (I (G e5))) (a9 W7))
lemma N0:c8 ir 8:=m9 (a8 (N (E (F b7))) (O (F (F j3)))) (H V9 (H M3 (H N8 (H Dt (H H7 (H C8 (H Ey (H Yk (H X5 (H Yj (H W7 (H X8 (H bA a4))))))))))))) (F (F q0))
lemma Zy:c8 ja 8:=d5 (Z (G (I (G e5))) (a9 X3))
set_option maxHeartbeats 0 in
lemma nF:a5 gm mo lk fv wg we 11 [63,4032,ft,fq,fr,gp,fw,fx,fs,fp] Sw a3=AB:=by decide +kernel
lemma q3h:V gm a3 11 [63,4032,ft,fq,fr,gp,fw,fx,fs,fp]:=b8 (a8 (G j2) (N (F (F j3)))) (H (a9 C5) (H (a9 V9) (H (a9 H7) (H (a9 Zx) (H (a9 N0) (H (a9 B2) (H (a9 W7) (H (a9 X5) (H (a9 F7) (H (a9 M0) (H (a9 Uo) (H (a9 Ev) (H (a9 U9) (H (a9 V6) (H (a9 V8) (H (a9 Zy) (H (a9 F6) (H (a9 B0) (H (a9 Ek) (H (a9 Ds) (H (a9 M3) (H (a9 X8) (H (a9 Fa) a4))))))))))))))))))))))) nF
lemma q3i:V gm a3 11 [63,4032,ft,fq,gp,fw,fx,fs,fp]:=c6 fr (O (F (G (G b9)))) q3g (c5 (I (I (G e5))) q3h)
lemma q3j:V gm a3 11 [63,4032,ft,fq,gp,fw,fx,fp]:=c6 fs (N (I (E (G b9)))) q3c (c5 (O (E (I (G e5)))) q3i)
lemma q3k:V gm a3 11 [63,4032,ft,fq,gp,fx,fp]:=c6 fw (N (G (F (G b9)))) q3b (c5 (N (E (I (G e5)))) q3j)
lemma q3l:V gm a3 11 [63,4032,ft,fq,fx,fp]:=c6 gp (N (F (E (F c0)))) q3a (c5 (F (E (G e5))) q3k)
lemma q3m:V gm a3 11 [63,4032,ft,fq,fp]:=c6 fx (N (G (E (G b9)))) q39 (c5 (G (E (G e5))) q3l)
lemma q3n:V gm a3 11 [63,4032,ft,fq]:=c6 fp (O (F (F (I b9)))) q38 (c5 (I (E (G e5))) q3m)
lemma q3o:V gm a3 11 [63,ft,fq]:=c6 4032 (N (F (F (G b9)))) q34 (c5 (O (E (E (G e5)))) q3n)
lemma q3p:V gm a3 11 [ft,fq]:=c6 63 (N (I (F (I b9)))) q31 (c5 (N (E (E (G e5)))) q3o)
lemma q3q:V gm a3 11 [fq]:=c6 ft (N (E (F (G b9)))) q30 (c5 (N (E (I (I b9)))) q3p)
lemma q3r:V gm a3 11 []:=c6 fq (O (G (I (I c4)))) q2Z (c5 (O (F (F (I b5)))) q3q)
lemma Ew:c8 gm 11:=d5 (i5 q3r)
lemma q3s:U oa ec 6:=Z (F (F (I e5))) Ce
abbrev Iz:=l8 d0 jm Sx ec
abbrev kX:=w9 d0 jm kx fy iu
abbrev nS:CZ g8:=[⟨0,BT 0x9259659249e2 (f8 Iz),Iz⟩]
lemma nG:nS.all (kX 14)=AB:=by decide +kernel
lemma q3t:V d0 ec 14 ec:=y0 (a8 (O (E (F b7))) (O (G (F j3)))) (H (a6 4093 Ew) (H q3s (H Zu (H Vl (H Fk (H O2 (H Dn (H Zt a4)))))))) nG
lemma Zz:c8 jy 8:=d5 (Z (G (F (I e5))) (a9 N0))
lemma q3u:c8 51266718703 11:=d5 (Z (I (F (I e5))) (a9 Ew))
lemma q3v:V gg dz 9 []:=l4 [] Xx
lemma q3w:V gg eb 9 [fr]:=l4 [fr] Ef
lemma q3x:V gg dt 9 [63,fr]:=l4 [63,fr] Ye
lemma q3y:U gg ea 9:=Z (E (F (I e5))) Yg
lemma q3z:V gg ea 9 [63,fq,fr,fs]:=l4 [63,fq,fr,fs] q3y
lemma q3A:U gg dv 9:=d7 (a8 (N (F (E b7))) (N (G (F j3)))) (H i1 (H Fc (H Tk (H Dg a4)))) (G (F q0))
lemma q3B:V gg dv 9 [63,fq,fr,fu,fs]:=l4 [63,fq,fr,fu,fs] q3A
lemma q3C:V gg dy 9 [63,fq,fr,fu,fx,fs]:=l4 [63,fq,fr,fu,fx,fs] Yb
lemma q3D:V gg dx 9 [63,fq,fr,fu,fx,fs,fp]:=b8 (a8 (N (F (E b7))) (O (I (F j3)))) (H (a6 4087 M2) (H (a6 4087 N9) (H (a6 4087 L9) (H (a6 4087 B2) (H (a6 4087 Y1) (H aZ (H H0 (H S7 (H (a6 4087 Es) a4))))))))) (I (F q0))
lemma aA:c8 my 5:=d5 (Z (F (G (I e5))) (a9 Da))
set_option maxHeartbeats 0 in
lemma nH:a5 gg mm lj gh ld ag0 9 [63,ft,fq,fr,fu,fx,fs,fp] Ta a3=AB:=by decide +kernel
lemma q3E:V gg a3 9 [63,ft,fq,fr,fu,fx,fs,fp]:=b8 (a8 (N (F (E b7))) (N (I (F j3)))) (H (a9 M2) (H (a9 N9) (H (a9 L9) (H (a9 Es) (H (a9 aA) (H (a9 B2) (H (a9 Vn) (H (a9 Cv) (H (a9 C5) (H (a9 Y1) (H (a9 W3) (H (a9 O0) (H (a9 F5) (H (a9 N4) a4)))))))))))))) nH
lemma q3F:V gg a3 9 [63,fq,fr,fu,fx,fs,fp]:=c6 ft (N (E (F (G b9)))) q3D (c5 (G (G (I e5))) q3E)
lemma q3G:V gg a3 9 [63,fq,fr,fu,fx,fs]:=c6 fp (O (F (F (I b9)))) q3C (c5 (I (G (I e5))) q3F)
lemma q3H:V gg a3 9 [63,fq,fr,fu,fs]:=c6 fx (N (G (E (G b9)))) q3B (c5 (O (E (G (I e5)))) q3G)
lemma q3I:V gg a3 9 [63,fq,fr,fs]:=c6 fu (N (F (E (G b9)))) q3z (c5 (N (E (G (I e5)))) q3H)
lemma q3J:V gg a3 9 [63,fq,fr]:=c6 fs (N (I (E (G b9)))) Yf (c5 (F (I (I e5))) q3I)
lemma q3K:V gg a3 9 [63,fr]:=c6 fq (O (G (I (I c4)))) q3x (c5 (N (G (E (G c0)))) q3J)
lemma q3L:V gg a3 9 [fr]:=c6 63 (N (I (F (I b9)))) q3w (c5 (O (E (F (I b9)))) q3K)
lemma q3M:V gg a3 9 []:=c6 fr (O (F (G (G b9)))) q3v (c5 (O (F (E (E b5)))) q3L)
lemma q3N:c8 gg 9:=d5 (i5 q3M)
lemma q3O:V gu dz 11 []:=b8 (a8 (O (I (E b7))) (O (E (F j3)))) (H Cf (H K9 a4)) (E (F q0))
lemma q3P:V gi dt 10 []:=b8 (a8 (N (I (E b7))) (O (N (E (F j3))))) (H (a6 4079 x8) (H X6 (H Xc (H T0 (H Zk a4))))) (F (G q0))
lemma q3Q:U gi ec 10:=Z (G (I (I e5))) Er
lemma q3R:V gi ec 10 [fq]:=l4 [fq] q3Q
lemma q3S:V gi du 10 [4032,fq]:=l4 [4032,fq] Er
lemma q3T:U ms dy 6:=Z (I (I (I e5))) M6
lemma nI:a5 gi ma lz fz iu 0x9218a3863924 10 [] Td dy=AB:=by decide +kernel
lemma aB:U gi dy 10:=d7 (a8 (N (I (E b7))) (N (N (E (F j3))))) (H (a6 2047 C9) (H (a6 2047 v9) (H M6 (H (a6 2047 x8) (H q3T (H Ei (H Yq (H (a6 2047 X0) a4)))))))) nI
lemma q3U:V gi dy 10 [4032,gc,fq]:=l4 [4032,gc,fq] aB
lemma q3V:V gi ea 10 [4032,gc,fq,fp]:=l4 [4032,gc,fq,fp] Yw
lemma q3W:U gi ds 10:=d7 (a8 (N (I (E b7))) (O (F (G j3)))) (H B1 a4) (G (G q0))
lemma q3X:V gi ds 10 [4032,gc,fq,fu,fp]:=l4 [4032,gc,fq,fu,fp] q3W
lemma q3Y:U gi dr 10:=d7 (a8 (N (I (E b7))) (N (F (G j3)))) (H W1 a4) (I (G q0))
lemma q3Z:V gi dr 10 [4032,gc,fq,fw,fu,fp]:=l4 [4032,gc,fq,fw,fu,fp] q3Y
lemma q40:V gi dx 10 [4032,gc,fq,fw,fu,fs,fp]:=b8 (a8 (N (I (E b7))) (O (G (G j3)))) (H Zr a4) (E (G q0))
set_option maxHeartbeats 0 in
lemma nJ:a5 gi ma lz fz ld ag6 10 [4032,gc,ft,fq,fw,fu,fs,fp] Th dv=AB:=by decide +kernel
lemma q41:V gi dv 10 [4032,gc,ft,fq,fw,fu,fs,fp]:=b8 (a8 (N (I (E b7))) (N (G (G j3)))) (H (a6 3583 U3) (H (a6 3583 v6) (H (a6 3583 U7) (H (a6 3583 L5) (H (a6 3583 L4) (H (a6 3583 U2) (H (a6 3583 X2) (H (a6 3583 Di) (H F8 (H Em (H En (H (a6 3583 X0) (H (a6 3583 G5) (H Eo a4)))))))))))))) nJ
set_option maxHeartbeats 0 in
lemma nK:a5 gi ma lz fz jg 0x248e58e4864923923 10 [4032,gc,ft,fq,fw,fu,fx,fs,fp] Ti a3=AB:=by decide +kernel
lemma q42:V gi a3 10 [4032,gc,ft,fq,fw,fu,fx,fs,fp]:=b8 (a8 (N (I (E b7))) (O (I (G j3)))) (H (a9 Vs) (H (a9 v6) (H (a9 Cz) (H (a9 U7) (H (a9 C9) (H (a9 x8) (H (a9 v9) (H (a9 L5) (H (a9 W6) (H (a9 X2) (H (a9 x7) a4))))))))))) nK
lemma q43:V gi a3 10 [4032,gc,ft,fq,fw,fu,fs,fp]:=c6 fx (N (G (E (G b9)))) q41 (c5 (O (E (I (I e5)))) q42)
lemma iH:V gi a3 10 [4032,gc,fq,fw,fu,fs,fp]:=c6 ft (N (E (F (G b9)))) q40 (c5 (N (E (I (I e5)))) q43)
lemma iI:V gi a3 10 [4032,gc,fq,fw,fu,fp]:=c6 fs (N (I (E (G b9)))) q3Z (c5 (F (E (I e5))) iH)
lemma iJ:V gi a3 10 [4032,gc,fq,fu,fp]:=c6 fw (N (G (F (G b9)))) q3X (c5 (G (E (I e5))) iI)
lemma iK:V gi a3 10 [4032,gc,fq,fp]:=c6 fu (N (F (E (G b9)))) q3V (c5 (I (E (I e5))) iJ)
lemma iM:V gi a3 10 [4032,gc,fq]:=c6 fp (O (F (F (I b9)))) q3U (c5 (O (E (E (I e5)))) iK)
lemma iN:V gi a3 10 [4032,fq]:=c6 gc (N (I (F (G b9)))) q3S (c5 (N (E (E (I e5)))) iM)
lemma iO:V gi a3 10 [fq]:=c6 4032 (N (F (F (G b9)))) q3R (c5 (F (F (E e5))) iN)
lemma iP:V gi a3 10 []:=c6 fq (O (G (I (I c4)))) q3P (c5 (O (F (F (I b5)))) iO)
lemma Bk:c8 gi 10:=d5 (i5 iP)
lemma iQ:V gu a3 11 [fr]:=b8 (a8 (O (I (E b7))) (N (I (G j3)))) (H (a9 Bk) a4) (F (I q0))
lemma iR:V gu a3 11 []:=c6 fr (O (F (G (G b9)))) q3O (c5 (O (F (E (E b5)))) iQ)
lemma iS:c8 gu 11:=d5 (i5 iR)
lemma iT:V ii ea 11 []:=b8 (a8 (I j2) (O (E (G j3)))) (H Fj (H Yv a4)) (G (I q0))
lemma iU:V ii dy 11 [fu]:=b8 (a8 (I j2) (O (N (E (G j3))))) (H Ed (H aB a4)) (I (I q0))
lemma iV:V ii dr 11 [fu,fp]:=b8 (a8 (I j2) (N (N (E (G j3))))) (H W1 (H W2 a4)) (E (I q0))
lemma iW:V ii et 11 [fu,fs,fp]:=b8 (a8 (I j2) (O (F (I j3)))) (H (b6 (G (F (E e5))) Zp) a4) (F (E q0))
lemma iX:V ii dv 11 [63,fu,fs,fp]:=b8 (a8 (I j2) (N (F (I j3)))) (H (a6 3583 Bk) a4) (G (E q0))
lemma iY:V ii dv 11 [fu,fs,fp]:=c6 63 (I (F (E e5))) iW (c5 (O (E (F (E e5)))) iX)
lemma iZ:U ve ff 8:=Z (N (E (F (E e5)))) Xj
lemma jA:V pb ff 10 []:=b8 (I (E n2)) (H iZ a4) (I (E q0))
lemma jB:V pb ds 10 [63]:=b8 (O (E (E n2))) (H B1 a4) (E (E q0))
lemma jC:V pb ds 10 []:=c6 63 (F (G (E e5))) jA (c5 (N (E (I (F b3)))) jB)
lemma jD:U pb ds 10:=i5 jC
lemma jE:V ii ds 11 [fu,fx,fs,fp]:=b8 (a8 (I j2) (O (G (I j3)))) (H jD a4) (O (F t9))
lemma jF:U io eb 9:=Z (G (G (E e5))) W2
lemma Ir:U ww eb 10:=d7 (N (E (E n2))) (H jF a4) (O (N (F t9)))
lemma jG:V ii eb 11 [fw,fu,fx,fs,fp]:=b8 (a8 (I j2) (N (G (I j3)))) (H Ir a4) (N (N (F t9)))
lemma jH:V ii a3 11 [63,fw,fu,fx,fs,fp]:=b8 (a8 (I j2) (O (I (I j3)))) (H (a9 Bk) a4) (O (G t9))
lemma jI:V ii a3 11 [fw,fu,fx,fs,fp]:=c6 63 (N (I (F (I b9)))) jG (c5 (I (G (E e5))) jH)
lemma jJ:V ii a3 11 [fu,fx,fs,fp]:=c6 fw (N (G (F (G b9)))) jE (c5 (O (E (G (E e5)))) jI)
lemma jK:V ii a3 11 [fu,fs,fp]:=c6 fx (N (G (E (G b9)))) iY (c5 (N (F (E (E c0)))) jJ)
lemma jL:V ii a3 11 [fu,fp]:=c6 fs (N (I (E (G b9)))) iV (c5 (N (G (E (E c0)))) jK)
lemma jM:V ii a3 11 [fu]:=c6 fp (O (F (F (I b9)))) iU (c5 (O (F (G (I c4)))) jL)
lemma jN:V ii a3 11 []:=c6 fu (N (F (E (G b9)))) iT (c5 (O (G (G (I c4)))) jM)
lemma jO:c8 ii 11:=d5 (i5 jN)
lemma jP:V gw ec 11 []:=b8 (a8 (E j2) (N (I (I j3)))) (H O2 (H Dn a4)) (O (N (G t9)))
lemma jQ:V gw dx 11 [4032]:=b8 (a8 (E j2) (O (E (I j3)))) (H Zs (H T3 a4)) (N (N (G t9)))
lemma jR:V gw dt 11 [4032,ft]:=b8 (a8 (E j2) (O (N (E (I j3))))) (H bU a4) (O (I t9))
lemma jS:V gw ea 11 [4032,ft,fq]:=b8 (a8 (E j2) (N (N (E (I j3))))) (H Yu (H Fj a4)) (O (N (I t9)))
lemma jT:V gw ds 11 [4032,ft,fq,fu]:=b8 (a8 (E j2) (O (F (E j3)))) (H (a6 3967 G6) (H U8 (H bN (H (a6 3967 N0) (H (a6 3967 G1) (H (a6 3967 H6) (H V1 (H (a6 3967 X5) (H Dc a4))))))))) (N (N (I t9)))
lemma jU:V gw dy 11 [4032,ft,fq,fw,fu]:=b8 (a8 (E j2) (N (F (E j3)))) (H W4 (H (a6 2047 G6) (H Zj (H (a6 2047 G1) (H (a6 2047 H6) (H Ei (H (a6 2047 x7) (H (a6 2047 Dq) (H (a6 2047 bB) (H (a6 2047 W6) a4)))))))))) (F (E t9))
lemma jV:V gw eo 11 [4032,ft,fq,fw,fu,fp]:=b8 (a8 (E j2) (O (G (E j3)))) (H Wp a4) (G (E t9))
lemma jW:V gw dw 11 [4032,gc,ft,fq,fw,fu,fp]:=b8 (a8 (E j2) (N (G (E j3)))) (H F2 a4) (I (E t9))
lemma jX:V gw dw 11 [4032,ft,fq,fw,fu,fp]:=c6 gc (O (I (I (G c0)))) jV (c5 (N (E (G (E e5)))) jW)
lemma jY:V gw eb 11 [4032,ft,fq,gp,fw,fu,fp]:=b8 (a8 (E j2) (O (I (E j3)))) (H Ir a4) (E (E t9))
set_option maxHeartbeats 0 in
lemma iA:a5 gw mu mt gk mw zq 11 [63,4032,ft,fq,gp,fw,fu,fp] In dr=AB:=by decide +kernel
lemma jZ:V gw dr 11 [63,4032,ft,fq,gp,fw,fu,fp]:=b8 (a8 (E j2) (N (I (E j3)))) (H V7 (H Wz (H W2 (H (a6 3071 x8) (H (a6 3071 G1) (H B4 (H Ur (H Cc (H Eh (H (a6 3071 v9) (H (a6 3071 Ct) (H (a6 3071 x7) (H (a6 3071 Dj) (H (a6 3071 V3) (H M5 (H V2 (H (a6 3071 C8) (H (a6 3071 V4) a4)))))))))))))))))) iA
set_option maxHeartbeats 0 in
lemma iB:a5 gw mu mt gk wv wu 11 [63,4032,ft,fq,gp,fw,fu,fs,fp] Io du=AB:=by decide +kernel
lemma kA:V gw du 11 [63,4032,ft,fq,gp,fw,fu,fs,fp]:=b8 (a8 (E j2) (O (E (E j3)))) (H (a6 4091 G3) (H Wn (H (a6 4091 G6) (H (a6 4091 x8) (H y9 (H B3 (H H1 (H N3 (H Uw (H F9 (H C4 (H C6 (H M9 (H (a6 4091 H6) (H (a6 4091 N7) (H (a6 4091 v9) (H (a6 4091 Cu) (H (a6 4091 C8) (H (a6 4091 V4) a4))))))))))))))))))) iB
set_option maxHeartbeats 0 in
lemma iC:a5 gw mu mt gk jg 0x249259658a28a28a3 11 [63,4032,gc,ft,fq,gp,fw,fu,fs,fp] Ip a3=AB:=by decide +kernel
lemma kB:V gw a3 11 [63,4032,gc,ft,fq,gp,fw,fu,fs,fp]:=b8 (a8 (E j2) (O (N (E (E j3))))) (H (a9 G3) (H (a9 G6) (H (a9 x8) (H (a9 Zz) (H (a9 N0) (H (a9 G1) (H (a9 Da) (H (a9 aA) (H (a9 M3) (H (a9 Ej) (H (a9 X5) a4))))))))))) iC
lemma kC:V gw a3 11 [63,4032,ft,fq,gp,fw,fu,fs,fp]:=c6 gc (N (I (F (G b9)))) kA (c5 (F (I (E e5))) kB)
lemma kD:V gw a3 11 [63,4032,ft,fq,gp,fw,fu,fp]:=c6 fs (N (I (E (G b9)))) jZ (c5 (G (I (E e5))) kC)
lemma kE:V gw a3 11 [4032,ft,fq,gp,fw,fu,fp]:=c6 63 (N (I (F (I b9)))) jY (c5 (I (I (E e5))) kD)
lemma kF:V gw a3 11 [4032,ft,fq,fw,fu,fp]:=c6 gp (N (F (E (F c0)))) jX (c5 (O (E (I (E e5)))) kE)
lemma kG:V gw a3 11 [4032,ft,fq,fw,fu]:=c6 fp (O (F (F (I b9)))) jU (c5 (N (E (I (E e5)))) kF)
lemma kH:V gw a3 11 [4032,ft,fq,fu]:=c6 fw (N (G (F (G b9)))) jT (c5 (F (E (E e5))) kG)
lemma kI:V gw a3 11 [4032,ft,fq]:=c6 fu (N (F (E (G b9)))) jS (c5 (G (E (E e5))) kH)
lemma kJ:V gw a3 11 [4032,ft]:=c6 fq (O (G (I (I c4)))) jR (c5 (I (E (E e5))) kI)
lemma kK:V gw a3 11 [4032]:=c6 ft (N (E (F (G b9)))) jQ (c5 (O (E (E (E e5)))) kJ)
lemma kL:V gw a3 11 []:=c6 4032 (N (F (F (G b9)))) jP (c5 (N (E (E (E e5)))) kK)
lemma kM:c8 gw 11:=d5 (i5 kL)
abbrev Hr:=l8 d0 jm Iq (B 4095)
abbrev hY:=w9 d0 jm kx fy il
abbrev Bj:CZ g8:=[⟨0,BT nz (f8 Hr),Hr⟩]
abbrev t8:=Bj.flatMap (fun s=>v3 d0 fy il 13 (AB,s))
abbrev t7:=Hp d0 jm kx fy il 13
set_option maxHeartbeats 0 in
lemma gP:(t8.take 2).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gQ:((t8.drop 2).take 3).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gR:((t8.drop 5).take 5).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:((t8.drop 10).take 2).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gT:((t8.drop 12).take 5).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gU:((t8.drop 17).take 2).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gV:((t8.drop 19).take 8).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gW:((t8.drop 27).take 2).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gX:((t8.drop 29).take 4).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gY:((t8.drop 33).take 10).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gG:((t8.drop 43).take 4).all (t7)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gH:(t8.drop 47).all (t7)=AB:=by decide +kernel
lemma hV:t8.all (t7)=AB:=bX gP (x9 gQ (x9 gR (x9 gS (x9 gT (x9 gU (x9 gV (x9 gW (x9 gX (x9 gY (x9 gG gH))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:Bj.all (hY 14)=AB:=Gb d0 jm kx fy il 11 Bj (by decide +kernel) hV
lemma kN:V d0 (B 4095) 14 (B 4095):=y0 (a8 (O (E (F b7))) (N (N (E (E j3))))) (H (a6 4095 B2) (H (a6 4095 M2) (H (a6 4095 G3) (H (a6 4095 Vp) (H (a6 4095 N0) (H (a6 4095 Zz) (H (a6 4095 G1) (H (a6 4095 G6) (H (a6 4095 V8) (H (a6 4095 Dr) (H (a6 4095 U5) (H (a6 4095 V6) (H (a6 4095 U4) (H (a6 4095 Cy) (H (a6 4095 Wy) (H (a6 4095 Zw) (H (a6 4095 Zx) (H (a6 4095 q3u) (H (a6 4095 Ew) (H (a6 4095 q3N) (H (a6 4095 iS) (H (a6 4095 jO) (H (a6 4095 Vw) (H (a6 4095 U9) (H (a6 4095 x8) (H (a6 4095 Ev) (H (a6 4095 v8) (H (a6 4095 H7) (H (a6 4095 C8) (H (a6 4095 Vm) (H (a6 4095 Vx) (H (a6 4095 U6) (H (a6 4095 M0) (H (a6 4095 M3) (H (a6 4095 V9) (H (a6 4095 Dt) (H (a6 4095 U7) (H (a6 4095 Xy) (H (a6 4095 W3) (H (a6 4095 Zy) (H (a6 4095 Zq) (H (a6 4095 El) (H (a6 4095 kM) a4))))))))))))))))))))))))))))))))))))))))))) iD
abbrev fX:CZ ℕ:=[3951,3966,3959,3963,3935,3965,3967,4015,4030,4023,4027,3999,4029,4031,3567,3582,3575,3579,3551,3581,3583,3055,3070,3063,3067,3039,3069,3071,3823,3838,3831,3835,3807,3837,3839,2031,2046,2039,2043,2015,2045,2047,4079,4094,4087,4091,4063,4093,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:d8 d0 g5 kx fy 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:(u9 fy 0 0 14 [] d0 (l8 d0 g5 [] a3)).all (fun s=>fX.any (fun m=>s.ws.map J.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:c8 d0 14:=eY gB h9 eW (H oN (H pB (H pC (H pF (H pW (H pY (H tL (H tO (H tP (H tQ (H tW (H tY (H tZ (H wB (H wE (H wF (H wG (H wH (H wI (H wK (H wL (H wM (H wP (H wQ (H wT (H wU (H wV (H yX (H yY (H yZ (H zA (H q1O (H q1P (H q1Q (H q1R (H q1U (H q1V (H q1X (H q1Y (H q1Z (H q21 (H q23 (H q2l (H q2J (H q2W (H q2X (H q2Y (H q3t (H kN a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bc g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(9123161446:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k4 d0 (Ex d0) (g6 y8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp gD i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g6 y8 i=0
      . exact Or.inl hx0
      . by_cases hx1:g6 y8 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (fF Hn (Nat.le_of_not_lt h))
 have hfin:g6 (K2 C.gates y8) C.output=g5:=by
  rw [← gC,g6,fK,List.map_map]
  congr 1;unfold y8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J2 (nu2:=1) (fL C.gates hF I5.1 I5.2.1 12 y8 (Ex d0) Hn hI hinv C.output hfin) hs (by rw [cD];exact hN)
 rw [← I5.2.2] at hb
 exact fB hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem hZ (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (9123161446:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124977__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Be:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,7]⟩,⟨.or,[3,9]⟩,⟨.or,[7,13]⟩,⟨.or,[1,8]⟩,⟨.and,[3,10]⟩,⟨.or,[12,16]⟩,⟨.or,[15,17]⟩,⟨.and,[14,15]⟩,⟨.or,[5,11]⟩,⟨.or,[19,20]⟩,⟨.not,[21]⟩,⟨.or,[0,13]⟩,⟨.and,[18,22]⟩,⟨.and,[20,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem hX:PEqualNP.MetaComplexity.FanInTwo Be:=by
 intro g hg
 simp only [Be,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124977__k15_aux
open PEqualNP.Outside.V_meta_124977__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124977__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9123161446 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9123161446 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Be, hX, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => hZ C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
